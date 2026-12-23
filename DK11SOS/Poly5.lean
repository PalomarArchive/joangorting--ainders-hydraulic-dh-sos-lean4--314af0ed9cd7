/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import DK11SOS.CholeskyNat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Pure Exact-`Nat` (`SNat`) Five-Variable Polynomial Engine

Provides an exact 5-variable multivariate polynomial ring `(x0, x1, x2, x3, x4) : ℝ` with
signed-magnitude (`SNat`) integer coefficients, canonical sorted normalization, exact
polynomial addition/multiplication/scaling, exact Gram-matrix expansion `gramToPoly`,
explicit sum-of-squares expansion `sosListToPoly`, and complete real-evaluation soundness
using exclusively pure `Nat` kernel reduction.
-/

@[expose] public section

namespace DK11SOS

open scoped BigOperators

/-- Five-variable monomial exponent `(a, b, c, d, e)` representing
    `x0^a * x1^b * x2^c * x3^d * x4^e`. -/
abbrev Mono5 := Nat × Nat × Nat × Nat × Nat

/-- Pure `SNat` zero test. -/
@[inline] def SNat.isZero : SNat → Bool
  | .p 0 => true
  | .m 0 => true
  | _ => false

lemma SNat.toReal_eq_zero_of_isZero {c : SNat} (h : c.isZero = true) : c.toReal = 0 := by
  cases c with
  | p n =>
    cases n with
    | zero => simp [SNat.toReal]
    | succ k => simp [SNat.isZero] at h
  | m n =>
    cases n with
    | zero => simp [SNat.toReal]
    | succ k => simp [SNat.isZero] at h

/-- Pure `SNat` negation. -/
@[inline] def SNat.neg : SNat → SNat
  | .p n => .m n
  | .m n => .p n

lemma SNat.neg_toReal (c : SNat) : c.neg.toReal = -c.toReal := by
  cases c <;> simp [SNat.neg, SNat.toReal]

/-- Pure `SNat` addition using only `Nat.add`, `Nat.sub`, `Nat.ble`. -/
@[inline] def SNat.add : SNat → SNat → SNat
  | .p a, .p b => .p (Nat.add a b)
  | .m a, .m b => .m (Nat.add a b)
  | .p a, .m b => if Nat.ble b a then .p (Nat.sub a b) else .m (Nat.sub b a)
  | .m a, .p b => if Nat.ble a b then .p (Nat.sub b a) else .m (Nat.sub a b)

lemma SNat.add_toReal (x y : SNat) : (SNat.add x y).toReal = x.toReal + y.toReal := by
  cases x with
  | p a =>
    cases y with
    | p b => simp [SNat.add, SNat.toReal, Nat.add_eq]
    | m b =>
      unfold SNat.add
      by_cases h : b ≤ a
      · have hb : Nat.ble b a = true := Nat.ble_eq.mpr h
        simp only [hb, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub h]
        ring
      · have hlt : a < b := Nat.lt_of_not_ge h
        have hb : Nat.ble b a = false := by
          cases h' : Nat.ble b a
          · rfl
          · exact absurd (Nat.ble_eq.mp h') h
        simp only [hb, Bool.false_eq_true, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub hlt.le]
        ring
  | m a =>
    cases y with
    | p b =>
      unfold SNat.add
      by_cases h : a ≤ b
      · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
        simp only [hb, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub h]
        ring
      · have hlt : b < a := Nat.lt_of_not_ge h
        have hb : Nat.ble a b = false := by
          cases h' : Nat.ble a b
          · rfl
          · exact absurd (Nat.ble_eq.mp h') h
        simp only [hb, Bool.false_eq_true, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub hlt.le]
        ring
    | m b =>
      simp [SNat.add, SNat.toReal, Nat.add_eq]
      ring

/-- Pure `SNat` multiplication using only `Nat.mul`. -/
@[inline] def SNat.mul : SNat → SNat → SNat
  | .p a, .p b => .p (Nat.mul a b)
  | .m a, .m b => .p (Nat.mul a b)
  | .p a, .m b => .m (Nat.mul a b)
  | .m a, .p b => .m (Nat.mul a b)

lemma SNat.mul_toReal (x y : SNat) : (SNat.mul x y).toReal = x.toReal * y.toReal := by
  cases x <;> cases y <;> simp [SNat.mul, SNat.toReal, Nat.mul_eq]

/-- Pure `Nat` scalar multiplication on `SNat`. -/
@[inline] def SNat.scaleNat (k : Nat) : SNat → SNat
  | .p a => .p (Nat.mul k a)
  | .m a => .m (Nat.mul k a)

lemma SNat.scaleNat_toReal (k : Nat) (x : SNat) :
    (SNat.scaleNat k x).toReal = (k : ℝ) * x.toReal := by
  cases x <;> simp [SNat.scaleNat, SNat.toReal, Nat.mul_eq]

/-- Monomial equality in pure `Nat`. -/
@[inline] def monoEq5 (m1 m2 : Mono5) : Bool :=
  Nat.beq m1.1 m2.1 && Nat.beq m1.2.1 m2.2.1 &&
  Nat.beq m1.2.2.1 m2.2.2.1 && Nat.beq m1.2.2.2.1 m2.2.2.2.1 &&
  Nat.beq m1.2.2.2.2 m2.2.2.2.2

/-- Monomial lexicographic comparison in pure `Nat`. -/
@[inline] def monoLt5 (m1 m2 : Mono5) : Bool :=
  if Nat.blt m1.1 m2.1 then true
  else if Nat.beq m1.1 m2.1 then
    if Nat.blt m1.2.1 m2.2.1 then true
    else if Nat.beq m1.2.1 m2.2.1 then
      if Nat.blt m1.2.2.1 m2.2.2.1 then true
      else if Nat.beq m1.2.2.1 m2.2.2.1 then
        if Nat.blt m1.2.2.2.1 m2.2.2.2.1 then true
        else if Nat.beq m1.2.2.2.1 m2.2.2.2.1 then Nat.blt m1.2.2.2.2 m2.2.2.2.2
        else false
      else false
    else false
  else false

lemma monoEq5_sound {m1 m2 : Mono5} (h : monoEq5 m1 m2 = true) : m1 = m2 := by
  rcases m1 with ⟨a1, b1, c1, d1, e1⟩
  rcases m2 with ⟨a2, b2, c2, d2, e2⟩
  simp only [monoEq5, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩
  subst ha; subst hb; subst hc; subst hd; subst he; rfl

/-- Monomial product in pure `Nat`. -/
@[inline] def monoMul5 (m1 m2 : Mono5) : Mono5 :=
  (Nat.add m1.1 m2.1, Nat.add m1.2.1 m2.2.1, Nat.add m1.2.2.1 m2.2.2.1,
   Nat.add m1.2.2.2.1 m2.2.2.2.1, Nat.add m1.2.2.2.2 m2.2.2.2.2)

/-- Real evaluation of a 5-variable monomial. -/
def evalMono5 (m : Mono5) (x0 x1 x2 x3 x4 : ℝ) : ℝ :=
  x0 ^ m.1 * x1 ^ m.2.1 * x2 ^ m.2.2.1 * x3 ^ m.2.2.2.1 * x4 ^ m.2.2.2.2

lemma evalMono5_mul (m1 m2 : Mono5) (x0 x1 x2 x3 x4 : ℝ) :
    evalMono5 (monoMul5 m1 m2) x0 x1 x2 x3 x4 =
      evalMono5 m1 x0 x1 x2 x3 x4 * evalMono5 m2 x0 x1 x2 x3 x4 := by
  simp only [evalMono5, monoMul5, Nat.add_eq, pow_add]
  ring

/-- Polynomial as list of `(monomial, SNat coefficient)` pairs. -/
abbrev Poly5 := List (Mono5 × SNat)

/-- Real evaluation of a 5-variable polynomial. -/
def evalPoly5 : Poly5 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _, _, _ => 0
  | (m, c) :: rest, x0, x1, x2, x3, x4 =>
      c.toReal * evalMono5 m x0 x1 x2 x3 x4 + evalPoly5 rest x0 x1 x2 x3 x4

lemma evalPoly5_append (p q : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (p ++ q) x0 x1 x2 x3 x4 =
      evalPoly5 p x0 x1 x2 x3 x4 + evalPoly5 q x0 x1 x2 x3 x4 := by
  induction p with
  | nil => simp [evalPoly5]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [List.cons_append, evalPoly5, ih]
    ring

/-- Insert a term into a sorted `Poly5`, merging identical monomials and dropping zeros. -/
def insertTerm5 (m : Mono5) (c : SNat) : Poly5 → Poly5
  | [] => if c.isZero then [] else [(m, c)]
  | (m', c') :: rest =>
    if monoEq5 m m' then
      let s := SNat.add c c'
      if s.isZero then rest else (m', s) :: rest
    else if monoLt5 m m' then
      if c.isZero then (m', c') :: rest else (m, c) :: (m', c') :: rest
    else
      (m', c') :: insertTerm5 m c rest

lemma evalPoly5_insertTerm5 (m : Mono5) (c : SNat) (p : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (insertTerm5 m c p) x0 x1 x2 x3 x4 =
      c.toReal * evalMono5 m x0 x1 x2 x3 x4 + evalPoly5 p x0 x1 x2 x3 x4 := by
  induction p with
  | nil =>
    unfold insertTerm5
    cases hz : c.isZero
    · simp [evalPoly5]
    · simp only [↓reduceIte, evalPoly5, SNat.toReal_eq_zero_of_isZero hz, zero_mul, add_zero]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    unfold insertTerm5
    by_cases heq : monoEq5 m m' = true
    · simp only [heq, ↓reduceIte]
      have hm : m = m' := monoEq5_sound heq
      subst hm
      cases hz : (SNat.add c c').isZero
      · simp only [Bool.false_eq_true, ↓reduceIte, evalPoly5, SNat.add_toReal]
        ring
      · simp only [↓reduceIte, evalPoly5]
        have hsum : c.toReal + c'.toReal = 0 := by
          rw [← SNat.add_toReal, SNat.toReal_eq_zero_of_isZero hz]
        calc evalPoly5 rest x0 x1 x2 x3 x4
            = (c.toReal + c'.toReal) * evalMono5 m x0 x1 x2 x3 x4 +
                evalPoly5 rest x0 x1 x2 x3 x4 := by rw [hsum, zero_mul, zero_add]
          _ = c.toReal * evalMono5 m x0 x1 x2 x3 x4 +
                (c'.toReal * evalMono5 m x0 x1 x2 x3 x4 + evalPoly5 rest x0 x1 x2 x3 x4) := by ring
    · have heqf : monoEq5 m m' = false := Bool.eq_false_iff.mpr heq
      simp only [heqf, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : monoLt5 m m' = true
      · simp only [hlt, ↓reduceIte]
        cases hz : c.isZero
        · simp only [Bool.false_eq_true, ↓reduceIte, evalPoly5]
        · simp only [↓reduceIte, evalPoly5, SNat.toReal_eq_zero_of_isZero hz, zero_mul, zero_add]
      · have hltf : monoLt5 m m' = false := Bool.eq_false_iff.mpr hlt
        simp only [hltf, Bool.false_eq_true, ↓reduceIte, evalPoly5, ih]
        ring

/-- Canonical normalization of a `Poly5` (sorted, merged, zero-free). -/
def polyNorm5 (p : Poly5) : Poly5 :=
  p.foldl (fun acc tc => insertTerm5 tc.1 tc.2 acc) []

private lemma evalPoly5_foldl_insert (p acc : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (p.foldl (fun a tc => insertTerm5 tc.1 tc.2 a) acc) x0 x1 x2 x3 x4 =
      evalPoly5 acc x0 x1 x2 x3 x4 + evalPoly5 p x0 x1 x2 x3 x4 := by
  induction p generalizing acc with
  | nil => simp [evalPoly5]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [List.foldl_cons, ih, evalPoly5_insertTerm5, evalPoly5]
    ring

lemma evalPoly5_norm (p : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (polyNorm5 p) x0 x1 x2 x3 x4 = evalPoly5 p x0 x1 x2 x3 x4 := by
  unfold polyNorm5
  rw [evalPoly5_foldl_insert]
  simp [evalPoly5]

/-- Pure `Nat` polynomial addition (normalized). -/
def polyAdd5 (p q : Poly5) : Poly5 :=
  q.foldl (fun acc tc => insertTerm5 tc.1 tc.2 acc) (polyNorm5 p)

lemma evalPoly5_add (p q : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (polyAdd5 p q) x0 x1 x2 x3 x4 =
      evalPoly5 p x0 x1 x2 x3 x4 + evalPoly5 q x0 x1 x2 x3 x4 := by
  unfold polyAdd5
  rw [evalPoly5_foldl_insert, evalPoly5_norm]

/-- Pure `Nat` scalar multiplication on `Poly5`. -/
def polyScaleNat5 (k : Nat) (p : Poly5) : Poly5 :=
  if Nat.beq k 0 then [] else p.map fun tc => (tc.1, SNat.scaleNat k tc.2)

lemma evalPoly5_scaleNat (k : Nat) (p : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (polyScaleNat5 k p) x0 x1 x2 x3 x4 =
      (k : ℝ) * evalPoly5 p x0 x1 x2 x3 x4 := by
  unfold polyScaleNat5
  by_cases hk : k = 0
  · subst hk; simp [evalPoly5]
  · have hbeq : Nat.beq k 0 = false := by
      cases h : Nat.beq k 0
      · rfl
      · exact absurd (Nat.beq_eq.mp h) hk
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [evalPoly5]
    | cons hd tl ih =>
      rcases hd with ⟨m, c⟩
      simp only [List.map_cons, evalPoly5, SNat.scaleNat_toReal, ih]
      ring

/-- Pure `SNat` scalar multiplication on `Poly5`. -/
def polyScaleSNat5 (k : SNat) (p : Poly5) : Poly5 :=
  if k.isZero then [] else p.map fun tc => (tc.1, SNat.mul k tc.2)

lemma evalPoly5_scaleSNat (k : SNat) (p : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (polyScaleSNat5 k p) x0 x1 x2 x3 x4 =
      k.toReal * evalPoly5 p x0 x1 x2 x3 x4 := by
  unfold polyScaleSNat5
  cases hz : k.isZero
  · simp only [Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [evalPoly5]
    | cons hd tl ih =>
      rcases hd with ⟨m, c⟩
      simp only [List.map_cons, evalPoly5, SNat.mul_toReal, ih]
      ring
  · simp only [↓reduceIte, evalPoly5, SNat.toReal_eq_zero_of_isZero hz, zero_mul]

/-- Pure `Nat` polynomial negation. -/
def polyNeg5 (p : Poly5) : Poly5 :=
  p.map fun tc => (tc.1, SNat.neg tc.2)

lemma evalPoly5_neg (p : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (polyNeg5 p) x0 x1 x2 x3 x4 = -evalPoly5 p x0 x1 x2 x3 x4 := by
  induction p with
  | nil => simp [polyNeg5, evalPoly5]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [polyNeg5, List.map_cons, evalPoly5, SNat.neg_toReal] at ih ⊢
    linarith

/-- Multiply a single term by a polynomial (accumulating into `acc`). -/
def mulTermAcc5 (m : Mono5) (c : SNat) (q acc : Poly5) : Poly5 :=
  if c.isZero then acc
  else q.foldl (fun a tc => insertTerm5 (monoMul5 m tc.1) (SNat.mul c tc.2) a) acc

private lemma evalPoly5_mulTermAcc5 (m : Mono5) (c : SNat) (q acc : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (mulTermAcc5 m c q acc) x0 x1 x2 x3 x4 =
      evalPoly5 acc x0 x1 x2 x3 x4 +
        c.toReal * evalMono5 m x0 x1 x2 x3 x4 * evalPoly5 q x0 x1 x2 x3 x4 := by
  unfold mulTermAcc5
  cases hz : c.isZero
  · simp only [Bool.false_eq_true, ↓reduceIte]
    induction q generalizing acc with
    | nil => simp [evalPoly5]
    | cons hd tl ih =>
      rcases hd with ⟨m', c'⟩
      simp only [List.foldl_cons, ih, evalPoly5_insertTerm5, evalMono5_mul, SNat.mul_toReal, evalPoly5]
      ring
  · simp only [↓reduceIte, SNat.toReal_eq_zero_of_isZero hz, zero_mul, add_zero]

/-- Pure `Nat` polynomial multiplication (canonical normalized output). -/
def polyMul5 (p q : Poly5) : Poly5 :=
  p.foldl (fun acc tc => mulTermAcc5 tc.1 tc.2 q acc) []

private lemma evalPoly5_polyMul5_aux (p q acc : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (p.foldl (fun a tc => mulTermAcc5 tc.1 tc.2 q a) acc) x0 x1 x2 x3 x4 =
      evalPoly5 acc x0 x1 x2 x3 x4 +
        evalPoly5 p x0 x1 x2 x3 x4 * evalPoly5 q x0 x1 x2 x3 x4 := by
  induction p generalizing acc with
  | nil => simp [evalPoly5]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [List.foldl_cons, ih, evalPoly5_mulTermAcc5, evalPoly5]
    ring

lemma evalPoly5_mul (p q : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (polyMul5 p q) x0 x1 x2 x3 x4 =
      evalPoly5 p x0 x1 x2 x3 x4 * evalPoly5 q x0 x1 x2 x3 x4 := by
  unfold polyMul5
  rw [evalPoly5_polyMul5_aux]
  simp [evalPoly5]

/-- Pure `Bool` structural equality of two normalized `Poly5` polynomials. -/
def polyEqRaw5 : Poly5 → Poly5 → Bool
  | [], [] => true
  | (m1, c1) :: r1, (m2, c2) :: r2 =>
      monoEq5 m1 m2 && SNat.beq c1 c2 && polyEqRaw5 r1 r2
  | _, _ => false

lemma evalPoly5_eq_of_polyEqRaw5 : ∀ (p q : Poly5),
    polyEqRaw5 p q = true → ∀ x0 x1 x2 x3 x4 : ℝ,
      evalPoly5 p x0 x1 x2 x3 x4 = evalPoly5 q x0 x1 x2 x3 x4
  | [], [], _, _, _, _, _, _ => rfl
  | (m1, c1) :: r1, (m2, c2) :: r2, h, x0, x1, x2, x3, x4 => by
    simp only [polyEqRaw5, Bool.and_eq_true] at h
    have hm := monoEq5_sound h.1.1
    have hc := SNat.beq_sound c1 c2 h.1.2
    have hr := evalPoly5_eq_of_polyEqRaw5 r1 r2 h.2 x0 x1 x2 x3 x4
    simp only [evalPoly5, hm, hc, hr]
  | [], _ :: _, h, _, _, _, _, _ => by simp [polyEqRaw5] at h
  | _ :: _, [], h, _, _, _, _, _ => by simp [polyEqRaw5] at h

/-- Pure `Bool` equality test of two arbitrary `Poly5` polynomials via normalization. -/
def polyEq5 (p q : Poly5) : Bool :=
  polyEqRaw5 (polyNorm5 p) (polyNorm5 q)

theorem evalPoly5_eq_of_polyEq5 {p q : Poly5} (h : polyEq5 p q = true)
    (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 p x0 x1 x2 x3 x4 = evalPoly5 q x0 x1 x2 x3 x4 := by
  rw [← evalPoly5_norm p, ← evalPoly5_norm q]
  exact evalPoly5_eq_of_polyEqRaw5 _ _ h x0 x1 x2 x3 x4

/-- Expand an `n × n` symmetric `SNat` Gram matrix `W` with monomial basis `basis` into a `Poly5`. -/
def gramRowAcc5 (mi : Mono5) (row : List SNat) (basis : List Mono5) (acc : Poly5) : Poly5 :=
  match row, basis with
  | c :: cs, mj :: ms =>
      gramRowAcc5 mi cs ms (insertTerm5 (monoMul5 mi mj) c acc)
  | _, _ => acc

def gramToPolyAux5 (W : List (List SNat)) (bRow bCol : List Mono5) (acc : Poly5) : Poly5 :=
  match W, bRow with
  | row :: rows, mi :: ms =>
      gramToPolyAux5 rows ms bCol (gramRowAcc5 mi row bCol acc)
  | _, _ => acc

/-- Pure `Nat` polynomial expansion of `v(x)ᵀ W v(x)` where `v_i(x) = evalMono5 basis[i] x`. -/
def gramToPoly5 (W : List (List SNat)) (basis : List Mono5) : Poly5 :=
  gramToPolyAux5 W basis basis []

private lemma evalPoly5_gramRowAcc5 (mi : Mono5) (row : List SNat) (basis : List Mono5)
    (acc : Poly5) (x0 x1 x2 x3 x4 : ℝ) (hlen : row.length = basis.length) :
    evalPoly5 (gramRowAcc5 mi row basis acc) x0 x1 x2 x3 x4 =
      evalPoly5 acc x0 x1 x2 x3 x4 +
        ∑ j : Fin basis.length,
          (getSNatR row j.val) * evalMono5 mi x0 x1 x2 x3 x4 *
            evalMono5 (basis.getD j.val (0, 0, 0, 0, 0)) x0 x1 x2 x3 x4 := by
  induction row generalizing basis acc with
  | nil =>
    cases basis with
    | nil => simp [gramRowAcc5]
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases basis with
    | nil => simp at hlen
    | cons mj ms =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [gramRowAcc5]
      rw [ih ms (insertTerm5 (monoMul5 mi mj) c acc) hlen, evalPoly5_insertTerm5, evalMono5_mul]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      have h0 : getSNatR (c :: cs) 0 = c.toReal := by simp [getSNatR]
      have hm0 : (mj :: ms).getD 0 (0, 0, 0, 0, 0) = mj := rfl
      have htail : ∀ j : Fin ms.length,
          getSNatR (c :: cs) j.succ.val * evalMono5 mi x0 x1 x2 x3 x4 *
            evalMono5 ((mj :: ms).getD j.succ.val (0, 0, 0, 0, 0)) x0 x1 x2 x3 x4 =
          getSNatR cs j.val * evalMono5 mi x0 x1 x2 x3 x4 *
            evalMono5 (ms.getD j.val (0, 0, 0, 0, 0)) x0 x1 x2 x3 x4 := by
        intro j
        simp [getSNatR]
      simp only [Fin.val_zero, h0, hm0, htail]
      ring

private lemma evalPoly5_gramToPolyAux5 (W : List (List SNat)) (bRow bCol : List Mono5)
    (acc : Poly5) (x0 x1 x2 x3 x4 : ℝ)
    (hWlen : W.length = bRow.length)
    (hrowlen : ∀ i : Fin W.length, W[i].length = bCol.length) :
    evalPoly5 (gramToPolyAux5 W bRow bCol acc) x0 x1 x2 x3 x4 =
      evalPoly5 acc x0 x1 x2 x3 x4 +
        ∑ i : Fin bRow.length, ∑ j : Fin bCol.length,
          matEntry W i.val j.val *
            evalMono5 (bRow.getD i.val (0, 0, 0, 0, 0)) x0 x1 x2 x3 x4 *
            evalMono5 (bCol.getD j.val (0, 0, 0, 0, 0)) x0 x1 x2 x3 x4 := by
  induction W generalizing bRow acc with
  | nil =>
    cases bRow with
    | nil => simp [gramToPolyAux5]
    | cons _ _ => simp at hWlen
  | cons row rows ih =>
    cases bRow with
    | nil => simp at hWlen
    | cons mi ms =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hWlen
      simp only [gramToPolyAux5]
      have hr0 : row.length = bCol.length := hrowlen ⟨0, by simp⟩
      have hrtail : ∀ i : Fin rows.length, rows[i].length = bCol.length := fun i =>
        hrowlen ⟨i.val + 1, by simp [i.isLt]⟩
      rw [ih ms (gramRowAcc5 mi row bCol acc) hWlen hrtail,
          evalPoly5_gramRowAcc5 mi row bCol acc x0 x1 x2 x3 x4 hr0]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      have hhead : ∀ j : Fin bCol.length,
          matEntry (row :: rows) 0 j.val = getSNatR row j.val := by
        intro j; simp [matEntry]
      have htail : ∀ (i : Fin ms.length) (j : Fin bCol.length),
          matEntry (row :: rows) i.succ.val j.val = matEntry rows i.val j.val := by
        intro i j; simp [matEntry]
      have hmi0 : (mi :: ms).getD 0 (0, 0, 0, 0, 0) = mi := rfl
      have hmit : ∀ i : Fin ms.length,
          (mi :: ms).getD i.succ.val (0, 0, 0, 0, 0) = ms.getD i.val (0, 0, 0, 0, 0) := by
        intro i; rfl
      simp only [Fin.val_zero, hhead, htail, hmi0, hmit]
      ring

/-- Master `CholeskyNat` PSD theorem lifted directly to `gramToPoly5`! -/
theorem evalPoly5_gramToPoly_nonneg {S2 DEN n : Nat} (hS2 : 0 < S2)
    (W R : List (List SNat)) (basis : List Mono5)
    (hblen : basis.length = n)
    (hmeta : checkMatMeta n W R = true)
    (hrows : checkRowsRange S2 DEN 0 n W R = true)
    (x0 x1 x2 x3 x4 : ℝ) :
    0 ≤ evalPoly5 (gramToPoly5 W basis) x0 x1 x2 x3 x4 := by
  have hm := checkMatMeta_sound n W R hmeta
  have hWlen : W.length = basis.length := by rw [hm.1, hblen]
  have hrowlen : ∀ i : Fin W.length, W[i].length = basis.length := by
    intro i
    have hi : i.val < n := by rw [← hm.1]; exact i.isLt
    have hget := hm.2.2.1 ⟨i.val, hi⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some] at hget
    exact hget.trans hblen.symm
  unfold gramToPoly5
  rw [evalPoly5_gramToPolyAux5 W basis basis [] x0 x1 x2 x3 x4 hWlen hrowlen]
  simp only [evalPoly5, zero_add]
  have hpsd := choleskyNat_psd_of_checks hS2 W R hmeta
    (fun i => checkRowsRange_sound S2 DEN 0 n W R hrows i.val (Nat.zero_le _) i.isLt)
    (fun i => evalMono5 (basis.getD i.val (0, 0, 0, 0, 0)) x0 x1 x2 x3 x4)
  subst hblen
  exact hpsd

/-- Explicit sum-of-squares polynomial `∑_k p_k(x)^2` (for inequality multipliers `S_j`). -/
def sosListToPoly5 : List Poly5 → Poly5
  | [] => []
  | p :: ps => polyAdd5 (polyMul5 p p) (sosListToPoly5 ps)

lemma evalPoly5_sosList_nonneg (ps : List Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    0 ≤ evalPoly5 (sosListToPoly5 ps) x0 x1 x2 x3 x4 := by
  induction ps with
  | nil => simp [sosListToPoly5, evalPoly5]
  | cons p rest ih =>
    simp only [sosListToPoly5, evalPoly5_add, evalPoly5_mul]
    have hsq : 0 ≤ evalPoly5 p x0 x1 x2 x3 x4 * evalPoly5 p x0 x1 x2 x3 x4 :=
      mul_self_nonneg _
    linarith


/-- Linear-time polynomial accumulation into an already-normalized accumulator `acc`. -/
def polyAddFast5 (acc p : Poly5) : Poly5 :=
  p.foldl (fun a tc => insertTerm5 tc.1 tc.2 a) acc

lemma evalPoly5_addFast (acc p : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (polyAddFast5 acc p) x0 x1 x2 x3 x4 =
      evalPoly5 acc x0 x1 x2 x3 x4 + evalPoly5 p x0 x1 x2 x3 x4 := by
  unfold polyAddFast5
  exact evalPoly5_foldl_insert p acc x0 x1 x2 x3 x4

/-- Single-pass sum of a list of polynomials into a canonical normalized `Poly5`. -/
def polySum5 (ps : List Poly5) : Poly5 :=
  ps.foldl polyAddFast5 []

private lemma evalPoly5_polySum5_aux (ps : List Poly5) (acc : Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (ps.foldl polyAddFast5 acc) x0 x1 x2 x3 x4 =
      evalPoly5 acc x0 x1 x2 x3 x4 + (ps.map (fun p => evalPoly5 p x0 x1 x2 x3 x4)).sum := by
  induction ps generalizing acc with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalPoly5_addFast]
    ring

lemma evalPoly5_polySum5 (ps : List Poly5) (x0 x1 x2 x3 x4 : ℝ) :
    evalPoly5 (polySum5 ps) x0 x1 x2 x3 x4 =
      (ps.map (fun p => evalPoly5 p x0 x1 x2 x3 x4)).sum := by
  unfold polySum5
  rw [evalPoly5_polySum5_aux]
  simp [evalPoly5]

/-- Weighted sum of squares `∑ (k, p) ∈ terms, k * p^2` accumulated in a single pass. -/
def sosScaled5 (terms : List (Nat × Poly5)) : Poly5 :=
  terms.foldl (fun acc kp => polyAddFast5 acc (polyScaleNat5 kp.1 (polyMul5 kp.2 kp.2))) []

private lemma evalPoly5_sosScaled5_aux (terms : List (Nat × Poly5)) (acc : Poly5)
    (x0 x1 x2 x3 x4 : ℝ) (hacc : 0 ≤ evalPoly5 acc x0 x1 x2 x3 x4) :
    0 ≤ evalPoly5 (terms.foldl (fun a kp => polyAddFast5 a (polyScaleNat5 kp.1 (polyMul5 kp.2 kp.2))) acc)
          x0 x1 x2 x3 x4 := by
  induction terms generalizing acc with
  | nil => exact hacc
  | cons kp rest ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [evalPoly5_addFast, evalPoly5_scaleNat, evalPoly5_mul]
    have hsq : 0 ≤ evalPoly5 kp.2 x0 x1 x2 x3 x4 * evalPoly5 kp.2 x0 x1 x2 x3 x4 := mul_self_nonneg _
    have hk : (0 : ℝ) ≤ (kp.1 : ℝ) := Nat.cast_nonneg _
    nlinarith

lemma evalPoly5_sosScaled5_nonneg (terms : List (Nat × Poly5)) (x0 x1 x2 x3 x4 : ℝ) :
    0 ≤ evalPoly5 (sosScaled5 terms) x0 x1 x2 x3 x4 := by
  unfold sosScaled5
  apply evalPoly5_sosScaled5_aux
  simp [evalPoly5]

end DK11SOS

/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import DK11SOS.Defs
public import DK11SOS.CertA
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Benchmark A: Certified Global Optimality for the 2-Loop Meshed Hydraulic Pump Network

Proves on the raw nonsmooth Darcy–Weisbach physics (`h_i - h_j = r_e q_e |q_e|` over all
flow directions `q₁, …, q₅ ∈ ℝ`):
1. `hydraulic_2loop_unique_sign_regime`: the pressure-zone specification algebraically
   eliminates all 31 other flow-direction orthants, forcing `q₁ ≥ 0, q₂ ≥ 0, q₃ ≤ 0, q₄ ≥ 0, q₅ ≤ 0`
   (including mandatory flow reversal `q₃ < 0, q₅ < 0`).
2. `hydraulic_2loop_lower_bound`: exact rational Chordal-Sparse Level-2 Putinar SOS lower bound
   `7577 / 1000 ≤ hydraulic2LoopPower s` for EVERY physically feasible state `s`.
3. `hydraulic_2loop_upper_bound`: exact closed-form `Real.sqrt` feasible near-optimal witness satisfying
   every nonlinear equality identically with `hydraulic2LoopPower s ≤ 7579 / 1000`.
-/

@[expose] public section

namespace DK11SOS

/-! ## Step 1: Algebraic Elimination of All 31 Other Flow-Direction Orthants -/

theorem hydraulic_2loop_unique_sign_regime {s : Hydraulic2LoopState}
    (hf : IsFeasibleHydraulic2Loop s) :
    0 ≤ s.q1 ∧ 0 ≤ s.q2 ∧ s.q3 ≤ 0 ∧ -3 ≤ s.q3 ∧ 0 ≤ s.q4 ∧ s.q5 ≤ 0 ∧
    s.q3 < 0 ∧ s.q5 < 0 := by
  rcases hf with ⟨hh0, hq12, hq134, hq235, hq45, hh1, hd1, hd2, hd3, hd4, hd5,
    hw1l, hw1u, hw2l, hw2u, hh2l, hh3l, hh3u, hh4l⟩
  -- 1. h3 ≤ 5 and h4 ≥ 7.5 force q5 * |q5| = h3 - h4 ≤ -2.5 < 0, so q5 < 0.
  have hq5_neg : s.q5 < 0 := by
    by_contra hge
    push Not at hge
    have habs : |s.q5| = s.q5 := abs_of_nonneg hge
    rw [habs] at hd5
    nlinarith [sq_nonneg s.q5]
  -- 2. q4 + q5 = 1 and q5 < 0 force q4 > 1 > 0.
  have hq4_gt1 : 1 < s.q4 := by linarith
  have hq4_nonneg : 0 ≤ s.q4 := by linarith
  -- 3. Rule out q1 < 0: if q1 < 0 then q2 > 3, h2 - h3 = (1/2)(q1² + q2²) > 0 ⇒ q3 > 0 ⇒ q4 < -1.
  have hq1_nonneg : 0 ≤ s.q1 := by
    by_contra hlt
    push Not at hlt
    have hq2_pos : 0 < s.q2 := by linarith
    have ha1 : |s.q1| = -s.q1 := abs_of_neg hlt
    have ha2 : |s.q2| = s.q2 := abs_of_pos hq2_pos
    rw [ha1] at hd1; rw [ha2] at hd2
    have hh23_pos : 0 < s.h2 - s.h3 := by nlinarith [sq_nonneg s.q1, sq_nonneg s.q2]
    have hq3_pos : 0 < s.q3 := by
      by_contra hle
      push Not at hle
      have ha3 : |s.q3| = -s.q3 := abs_of_nonpos hle
      rw [ha3] at hd3
      nlinarith [sq_nonneg s.q3]
    linarith
  -- 4. Rule out q2 < 0: if q2 < 0 then q1 > 3, h1 = h3 - (1/2)q2² ≤ 5 ⇒ h2 = h1 - (1/2)q1² < 1/2 < 2.
  have hq2_nonneg : 0 ≤ s.q2 := by
    by_contra hlt
    push Not at hlt
    have hq1_gt3 : 3 < s.q1 := by linarith
    have ha1 : |s.q1| = s.q1 := abs_of_nonneg hq1_nonneg
    have ha2 : |s.q2| = -s.q2 := abs_of_neg hlt
    rw [ha1] at hd1; rw [ha2] at hd2
    nlinarith [sq_nonneg s.q2]
  -- 5. Rule out q3 ≥ 0: if q3 ≥ 0 then h2 - h3 = q3² ≥ 0 ⇒ 9/2 - 3*q1 ≥ 0 ⇒ q1 ≤ 3/2 ⇒ q4 ≤ 1/2 < 1.
  have hq3_neg : s.q3 < 0 := by
    by_contra hge
    push Not at hge
    have ha1 : |s.q1| = s.q1 := abs_of_nonneg hq1_nonneg
    have ha2 : |s.q2| = s.q2 := abs_of_nonneg hq2_nonneg
    have ha3 : |s.q3| = s.q3 := abs_of_nonneg hge
    rw [ha1] at hd1; rw [ha2] at hd2; rw [ha3] at hd3
    have hq1_le : s.q1 ≤ 3 / 2 := by nlinarith [sq_nonneg s.q3]
    linarith
  -- 6. Loop 1 gives q3² = 3*q1 - 9/2 ≤ 9/2 < 9, hence -3 ≤ q3.
  have hq3_ge : -3 ≤ s.q3 := by
    have ha1 : |s.q1| = s.q1 := abs_of_nonneg hq1_nonneg
    have ha2 : |s.q2| = s.q2 := abs_of_nonneg hq2_nonneg
    have ha3 : |s.q3| = -s.q3 := abs_of_neg hq3_neg
    rw [ha1] at hd1; rw [ha2] at hd2; rw [ha3] at hd3
    have hsq : s.q3 ^ 2 ≤ 9 := by nlinarith
    nlinarith
  exact ⟨hq1_nonneg, hq2_nonneg, le_of_lt hq3_neg, hq3_ge, hq4_nonneg, le_of_lt hq5_neg, hq3_neg, hq5_neg⟩

/-! ## Step 2: Certified Global Lower Bound via Exact Chordal-Sparse Level-2 SOS (`CertA`) -/

private lemma eval_certA_lhs (q1 q3 w1 w2 : ℝ) :
    evalPoly5 certA_lhs_scaled q1 q3 w1 w2 0 =
      (certA_L : ℝ) * (2 * w1 ^ 2 + (3 / 4 : ℝ) * w1 + 4 * w2 ^ 2 +
        (1 / 4 : ℝ) * w2 * (q1 - q3 - 1) - (7577 / 1000 : ℝ)) := by
  simp only [certA_lhs_scaled, evalPoly5_scaleNat, certA_lhs_base, evalPoly5, evalMono5,
    SNat.toReal, certA_L]
  ring

private lemma eval_certA_h0 (q1 q3 w1 w2 : ℝ) :
    evalPoly5 certA_h0 q1 q3 w1 w2 0 =
      2 * ((1 / 2 : ℝ) * q1 ^ 2 - q3 ^ 2 - (1 / 2 : ℝ) * (3 - q1) ^ 2) := by
  simp only [certA_h0, evalPoly5, evalMono5, SNat.toReal]; ring

private lemma eval_certA_h1 (q1 q3 w1 w2 : ℝ) :
    evalPoly5 certA_h1 q1 q3 w1 w2 0 =
      2 * (-q3 ^ 2 + boosterPumpHead (q1 - q3 - 1) w2 -
        (q1 - q3 - 1) ^ 2 - (2 - q1 + q3) ^ 2) := by
  simp only [certA_h1, boosterPumpHead, evalPoly5, evalMono5, SNat.toReal]; ring

theorem hydraulic_2loop_lower_bound (s : Hydraulic2LoopState)
    (hf : IsFeasibleHydraulic2Loop s) :
    (7577 / 1000 : ℝ) ≤ hydraulic2LoopPower s := by
  have hsigns := hydraulic_2loop_unique_sign_regime hf
  rcases hsigns with ⟨hq1, hq2, hq3, hq3l, hq4, hq5, _, _⟩
  rcases hf with ⟨hh0, hq12, hq134, hq235, hq45, hh1, hd1, hd2, hd3, hd4, hd5,
    hw1l, hw1u, hw2l, hw2u, hh2l, hh3l, hh3u, hh4l⟩
  rw [abs_of_nonneg hq1] at hd1
  rw [abs_of_nonneg hq2] at hd2
  rw [abs_of_nonpos hq3] at hd3
  rw [abs_of_nonneg hq4] at hd4
  rw [abs_of_nonpos hq5] at hd5
  have hq2_eq : s.q2 = 3 - s.q1 := by linarith
  have hq4_eq : s.q4 = s.q1 - s.q3 - 1 := by linarith
  have hq5_eq : s.q5 = 2 - s.q1 + s.q3 := by linarith
  have hh1_eq : s.h1 = mainPumpHead s.w1 := by linarith
  have hh2_eq : s.h2 = mainPumpHead s.w1 - (1 / 2 : ℝ) * s.q1 ^ 2 := by
    have : s.q1 * s.q1 = s.q1 ^ 2 := by ring
    linarith [hh1_eq, hd1, this]
  have hh3_eq : s.h3 = mainPumpHead s.w1 - (1 / 2 : ℝ) * (3 - s.q1) ^ 2 := by
    have : s.q2 * s.q2 = (3 - s.q1) ^ 2 := by rw [hq2_eq]; ring
    linarith [hh1_eq, hd2, this]
  have hh4_eq : s.h4 = mainPumpHead s.w1 - (1 / 2 : ℝ) * (3 - s.q1) ^ 2 + (2 - s.q1 + s.q3) ^ 2 := by
    have : s.q5 * -s.q5 = -(2 - s.q1 + s.q3) ^ 2 := by rw [hq5_eq]; ring
    linarith [hh3_eq, hd5, this]
  -- Equality polynomials vanish identically
  have hh0_zero : evalPoly5 certA_h0 s.q1 s.q3 s.w1 s.w2 0 = 0 := by
    rw [eval_certA_h0]
    have : s.q3 * -s.q3 = -(s.q3 ^ 2) := by ring
    linarith [hh2_eq, hh3_eq, hd3, this]
  have hh1_zero : evalPoly5 certA_h1 s.q1 s.q3 s.w1 s.w2 0 = 0 := by
    rw [eval_certA_h1, boosterPumpHead]
    have hq4s : s.q4 * s.q4 = (s.q1 - s.q3 - 1) ^ 2 := by rw [hq4_eq]; ring
    have hq3s : s.q3 * -s.q3 = -(s.q3 ^ 2) := by ring
    have hq5s : s.q5 * -s.q5 = -(2 - s.q1 + s.q3) ^ 2 := by rw [hq5_eq]; ring
    simp only [boosterPumpHead] at hd4
    rw [hq4_eq] at hd4
    linarith [hd3, hd4, hd5, hq4s, hq3s, hq5s]
  -- All 17 inequality polynomials are nonnegative on feasible s
  have hg0 : 0 ≤ evalPoly5 certA_g0 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g0 s.q1 s.q3 s.w1 s.w2 0 = s.q1 := by
      simp only [certA_g0, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; exact hq1
  have hg1 : 0 ≤ evalPoly5 certA_g1 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g1 s.q1 s.q3 s.w1 s.w2 0 = 3 - s.q1 := by
      simp only [certA_g1, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hq2, hq2_eq]
  have hg2 : 0 ≤ evalPoly5 certA_g2 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g2 s.q1 s.q3 s.w1 s.w2 0 = -s.q3 := by
      simp only [certA_g2, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hq3]
  have hg3 : 0 ≤ evalPoly5 certA_g3 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g3 s.q1 s.q3 s.w1 s.w2 0 = s.q1 - s.q3 - 1 := by
      simp only [certA_g3, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hq4, hq4_eq]
  have hg4 : 0 ≤ evalPoly5 certA_g4 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g4 s.q1 s.q3 s.w1 s.w2 0 = -(2 - s.q1 + s.q3) := by
      simp only [certA_g4, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hq5, hq5_eq]
  have hg5 : 0 ≤ evalPoly5 certA_g5 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g5 s.q1 s.q3 s.w1 s.w2 0 = 5 * (s.w1 - 2 / 5) := by
      simp only [certA_g5, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hw1l]
  have hg6 : 0 ≤ evalPoly5 certA_g6 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g6 s.q1 s.q3 s.w1 s.w2 0 = 2 * (3 / 2 - s.w1) := by
      simp only [certA_g6, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hw1u]
  have hg7 : 0 ≤ evalPoly5 certA_g7 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g7 s.q1 s.q3 s.w1 s.w2 0 = s.w2 := by
      simp only [certA_g7, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; exact hw2l
  have hg8 : 0 ≤ evalPoly5 certA_g8 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g8 s.q1 s.q3 s.w1 s.w2 0 = 2 * (3 / 2 - s.w2) := by
      simp only [certA_g8, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hw2u]
  have hg9 : 0 ≤ evalPoly5 certA_g9 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g9 s.q1 s.q3 s.w1 s.w2 0 = 4 * (5 - (mainPumpHead s.w1 - (1 / 2 : ℝ) * (3 - s.q1) ^ 2)) := by
      simp only [certA_g9, mainPumpHead, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hh3_eq, hh3u]
  have hg10 : 0 ≤ evalPoly5 certA_g10 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g10 s.q1 s.q3 s.w1 s.w2 0 = 4 * ((mainPumpHead s.w1 - (1 / 2 : ℝ) * s.q1 ^ 2) - 2) := by
      simp only [certA_g10, mainPumpHead, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hh2_eq, hh2l]
  have hg11 : 0 ≤ evalPoly5 certA_g11 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g11 s.q1 s.q3 s.w1 s.w2 0 = 4 * ((mainPumpHead s.w1 - (1 / 2 : ℝ) * (3 - s.q1) ^ 2) - 2) := by
      simp only [certA_g11, mainPumpHead, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hh3_eq, hh3l]
  have hg12 : 0 ≤ evalPoly5 certA_g12 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g12 s.q1 s.q3 s.w1 s.w2 0 = 4 * ((mainPumpHead s.w1 - (1 / 2 : ℝ) * (3 - s.q1) ^ 2 + (2 - s.q1 + s.q3) ^ 2) - 15 / 2) := by
      simp only [certA_g12, mainPumpHead, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hh4_eq, hh4l]
  have hg13 : 0 ≤ evalPoly5 certA_g13 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g13 s.q1 s.q3 s.w1 s.w2 0 = s.q1 * (3 - s.q1) := by
      simp only [certA_g13, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h, ← hq2_eq]; exact mul_nonneg hq1 hq2
  have hg14 : 0 ≤ evalPoly5 certA_g14 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g14 s.q1 s.q3 s.w1 s.w2 0 = (s.q3 + 3) * (-s.q3) := by
      simp only [certA_g14, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; exact mul_nonneg (by linarith only [hq3l]) (by linarith only [hq3])
  have hg15 : 0 ≤ evalPoly5 certA_g15 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g15 s.q1 s.q3 s.w1 s.w2 0 = 10 * ((s.w1 - 2 / 5) * (3 / 2 - s.w1)) := by
      simp only [certA_g15, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; exact mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hw1l]) (by linarith only [hw1u]))
  have hg16 : 0 ≤ evalPoly5 certA_g16 s.q1 s.q3 s.w1 s.w2 0 := by
    have h : evalPoly5 certA_g16 s.q1 s.q3 s.w1 s.w2 0 = 2 * (s.w2 * (3 / 2 - s.w2)) := by
      simp only [certA_g16, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; exact mul_nonneg (by norm_num) (mul_nonneg hw2l (by linarith only [hw2u]))
  -- Both chordal clique Gram matrices are PSD via CholeskyNat
  have hQ0 : 0 ≤ evalPoly5 certA_Q0_term s.q1 s.q3 s.w1 s.w2 0 := by
    simp only [certA_Q0_term, evalPoly5_scaleNat]
    exact mul_nonneg (Nat.cast_nonneg _)
      (evalPoly5_gramToPoly_nonneg (by decide) certA_Q0_W certA_Q0_R certA_Q0_basis rfl
        certA_Q0_meta certA_Q0_rows s.q1 s.q3 s.w1 s.w2 0)
  have hQ1 : 0 ≤ evalPoly5 certA_Q1_term s.q1 s.q3 s.w1 s.w2 0 := by
    simp only [certA_Q1_term, evalPoly5_scaleNat]
    exact mul_nonneg (Nat.cast_nonneg _)
      (evalPoly5_gramToPoly_nonneg (by decide) certA_Q1_W certA_Q1_R certA_Q1_basis rfl
        certA_Q1_meta certA_Q1_rows s.q1 s.q3 s.w1 s.w2 0)
  -- Putinar polynomial identity certified by kernel rfl
  have hid := evalPoly5_eq_of_polyEq5 certA_poly_eq s.q1 s.q3 s.w1 s.w2 0
  rw [eval_certA_lhs] at hid
  have hrhs_nonneg : 0 ≤ evalPoly5 certA_rhs_scaled s.q1 s.q3 s.w1 s.w2 0 := by
    simp only [certA_rhs_scaled, certA_rhs_list, evalPoly5_polySum5, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    have hSg0 : 0 ≤ evalPoly5 certA_Sg0_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg0_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg0
    have hSg1 : 0 ≤ evalPoly5 certA_Sg1_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg1_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg1
    have hSg2 : 0 ≤ evalPoly5 certA_Sg2_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg2_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg2
    have hSg3 : 0 ≤ evalPoly5 certA_Sg3_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg3_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg3
    have hSg4 : 0 ≤ evalPoly5 certA_Sg4_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg4_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg4
    have hSg5 : 0 ≤ evalPoly5 certA_Sg5_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg5_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg5
    have hSg6 : 0 ≤ evalPoly5 certA_Sg6_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg6_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg6
    have hSg7 : 0 ≤ evalPoly5 certA_Sg7_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg7_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg7
    have hSg8 : 0 ≤ evalPoly5 certA_Sg8_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg8_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg8
    have hSg9 : 0 ≤ evalPoly5 certA_Sg9_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg9_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg9
    have hSg10 : 0 ≤ evalPoly5 certA_Sg10_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg10_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg10
    have hSg11 : 0 ≤ evalPoly5 certA_Sg11_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg11_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg11
    have hSg12 : 0 ≤ evalPoly5 certA_Sg12_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg12_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg12
    have hSg13 : 0 ≤ evalPoly5 certA_Sg13_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg13_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg13
    have hSg14 : 0 ≤ evalPoly5 certA_Sg14_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg14_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg14
    have hSg15 : 0 ≤ evalPoly5 certA_Sg15_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg15_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg15
    have hSg16 : 0 ≤ evalPoly5 certA_Sg16_term s.q1 s.q3 s.w1 s.w2 0 := by
      rw [certA_Sg16_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg16
    have hLh0 : evalPoly5 certA_Lh0_term s.q1 s.q3 s.w1 s.w2 0 = 0 := by
      simp only [certA_Lh0_term, evalPoly5_scaleNat, evalPoly5_mul, hh0_zero, mul_zero]
    have hLh1 : evalPoly5 certA_Lh1_term s.q1 s.q3 s.w1 s.w2 0 = 0 := by
      simp only [certA_Lh1_term, evalPoly5_scaleNat, evalPoly5_mul, hh1_zero, mul_zero]
    linarith only [hQ0, hQ1, hSg0, hSg1, hSg2, hSg3, hSg4, hSg5, hSg6, hSg7, hSg8,
      hSg9, hSg10, hSg11, hSg12, hSg13, hSg14, hSg15, hSg16, hLh0, hLh1]
  have hL_pos : (0 : ℝ) < (certA_L : ℝ) := by norm_num [certA_L]
  have hprod : 0 ≤ (certA_L : ℝ) * (2 * s.w1 ^ 2 + (3 / 4 : ℝ) * s.w1 + 4 * s.w2 ^ 2 +
      (1 / 4 : ℝ) * s.w2 * (s.q1 - s.q3 - 1) - (7577 / 1000 : ℝ)) := by linarith [hid, hrhs_nonneg]
  have hdiff : 0 ≤ 2 * s.w1 ^ 2 + (3 / 4 : ℝ) * s.w1 + 4 * s.w2 ^ 2 +
      (1 / 4 : ℝ) * s.w2 * (s.q1 - s.q3 - 1) - (7577 / 1000 : ℝ) :=
    nonneg_of_mul_nonneg_right hprod hL_pos
  simp only [hydraulic2LoopPower, hq4_eq]
  linarith

/-! ## Step 3: Exact Closed-Form `Real.sqrt` Feasible Near-Optimal Witness Witness (`≤ 7579 / 1000`) -/

private lemma sqrt_ge_of_sq_le {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ x) : a ≤ Real.sqrt x := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt h

private lemma sqrt_le_of_le_sq {b x : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) : Real.sqrt x ≤ b := by
  rw [← Real.sqrt_sq hb]
  exact Real.sqrt_le_sqrt h

theorem hydraulic_2loop_upper_bound :
    ∃ s : Hydraulic2LoopState,
      IsFeasibleHydraulic2Loop s ∧ hydraulic2LoopPower s ≤ (7579 / 1000 : ℝ) := by
  let q1 : ℝ := 5417 / 2500
  let q2 : ℝ := 2083 / 2500
  let s3 : ℝ := Real.sqrt (5001 / 2500)
  let q3 : ℝ := -s3
  let q4 : ℝ := q1 - q3 - 1
  let q5 : ℝ := q2 + q3 - 1
  let h3 : ℝ := 5
  let h1 : ℝ := h3 + (1 / 2) * q2 ^ 2
  let h2 : ℝ := h1 - (1 / 2) * q1 ^ 2
  let h4 : ℝ := h3 + q5 ^ 2
  let rad1 : ℝ := 9 / 4 + 48 * (9 / 4 + h1)
  let sw1 : ℝ := Real.sqrt rad1
  let w1 : ℝ := (-3 / 2 + sw1) / 24
  let C2 : ℝ := s3 ^ 2 + (3 / 2) * q4 ^ 2 + q5 ^ 2
  let rad2 : ℝ := (1 / 4) * q4 ^ 2 + 40 * C2
  let sw2 : ℝ := Real.sqrt rad2
  let w2 : ℝ := (-(1 / 2) * q4 + sw2) / 20
  -- Rational brackets on s3, sw1, sw2
  have hs3_sq : s3 ^ 2 = 5001 / 2500 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (28287 / 20000 : ℝ) ≤ s3 := sqrt_ge_of_sq_le (by norm_num) (by norm_num)
  have hs3_hi : s3 ≤ (35359 / 25000 : ℝ) := sqrt_le_of_le_sq (by norm_num) (by norm_num)
  have hrad1_pos : 0 ≤ rad1 := by simp only [rad1, h1, h3, q2]; norm_num
  have hsw1_sq : sw1 ^ 2 = rad1 := Real.sq_sqrt hrad1_pos
  have hsw1_lo : (478873 / 25000 : ℝ) ≤ sw1 :=
    sqrt_ge_of_sq_le (by norm_num) (by simp only [rad1, h1, h3, q2]; norm_num)
  have hsw1_hi : sw1 ≤ (1915493 / 100000 : ℝ) :=
    sqrt_le_of_le_sq (by norm_num) (by simp only [rad1, h1, h3, q2]; norm_num)
  have hq4_lo : (5417 / 2500 - 1 + 28287 / 20000 : ℝ) ≤ q4 := by simp only [q4, q3, q1]; linarith
  have hq4_hi : q4 ≤ (5417 / 2500 - 1 + 35359 / 25000 : ℝ) := by simp only [q4, q3, q1]; linarith
  have hq5_lo : -(1 - 2083 / 2500 + 35359 / 25000 : ℝ) ≤ q5 := by simp only [q5, q3, q2]; linarith
  have hq5_hi : q5 ≤ -(1 - 2083 / 2500 + 28287 / 20000 : ℝ) := by simp only [q5, q3, q2]; linarith
  have hrad2_pos : 0 ≤ rad2 := by
    simp only [rad2, C2]
    positivity
  have hsw2_sq : sw2 ^ 2 = rad2 := Real.sq_sqrt hrad2_pos
  have hsw2_ge_q4 : (1 / 2) * q4 ≤ sw2 := by
    have h : ((1 / 2) * q4) ^ 2 ≤ rad2 := by simp only [rad2, C2]; nlinarith [sq_nonneg s3, sq_nonneg q4, sq_nonneg q5]
    exact sqrt_ge_of_sq_le (by linarith) h
  have hrad2_le : rad2 ≤ (2411281 / 100000 : ℝ) ^ 2 := by
    simp only [rad2, C2]
    rw [hs3_sq]
    nlinarith
  have hsw2_hi : sw2 ≤ (2411281 / 100000 : ℝ) := sqrt_le_of_le_sq (by norm_num) hrad2_le
  -- Construct feasible state
  refine ⟨⟨q1, q2, q3, q4, q5, 0, h1, h2, h3, h4, w1, w2⟩, ?_, ?_⟩
  · -- Prove every physical constraint identically!
    have hq1_pos : 0 ≤ q1 := by norm_num [q1]
    have hq2_pos : 0 ≤ q2 := by norm_num [q2]
    have hq3_neg : q3 ≤ 0 := by simp only [q3]; linarith
    have hq4_pos : 0 ≤ q4 := by linarith
    have hq5_neg : q5 ≤ 0 := by linarith
    refine ⟨rfl, by norm_num [q1, q2], by simp only [q4]; ring,
      by simp only [q5]; ring, by simp only [q4, q5, q1, q2]; ring, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Main pump curve
      simp only [mainPumpHead, w1, sub_zero]
      have hquad : 12 * ((-3 / 2 + sw1) / 24) ^ 2 + 1 / 2 * ((-3 / 2 + sw1) / 24) * 3 - 1 / 4 * 3 ^ 2 =
          (sw1 ^ 2 - 9 / 4) / 48 - 9 / 4 := by ring
      rw [hquad, hsw1_sq]
      simp only [rad1]; ring
    · -- Pipe 1 Darcy–Weisbach
      rw [abs_of_nonneg hq1_pos]; simp only [h2]; ring
    · -- Pipe 2 Darcy–Weisbach
      rw [abs_of_nonneg hq2_pos]; simp only [h1]; ring
    · -- Pipe 3 Darcy–Weisbach (Loop 1!)
      rw [abs_of_nonpos hq3_neg]
      have : h2 - h3 = (1 / 2) * q2 ^ 2 - (1 / 2) * q1 ^ 2 := by simp only [h2, h1]; ring
      rw [this]
      simp only [q3, q1, q2]
      have hsq : -s3 * -(-s3) = -(s3 ^ 2) := by ring
      rw [hsq, hs3_sq]; norm_num
    · -- Pipe 4 + Booster Pump Darcy–Weisbach (Loop 2!)
      rw [abs_of_nonneg hq4_pos]
      simp only [boosterPumpHead, w2]
      have hquad2 : 10 * ((-(1 / 2) * q4 + sw2) / 20) ^ 2 +
          1 / 2 * ((-(1 / 2) * q4 + sw2) / 20) * q4 - 1 / 2 * q4 ^ 2 =
          (sw2 ^ 2 - (1 / 4) * q4 ^ 2) / 40 - (1 / 2) * q4 ^ 2 := by ring
      rw [hquad2, hsw2_sq]
      simp only [rad2, C2, h4, h2, h1]
      have hloop1 : (1 / 2 : ℝ) * q2 ^ 2 - (1 / 2 : ℝ) * q1 ^ 2 = -(s3 ^ 2) := by
        rw [hs3_sq]; norm_num [q1, q2]
      linarith
    · -- Pipe 5 Darcy–Weisbach
      rw [abs_of_nonpos hq5_neg]; simp only [h4]; ring
    · -- w1 ≥ 2/5
      simp only [w1]; linarith
    · -- w1 ≤ 3/2
      simp only [w1]; linarith
    · -- w2 ≥ 0
      simp only [w2]; linarith
    · -- w2 ≤ 3/2
      simp only [w2]; linarith
    · -- h2 ≥ 2
      simp only [h2, h1, h3, q1, q2]; norm_num
    · -- h3 ≥ 2
      simp only [h3]; norm_num
    · -- h3 ≤ 5
      simp only [h3]; norm_num
    · -- h4 ≥ 15/2
      simp only [h4, h3]; nlinarith
  · -- Prove objective ≤ 7579 / 1000
    simp only [hydraulic2LoopPower]
    have hw1_hi : w1 ≤ (1915493 / 100000 - 3 / 2) / 24 := by simp only [w1]; linarith
    have hw1_pos : 0 ≤ w1 := by simp only [w1]; linarith
    have hw2_hi : w2 ≤ (2411281 / 100000 - (1 / 2) * (5417 / 2500 - 1 + 28287 / 20000)) / 20 := by
      simp only [w2]; linarith
    have hw2_pos : 0 ≤ w2 := by simp only [w2]; linarith
    nlinarith

end DK11SOS

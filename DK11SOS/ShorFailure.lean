/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import DK11SOS.Defs
public import DK11SOS.CertShor
import DK11SOS.BenchmarkA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Machine-Checked Relaxation Embeddings and Strict Failure of Level-1 Relaxations

Proves BOTH directions for our relaxations on Benchmarks A and B:
1. **Formal Relaxation Soundness (Embeddings):**
   - `feasibleA_implies_oneSidedFriction`: every feasible Benchmark A state lies in the
     one-sided Darcy–Weisbach friction relaxation `IsFeasibleHydraulic2LoopOneSidedFriction`.
   - `feasibleA_implies_shorA`: every feasible Benchmark A state embeds as a rank-1 PSD
     moment matrix `M = v vᵀ` in `IsFeasibleHydraulic2LoopShor` with identical objective.
   - `feasibleB_implies_shorB`: every feasible Benchmark B state embeds as a rank-1 PSD
     moment matrix `M = v vᵀ` in `IsFeasibleDH4GLoopedShor` with identical objective.
2. **Strict Failure Counterexamples:**
   - **Benchmark A — One-Sided Darcy–Weisbach Friction Relaxation:** explicit rational point
     achieving pumping power `237 / 50 = 4.74 < 7577 / 1000` (`37.4%` certified gap below LB).
   - **Benchmark A — Box-Strengthened Level-1 Shor SDP:** explicit `5 × 5` symmetric PSD
     moment matrix `M_A ⪰ 0` (`CholeskyNat`-certified) with objective
     `≤ 101 / 20 = 5.05 < 7577 / 1000` (`≥ 33.35%` certified gap below LB).
   - **Benchmark B — Box-Strengthened Level-1 Shor SDP:** explicit `6 × 6` symmetric PSD
     moment matrix `M_B ⪰ 0` (`CholeskyNat`-certified) with objective
     `≤ 393 / 20 = 19.65 < 511 / 25 = 20.44` (`≥ 3.86%` certified gap below LB).
-/

@[expose] public section

namespace DK11SOS

open scoped BigOperators

/-! ## 0. Formal Relaxation Embeddings (Proving Each Relaxation Contains the Physical Feasible Set) -/

private lemma rank1_psd {n : Nat} (u v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * v i * v j := by
  have h : (∑ i : Fin n, ∑ j : Fin n, (u i * u j) * v i * v j) =
      (∑ i : Fin n, u i * v i) * (∑ j : Fin n, u j * v j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  exact mul_self_nonneg _

theorem feasibleA_implies_oneSidedFriction (s : Hydraulic2LoopState)
    (hf : IsFeasibleHydraulic2Loop s) :
    IsFeasibleHydraulic2LoopOneSidedFriction s := by
  have hsigns := hydraulic_2loop_unique_sign_regime hf
  rcases hsigns with ⟨hq1, hq2, hq3, _, hq4, hq5, _, _⟩
  rcases hf with ⟨hh0, hq12, hq134, hq235, hq45, hh1, hd1, hd2, hd3, hd4, hd5,
    hw1l, hw1u, hw2l, hw2u, hh2l, hh3l, hh3u, hh4l⟩
  rw [abs_of_nonneg hq1] at hd1
  rw [abs_of_nonneg hq2] at hd2
  rw [abs_of_nonpos hq3] at hd3
  rw [abs_of_nonneg hq4] at hd4
  rw [abs_of_nonpos hq5] at hd5
  refine ⟨hh0, hq12, hq134, hq235, hq45, hq1, hq2, hq3, hq4, hq5, hh1,
    ?_, ?_, ?_, ?_, ?_, hw1l, hw1u, hw2l, hw2u, hh2l, hh3l, hh3u, hh4l⟩
  · have : s.q1 * s.q1 = s.q1 ^ 2 := by ring
    linarith only [hd1, this]
  · have : s.q2 * s.q2 = s.q2 ^ 2 := by ring
    linarith only [hd2, this]
  · have : s.q3 * -s.q3 = -(s.q3 ^ 2) := by ring
    linarith only [hd3, this]
  · have : s.q4 * s.q4 = s.q4 ^ 2 := by ring
    linarith only [hd4, this]
  · have : s.q5 * -s.q5 = -(s.q5 ^ 2) := by ring
    linarith only [hd5, this]

theorem feasibleA_implies_shorA (s : Hydraulic2LoopState)
    (hf : IsFeasibleHydraulic2Loop s) :
    ∃ M : Fin 5 → Fin 5 → ℝ,
      IsFeasibleHydraulic2LoopShor M ∧ shorHydraulicPower M = hydraulic2LoopPower s := by
  have hsigns := hydraulic_2loop_unique_sign_regime hf
  rcases hsigns with ⟨hq1, hq2, hq3, hq3l, hq4, hq5, _, _⟩
  rcases hf with ⟨hh0, hq12, hq134, hq235, hq45, hh1, hd1, hd2, hd3, hd4, hd5,
    hw1l, hw1u, hw2l, hw2u, hh2l, hh3l, hh3u, hh4l⟩
  rw [abs_of_nonneg hq1] at hd1
  rw [abs_of_nonneg hq2] at hd2
  rw [abs_of_nonpos hq3] at hd3
  rw [abs_of_nonneg hq4] at hd4
  rw [abs_of_nonpos hq5] at hd5
  let u : Fin 5 → ℝ := ![1, s.q1, s.q3, s.w1, s.w2]
  let M : Fin 5 → Fin 5 → ℝ := fun i j => u i * u j
  have hq2_eq : s.q2 = 3 - s.q1 := by linarith only [hq12]
  have hq4_eq : s.q4 = s.q1 - s.q3 - 1 := by linarith only [hq134]
  have hq5_eq : s.q5 = 2 - s.q1 + s.q3 := by linarith only [hq235, hq2_eq]
  have hh1_eq : s.h1 = 12 * s.w1 ^ 2 + (3 / 2 : ℝ) * s.w1 - 9 / 4 := by
    simp only [mainPumpHead] at hh1; linarith only [hh0, hh1]
  have hq1s : s.q1 * s.q1 = s.q1 ^ 2 := by ring
  have hq2s : s.q2 * s.q2 = (3 - s.q1) ^ 2 := by rw [hq2_eq]; ring
  have hq3s : s.q3 * -s.q3 = -(s.q3 ^ 2) := by ring
  have hq4s : s.q4 * s.q4 = (s.q1 - s.q3 - 1) ^ 2 := by rw [hq4_eq]; ring
  have hq5s : s.q5 * -s.q5 = -(2 - s.q1 + s.q3) ^ 2 := by rw [hq5_eq]; ring
  refine ⟨M, ?_, ?_⟩
  · refine ⟨by simp [M, u], fun i j => by simp only [M]; ring, fun v => rank1_psd u v,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]; exact hq1
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]; linarith only [hq2, hq2_eq]
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hq3
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hq3l
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; linarith only [hq4, hq4_eq]
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; linarith only [hq5, hq5_eq]
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hw1l
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hw1u
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hw2l
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hw2u
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]
      linarith only [hd1, hd2, hd3, hq1s, hq2s, hq3s]
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]
      simp only [boosterPumpHead] at hd4
      rw [hq4_eq] at hd4
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hsq4 : s.q1 * s.q1 + s.q3 * s.q3 + 1 - 2 * (s.q1 * s.q3) - 2 * s.q1 + 2 * s.q3 =
            (s.q1 - s.q3 - 1) ^ 2 := by ring
        have hsq5 : 4 + s.q1 * s.q1 + s.q3 * s.q3 - 4 * s.q1 + 4 * s.q3 - 2 * (s.q1 * s.q3) =
            (2 - s.q1 + s.q3) ^ 2 := by ring
        have hrew : s.q1 * s.w2 - s.q3 * s.w2 - s.w2 = s.w2 * (s.q1 - s.q3 - 1) := by ring
        have hw2s : s.w2 * s.w2 = s.w2 ^ 2 := by ring
        have hq3sq : s.q3 * s.q3 = s.q3 ^ 2 := by ring
        linarith only [hd3, hd4, hd5, hq3s, hq4s, hq5s, hsq4, hsq5, hrew, hw2s, hq3sq]
      · have hw1s : s.w1 * s.w1 = s.w1 ^ 2 := by ring
        have hq2r : 9 - 6 * s.q1 + s.q1 * s.q1 = (3 - s.q1) ^ 2 := by ring
        linarith only [hh1_eq, hd2, hq2s, hh3u, hw1s, hq2r]
      · have hw1s : s.w1 * s.w1 = s.w1 ^ 2 := by ring
        linarith only [hh1_eq, hd1, hq1s, hh2l, hw1s]
      · have hw1s : s.w1 * s.w1 = s.w1 ^ 2 := by ring
        have hq2r : 9 - 6 * s.q1 + s.q1 * s.q1 = (3 - s.q1) ^ 2 := by ring
        linarith only [hh1_eq, hd2, hq2s, hh3l, hw1s, hq2r]
      · have hw1s : s.w1 * s.w1 = s.w1 ^ 2 := by ring
        have hq2r : 9 - 6 * s.q1 + s.q1 * s.q1 = (3 - s.q1) ^ 2 := by ring
        have hsq5 : 4 + s.q1 * s.q1 + s.q3 * s.q3 - 4 * s.q1 + 4 * s.q3 - 2 * (s.q1 * s.q3) =
            (2 - s.q1 + s.q3) ^ 2 := by ring
        linarith only [hh1_eq, hd2, hd5, hq2s, hq5s, hh4l, hw1s, hq2r, hsq5]
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]
      have h : 3 * s.q1 - s.q1 * s.q1 = s.q1 * s.q2 := by rw [hq2_eq]; ring
      rw [h]; exact mul_nonneg hq1 hq2
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]
      have h : -3 * s.q3 - s.q3 * s.q3 = (s.q3 + 3) * (-s.q3) := by ring
      rw [h]; exact mul_nonneg (by linarith only [hq3l]) (by linarith only [hq3])
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]
      have h : 19 / 10 * s.w1 - s.w1 * s.w1 - 3 / 5 = (s.w1 - 2 / 5) * (3 / 2 - s.w1) := by ring
      rw [h]; exact mul_nonneg (by linarith only [hw1l]) (by linarith only [hw1u])
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]
      have h : 3 / 2 * s.w2 - s.w2 * s.w2 = s.w2 * (3 / 2 - s.w2) := by ring
      rw [h]; exact mul_nonneg hw2l (by linarith only [hw2u])
  · simp only [shorHydraulicPower, hydraulic2LoopPower, M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul, hq4_eq]
    ring

theorem feasibleB_implies_shorB (s : DH4GLoopedState)
    (hf : IsFeasibleDH4GLooped s) :
    ∃ M : Fin 6 → Fin 6 → ℝ,
      IsFeasibleDH4GLoopedShor M ∧ shorDH4GCost M = dh4gLoopedCost s := by
  rcases hf with ⟨hqchp, hq2eq, hq1l, hq1u, hq2l, hq2u, hq12l, hq12u, hqwh,
    hh0, hh1, hd12, hd23, hd13, hh2u, hh3l, hwl, hwu,
    hTret, hT1l, hT1u, hT3l, hmix2, hmix3, hload⟩
  have hq1_pos : 0 ≤ s.q1 := by linarith only [hq1l]
  have hq2_pos : 0 ≤ s.q2 := by linarith only [hq2l]
  rw [abs_of_nonneg hq12l] at hd12
  rw [abs_of_nonneg hq2_pos] at hd23
  rw [abs_of_nonneg hq1_pos] at hd13
  let th1 : ℝ := (s.T1 - 30) / 10
  let th3 : ℝ := (s.T3 - 30) / 10
  have hT1_eq : s.T1 = 30 + 10 * th1 := by simp only [th1]; ring
  have hT3_eq : s.T3 = 30 + 10 * th3 := by simp only [th3]; ring
  have hth1l : (5 / 2 : ℝ) ≤ th1 := by simp only [th1]; linarith only [hT1l]
  have hth1u : th1 ≤ (9 / 2 : ℝ) := by simp only [th1]; linarith only [hT1u]
  have hth3l : (5 / 2 : ℝ) ≤ th3 := by simp only [th3]; linarith only [hT3l]
  have hload_red : (s.q1 + s.q2) * th3 = 15 / 2 := by
    rw [hTret, hT3_eq] at hload; linarith only [hload]
  have hqtot_le3 : s.q1 + s.q2 ≤ 3 := by
    have hqtot_pos : 0 < s.q1 + s.q2 := by linarith only [hq1l, hq2l]
    nlinarith only [hload_red, hth3l, hqtot_pos]
  have hqwh_eq : s.q_wh = s.q2 - s.q12 := by linarith only [hq2eq]
  have hmix_comb : (s.q1 + s.q12) * (th1 - 3 / 20) + (s.q2 - s.q12) * (17 / 10) = 15 / 2 := by
    rw [hqwh_eq, hT1_eq] at hmix2
    rw [hT1_eq, hT3_eq] at hmix3
    linarith only [hmix2, hmix3, hload_red]
  have hh1_eq : s.h1 = 10 * s.w ^ 2 + (2 / 5 : ℝ) * s.w * (s.q1 + s.q12) - (1 / 5 : ℝ) * (s.q1 + s.q12) ^ 2 := by
    simp only [dhPumpHead, hqchp] at hh1; linarith only [hh0, hh1]
  let u : Fin 6 → ℝ := ![1, s.q1, s.q2, s.q12, s.w, th1]
  let M : Fin 6 → Fin 6 → ℝ := fun i j => u i * u j
  refine ⟨M, ?_, ?_⟩
  · refine ⟨by simp [M, u], fun i j => by simp only [M]; ring, fun v => rank1_psd u v,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hq1l
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hq1u
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hq2l
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hq2u
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hq12l
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hq12u
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; linarith only [hqwh, hqwh_eq]
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hqtot_le3
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hwl
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hwu
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hth1l
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; exact hth1u
    · simp only [M, u, Matrix.cons_val]; linarith only [hd12, hd23, hd13]
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]; linarith only [hmix_comb]
    · simp only [M, u, Matrix.cons_val]
      have hsq : s.q1 * s.q1 + 2 * (s.q1 * s.q12) + s.q12 * s.q12 = (s.q1 + s.q12) ^ 2 := by ring
      have hws : s.w * s.w = s.w ^ 2 := by ring
      have hwq : s.q1 * s.w + s.q12 * s.w = s.w * (s.q1 + s.q12) := by ring
      exact ⟨by linarith only [hh1_eq, hd12, hh2u, hsq, hws, hwq],
             by linarith only [hh1_eq, hd13, hh3l, hsq, hws, hwq]⟩
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]
      have h : 51 / 10 * s.q1 - s.q1 * s.q1 - 1 / 2 = (s.q1 - 1 / 10) * (5 - s.q1) := by ring
      rw [h]; exact mul_nonneg (by linarith only [hq1l]) (by linarith only [hq1u])
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]
      have h : 51 / 10 * s.q2 - s.q2 * s.q2 - 1 / 2 = (s.q2 - 1 / 10) * (5 - s.q2) := by ring
      rw [h]; exact mul_nonneg (by linarith only [hq2l]) (by linarith only [hq2u])
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]
      have h : 3 * s.q12 - s.q12 * s.q12 = s.q12 * (3 - s.q12) := by ring
      rw [h]; exact mul_nonneg hq12l (by linarith only [hq12u])
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]
      have h : 11 / 5 * s.w - s.w * s.w - 18 / 25 = (s.w - 2 / 5) * (9 / 5 - s.w) := by ring
      rw [h]; exact mul_nonneg (by linarith only [hwl]) (by linarith only [hwu])
    · simp only [M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul]
      have h : 7 * th1 - th1 * th1 - 45 / 4 = (th1 - 5 / 2) * (9 / 2 - th1) := by ring
      rw [h]; exact mul_nonneg (by linarith only [hth1l]) (by linarith only [hth1u])
  · simp only [shorDH4GCost, dh4gLoopedCost, M, u, Matrix.cons_val_zero, Matrix.cons_val, one_mul,
      hqchp, hqwh_eq, hTret, hT1_eq]
    ring

/-! ## 1. Benchmark A: Explicit One-Sided Friction Relaxation Failure (`237/50 = 4.74 < 7.577`) -/

theorem benchmarkA_oneSidedFriction_strict_failure :
    ∃ s : Hydraulic2LoopState,
      IsFeasibleHydraulic2LoopOneSidedFriction s ∧ hydraulic2LoopPower s ≤ (237 / 50 : ℝ) := by
  refine ⟨⟨2, 1, -1 / 2, 3 / 2, -1 / 2, 0, 663 / 100, 9 / 2, 5, 15 / 2, 4 / 5, 4 / 5⟩, ?_, ?_⟩
  · unfold IsFeasibleHydraulic2LoopOneSidedFriction mainPumpHead boosterPumpHead
    refine ⟨rfl, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  · unfold hydraulic2LoopPower
    norm_num

/-! ## 2. Benchmark A: Explicit Archimedean Level-1 Shor SDP Failure (`≤ 101/20 = 5.05 < 7.577`) -/

noncomputable def shorA_mat (i j : Fin 5) : ℝ :=
  matEntry shorA_W i.val j.val / (shorA_D : ℝ)

private lemma shorA_psd (v : Fin 5 → ℝ) :
    0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, shorA_mat i j * v i * v j := by
  have hD : (0 : ℝ) < (shorA_D : ℝ) := by norm_num [shorA_D]
  have hW := choleskyNat_psd_of_checks (by decide) shorA_W shorA_R shorA_meta
    (fun i => checkRowsRange_sound shorA_S2 shorA_DEN 0 shorA_n shorA_W shorA_R shorA_rows i.val
      (Nat.zero_le _) i.isLt) v
  have hrew : (∑ i : Fin 5, ∑ j : Fin 5, shorA_mat i j * v i * v j) =
      (∑ i : Fin 5, ∑ j : Fin 5, matEntry shorA_W i.val j.val * v i * v j) / (shorA_D : ℝ) := by
    simp only [shorA_mat, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrew]
  exact div_nonneg hW (le_of_lt hD)

private lemma shorA_symm (i j : Fin 5) : shorA_mat i j = shorA_mat j i := by
  have hm := checkMatMeta_sound shorA_n shorA_W shorA_R shorA_meta
  simp only [shorA_mat, hm.2.2.2.2 i j]

theorem benchmarkA_shor_strict_failure :
    ∃ M : Fin 5 → Fin 5 → ℝ,
      IsFeasibleHydraulic2LoopShor M ∧ shorHydraulicPower M ≤ (101 / 20 : ℝ) := by
  refine ⟨shorA_mat, ?_, ?_⟩
  · refine ⟨?_, shorA_symm, shorA_psd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [shorA_mat, matEntry, getSNatR, shorA_W, shorA_D, SNat.toReal,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
  · simp only [shorHydraulicPower, shorA_mat, matEntry, getSNatR, shorA_W, shorA_D, SNat.toReal,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num

/-! ## 3. Benchmark B: Explicit Archimedean Level-1 Shor SDP Failure (`≤ 393/20 = 19.65 < 20.44`) -/

noncomputable def shorB_mat (i j : Fin 6) : ℝ :=
  matEntry shorB_W i.val j.val / (shorB_D : ℝ)

private lemma shorB_psd (v : Fin 6 → ℝ) :
    0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, shorB_mat i j * v i * v j := by
  have hD : (0 : ℝ) < (shorB_D : ℝ) := by norm_num [shorB_D]
  have hW := choleskyNat_psd_of_checks (by decide) shorB_W shorB_R shorB_meta
    (fun i => checkRowsRange_sound shorB_S2 shorB_DEN 0 shorB_n shorB_W shorB_R shorB_rows i.val
      (Nat.zero_le _) i.isLt) v
  have hrew : (∑ i : Fin 6, ∑ j : Fin 6, shorB_mat i j * v i * v j) =
      (∑ i : Fin 6, ∑ j : Fin 6, matEntry shorB_W i.val j.val * v i * v j) / (shorB_D : ℝ) := by
    simp only [shorB_mat, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrew]
  exact div_nonneg hW (le_of_lt hD)

private lemma shorB_symm (i j : Fin 6) : shorB_mat i j = shorB_mat j i := by
  have hm := checkMatMeta_sound shorB_n shorB_W shorB_R shorB_meta
  simp only [shorB_mat, hm.2.2.2.2 i j]

theorem benchmarkB_shor_strict_failure :
    ∃ M : Fin 6 → Fin 6 → ℝ,
      IsFeasibleDH4GLoopedShor M ∧ shorDH4GCost M ≤ (393 / 20 : ℝ) := by
  refine ⟨shorB_mat, ?_, ?_⟩
  · refine ⟨?_, shorB_symm, shorB_psd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [shorB_mat, matEntry, getSNatR, shorB_W, shorB_D, SNat.toReal,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
  · simp only [shorDH4GCost, shorB_mat, matEntry, getSNatR, shorB_W, shorB_D, SNat.toReal,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num

end DK11SOS

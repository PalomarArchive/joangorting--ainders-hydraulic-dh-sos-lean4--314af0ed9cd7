/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import DK11SOS.Defs
public import DK11SOS.CertB
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Benchmark B: Certified Global Optimality for the Looped 4G District Heating Network

Proves directly on the raw SI-parameterized coupled thermo-hydraulic 4th-generation district
heating equations (`c_p = 4.18 kJ/(kg·K)`, `P_load = 313.5 kW`, return `30 °C`, CHP supply
`55–75 °C`, waste-heat prosumer `48 °C`, Darcy–Weisbach hydraulic loop, bilinear thermal
mixing at Nodes 2 and 3):
1. `dh4g_looped_lower_bound`: exact rational Chordal-Sparse Level-2 Putinar SOS lower bound
   `511 / 25 ≤ dh4gLoopedCost s` (`20.44`) for EVERY physically feasible state `s`.
2. `dh4g_looped_upper_bound`: exact closed-form `Real.sqrt` feasible near-optimal witness satisfying
   every nonlinear hydraulic & bilinear thermal equality identically with
   `dh4gLoopedCost s ≤ 4089 / 200` (`20.445`).
-/

@[expose] public section

namespace DK11SOS

private lemma eval_certB_lhs (q1 q2 q12 w th1 : ℝ) :
    evalPoly5 certB_lhs_scaled q1 q2 q12 w th1 =
      (certB_L : ℝ) * (3 * (q1 + q12) * th1 + (36 / 25 : ℝ) * (q2 - q12) +
        (1 / 2 : ℝ) * (th1 - 5 / 2) ^ 2 + (5 / 2 : ℝ) * w ^ 2 - (511 / 25 : ℝ)) := by
  simp only [certB_lhs_scaled, evalPoly5_scaleNat, certB_lhs_base, evalPoly5, evalMono5,
    SNat.toReal, certB_L]
  ring

private lemma eval_certB_h0 (q1 q2 q12 w th1 : ℝ) :
    evalPoly5 certB_h0 q1 q2 q12 w th1 =
      2 * (2 * q12 ^ 2 + (1 / 2 : ℝ) * q2 ^ 2 - q1 ^ 2) := by
  simp only [certB_h0, evalPoly5, evalMono5, SNat.toReal]; ring

private lemma eval_certB_h1 (q1 q2 q12 w th1 : ℝ) :
    evalPoly5 certB_h1 q1 q2 q12 w th1 =
      20 * ((q1 + q12) * (th1 - 3 / 20) + (q2 - q12) * (17 / 10) - 15 / 2) := by
  simp only [certB_h1, evalPoly5, evalMono5, SNat.toReal]; ring

theorem dh4g_looped_lower_bound (s : DH4GLoopedState)
    (hf : IsFeasibleDH4GLooped s) :
    (511 / 25 : ℝ) ≤ dh4gLoopedCost s := by
  rcases hf with ⟨hqchp, hq2eq, hq1l, hq1u, hq2l, hq2u, hq12l, hq12u, hqwh,
    hh0, hh1, hd12, hd23, hd13, hh2u, hh3l, hwl, hwu,
    hTret, hT1l, hT1u, hT3l, hmix2, hmix3, hload⟩
  have hq1_pos : 0 ≤ s.q1 := by linarith
  have hq2_pos : 0 ≤ s.q2 := by linarith
  rw [abs_of_nonneg hq12l] at hd12
  rw [abs_of_nonneg hq2_pos] at hd23
  rw [abs_of_nonneg hq1_pos] at hd13
  let th1 : ℝ := (s.T1 - 30) / 10
  let th3 : ℝ := (s.T3 - 30) / 10
  have hT1_eq : s.T1 = 30 + 10 * th1 := by simp only [th1]; ring
  have hT3_eq : s.T3 = 30 + 10 * th3 := by simp only [th3]; ring
  have hth1l : (5 / 2 : ℝ) ≤ th1 := by simp only [th1]; linarith
  have hth1u : th1 ≤ (9 / 2 : ℝ) := by simp only [th1]; linarith
  have hth3l : (5 / 2 : ℝ) ≤ th3 := by simp only [th3]; linarith
  -- Exact algebraic elimination of T2_out and T3 (zero approximation!)
  have hload_red : (s.q1 + s.q2) * th3 = 15 / 2 := by
    rw [hTret, hT3_eq] at hload
    linarith
  have hqtot_le3 : s.q1 + s.q2 ≤ 3 := by
    have hqtot_pos : 0 < s.q1 + s.q2 := by linarith
    nlinarith
  have hmix_comb : (s.q1 + s.q2) * th3 =
      (s.q1 + s.q12) * (th1 - 3 / 20) + (s.q2 - s.q12) * (17 / 10) := by
    have hqwh_eq : s.q_wh = s.q2 - s.q12 := by linarith
    rw [hqwh_eq, hT1_eq] at hmix2
    rw [hT1_eq, hT3_eq] at hmix3
    linarith
  have hh1_eq : s.h1 = dhPumpHead (s.q1 + s.q12) s.w := by rw [← hqchp]; linarith
  have hh2_eq : s.h2 = dhPumpHead (s.q1 + s.q12) s.w - 2 * s.q12 ^ 2 := by
    have : s.q12 * s.q12 = s.q12 ^ 2 := by ring
    linarith only [hh1_eq, hd12, this]
  have hh3_eq : s.h3 = dhPumpHead (s.q1 + s.q12) s.w - s.q1 ^ 2 := by
    have : s.q1 * s.q1 = s.q1 ^ 2 := by ring
    linarith only [hh1_eq, hd13, this]
  -- Equality polynomials vanish identically
  have hh0_zero : evalPoly5 certB_h0 s.q1 s.q2 s.q12 s.w th1 = 0 := by
    rw [eval_certB_h0]
    have hq2s : s.q2 * s.q2 = s.q2 ^ 2 := by ring
    linarith only [hh2_eq, hh3_eq, hd23, hq2s]
  have hh1_zero : evalPoly5 certB_h1 s.q1 s.q2 s.q12 s.w th1 = 0 := by
    rw [eval_certB_h1]; linarith
  -- All 19 inequality polynomials are nonnegative on feasible s
  have hg0 : 0 ≤ evalPoly5 certB_g0 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g0 s.q1 s.q2 s.q12 s.w th1 = 10 * (s.q1 - 1 / 10) := by
      simp only [certB_g0, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hq1l]
  have hg1 : 0 ≤ evalPoly5 certB_g1 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g1 s.q1 s.q2 s.q12 s.w th1 = 5 - s.q1 := by
      simp only [certB_g1, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hq1u]
  have hg2 : 0 ≤ evalPoly5 certB_g2 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g2 s.q1 s.q2 s.q12 s.w th1 = 10 * (s.q2 - 1 / 10) := by
      simp only [certB_g2, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hq2l]
  have hg3 : 0 ≤ evalPoly5 certB_g3 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g3 s.q1 s.q2 s.q12 s.w th1 = 5 - s.q2 := by
      simp only [certB_g3, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hq2u]
  have hg4 : 0 ≤ evalPoly5 certB_g4 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g4 s.q1 s.q2 s.q12 s.w th1 = s.q12 := by
      simp only [certB_g4, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; exact hq12l
  have hg5 : 0 ≤ evalPoly5 certB_g5 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g5 s.q1 s.q2 s.q12 s.w th1 = 3 - s.q12 := by
      simp only [certB_g5, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hq12u]
  have hg6 : 0 ≤ evalPoly5 certB_g6 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g6 s.q1 s.q2 s.q12 s.w th1 = s.q2 - s.q12 := by
      simp only [certB_g6, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hq2eq, hqwh]
  have hg7 : 0 ≤ evalPoly5 certB_g7 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g7 s.q1 s.q2 s.q12 s.w th1 = 3 - (s.q1 + s.q2) := by
      simp only [certB_g7, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hqtot_le3]
  have hg8 : 0 ≤ evalPoly5 certB_g8 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g8 s.q1 s.q2 s.q12 s.w th1 = 5 * (s.w - 2 / 5) := by
      simp only [certB_g8, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hwl]
  have hg9 : 0 ≤ evalPoly5 certB_g9 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g9 s.q1 s.q2 s.q12 s.w th1 = 5 * (9 / 5 - s.w) := by
      simp only [certB_g9, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hwu]
  have hg10 : 0 ≤ evalPoly5 certB_g10 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g10 s.q1 s.q2 s.q12 s.w th1 = 2 * (th1 - 5 / 2) := by
      simp only [certB_g10, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hth1l]
  have hg11 : 0 ≤ evalPoly5 certB_g11 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g11 s.q1 s.q2 s.q12 s.w th1 = 2 * (9 / 2 - th1) := by
      simp only [certB_g11, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hth1u]
  have hg12 : 0 ≤ evalPoly5 certB_g12 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g12 s.q1 s.q2 s.q12 s.w th1 = 5 * (21 / 5 - (dhPumpHead (s.q1 + s.q12) s.w - 2 * s.q12 ^ 2)) := by
      simp only [certB_g12, dhPumpHead, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hh2_eq, hh2u]
  have hg13 : 0 ≤ evalPoly5 certB_g13 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g13 s.q1 s.q2 s.q12 s.w th1 = 5 * ((dhPumpHead (s.q1 + s.q12) s.w - s.q1 ^ 2) - 3) := by
      simp only [certB_g13, dhPumpHead, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; linarith only [hh3_eq, hh3l]
  have hg14 : 0 ≤ evalPoly5 certB_g14 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g14 s.q1 s.q2 s.q12 s.w th1 = 10 * ((s.q1 - 1 / 10) * (5 - s.q1)) := by
      simp only [certB_g14, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; exact mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hq1l]) (by linarith only [hq1u]))
  have hg15 : 0 ≤ evalPoly5 certB_g15 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g15 s.q1 s.q2 s.q12 s.w th1 = 10 * ((s.q2 - 1 / 10) * (5 - s.q2)) := by
      simp only [certB_g15, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; exact mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hq2l]) (by linarith only [hq2u]))
  have hg16 : 0 ≤ evalPoly5 certB_g16 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g16 s.q1 s.q2 s.q12 s.w th1 = s.q12 * (3 - s.q12) := by
      simp only [certB_g16, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; exact mul_nonneg hq12l (by linarith only [hq12u])
  have hg17 : 0 ≤ evalPoly5 certB_g17 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g17 s.q1 s.q2 s.q12 s.w th1 = 25 * ((s.w - 2 / 5) * (9 / 5 - s.w)) := by
      simp only [certB_g17, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; exact mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hwl]) (by linarith only [hwu]))
  have hg18 : 0 ≤ evalPoly5 certB_g18 s.q1 s.q2 s.q12 s.w th1 := by
    have h : evalPoly5 certB_g18 s.q1 s.q2 s.q12 s.w th1 = 4 * ((th1 - 5 / 2) * (9 / 2 - th1)) := by
      simp only [certB_g18, evalPoly5, evalMono5, SNat.toReal]; ring
    rw [h]; exact mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hth1l]) (by linarith only [hth1u]))
  -- Both chordal clique Gram matrices (15×15 hydraulic & 15×15 thermal) are PSD via CholeskyNat
  have hQ0 : 0 ≤ evalPoly5 certB_Q0_term s.q1 s.q2 s.q12 s.w th1 := by
    simp only [certB_Q0_term, evalPoly5_scaleNat]
    exact mul_nonneg (Nat.cast_nonneg _)
      (evalPoly5_gramToPoly_nonneg (by decide) certB_Q0_W certB_Q0_R certB_Q0_basis rfl
        certB_Q0_meta certB_Q0_rows s.q1 s.q2 s.q12 s.w th1)
  have hQ1 : 0 ≤ evalPoly5 certB_Q1_term s.q1 s.q2 s.q12 s.w th1 := by
    simp only [certB_Q1_term, evalPoly5_scaleNat]
    exact mul_nonneg (Nat.cast_nonneg _)
      (evalPoly5_gramToPoly_nonneg (by decide) certB_Q1_W certB_Q1_R certB_Q1_basis rfl
        certB_Q1_meta certB_Q1_rows s.q1 s.q2 s.q12 s.w th1)
  -- Putinar polynomial identity certified by kernel rfl
  have hid := evalPoly5_eq_of_polyEq5 certB_poly_eq s.q1 s.q2 s.q12 s.w th1
  rw [eval_certB_lhs] at hid
  have hrhs_nonneg : 0 ≤ evalPoly5 certB_rhs_scaled s.q1 s.q2 s.q12 s.w th1 := by
    simp only [certB_rhs_scaled, certB_rhs_list, evalPoly5_polySum5, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    have hSg0 : 0 ≤ evalPoly5 certB_Sg0_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg0_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg0
    have hSg1 : 0 ≤ evalPoly5 certB_Sg1_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg1_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg1
    have hSg2 : 0 ≤ evalPoly5 certB_Sg2_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg2_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg2
    have hSg3 : 0 ≤ evalPoly5 certB_Sg3_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg3_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg3
    have hSg4 : 0 ≤ evalPoly5 certB_Sg4_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg4_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg4
    have hSg5 : 0 ≤ evalPoly5 certB_Sg5_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg5_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg5
    have hSg6 : 0 ≤ evalPoly5 certB_Sg6_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg6_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg6
    have hSg7 : 0 ≤ evalPoly5 certB_Sg7_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg7_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg7
    have hSg8 : 0 ≤ evalPoly5 certB_Sg8_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg8_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg8
    have hSg9 : 0 ≤ evalPoly5 certB_Sg9_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg9_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg9
    have hSg10 : 0 ≤ evalPoly5 certB_Sg10_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg10_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg10
    have hSg11 : 0 ≤ evalPoly5 certB_Sg11_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg11_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg11
    have hSg12 : 0 ≤ evalPoly5 certB_Sg12_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg12_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg12
    have hSg13 : 0 ≤ evalPoly5 certB_Sg13_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg13_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg13
    have hSg14 : 0 ≤ evalPoly5 certB_Sg14_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg14_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg14
    have hSg15 : 0 ≤ evalPoly5 certB_Sg15_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg15_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg15
    have hSg16 : 0 ≤ evalPoly5 certB_Sg16_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg16_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg16
    have hSg17 : 0 ≤ evalPoly5 certB_Sg17_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg17_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg17
    have hSg18 : 0 ≤ evalPoly5 certB_Sg18_term s.q1 s.q2 s.q12 s.w th1 := by
      rw [certB_Sg18_term, evalPoly5_mul]; exact mul_nonneg (evalPoly5_sosScaled5_nonneg _ _ _ _ _ _) hg18
    have hLh0 : evalPoly5 certB_Lh0_term s.q1 s.q2 s.q12 s.w th1 = 0 := by
      simp only [certB_Lh0_term, evalPoly5_scaleNat, evalPoly5_mul, hh0_zero, mul_zero]
    have hLh1 : evalPoly5 certB_Lh1_term s.q1 s.q2 s.q12 s.w th1 = 0 := by
      simp only [certB_Lh1_term, evalPoly5_scaleNat, evalPoly5_mul, hh1_zero, mul_zero]
    linarith only [hQ0, hQ1, hSg0, hSg1, hSg2, hSg3, hSg4, hSg5, hSg6, hSg7, hSg8,
      hSg9, hSg10, hSg11, hSg12, hSg13, hSg14, hSg15, hSg16, hSg17, hSg18, hLh0, hLh1]
  have hL_pos : (0 : ℝ) < (certB_L : ℝ) := by norm_num [certB_L]
  have hprod : 0 ≤ (certB_L : ℝ) * (3 * (s.q1 + s.q12) * th1 + (36 / 25 : ℝ) * (s.q2 - s.q12) +
      (1 / 2 : ℝ) * (th1 - 5 / 2) ^ 2 + (5 / 2 : ℝ) * s.w ^ 2 - (511 / 25 : ℝ)) := by
    linarith only [hid, hrhs_nonneg]
  have hdiff : 0 ≤ 3 * (s.q1 + s.q12) * th1 + (36 / 25 : ℝ) * (s.q2 - s.q12) +
      (1 / 2 : ℝ) * (th1 - 5 / 2) ^ 2 + (5 / 2 : ℝ) * s.w ^ 2 - (511 / 25 : ℝ) :=
    nonneg_of_mul_nonneg_right hprod hL_pos
  have hcost_eq : dh4gLoopedCost s =
      3 * (s.q1 + s.q12) * th1 + (36 / 25 : ℝ) * (s.q2 - s.q12) +
        (1 / 2 : ℝ) * (th1 - 5 / 2) ^ 2 + (5 / 2 : ℝ) * s.w ^ 2 := by
    simp only [dh4gLoopedCost, hqchp, hTret, hT1_eq]
    have hqwh_eq : s.q_wh = s.q2 - s.q12 := by linarith
    rw [hqwh_eq]; ring
  linarith

/-! ## Step 2: Exact Closed-Form `Real.sqrt` Feasible Near-Optimal Witness Witness (`≤ 4089 / 200`) -/

private lemma sqrt_ge_of_sq_le_B {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ x) : a ≤ Real.sqrt x := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt h

private lemma sqrt_le_of_le_sq_B {b x : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) : Real.sqrt x ≤ b := by
  rw [← Real.sqrt_sq hb]
  exact Real.sqrt_le_sqrt h

theorem dh4g_looped_upper_bound :
    ∃ s : DH4GLoopedState,
      IsFeasibleDH4GLooped s ∧ dh4gLoopedCost s ≤ (4089 / 200 : ℝ) := by
  let q1 : ℝ := 11203 / 10000
  let q12 : ℝ := 166 / 1000
  let rad_q2 : ℝ := 2 * q1 ^ 2 - 4 * q12 ^ 2
  let q2 : ℝ := Real.sqrt rad_q2
  let q_chp : ℝ := q1 + q12
  let q_wh : ℝ := q2 - q12
  let h3 : ℝ := 3
  let h1 : ℝ := h3 + q1 ^ 2
  let h2 : ℝ := h1 - 2 * q12 ^ 2
  let rad_w : ℝ := ((2 / 5 : ℝ) * q_chp) ^ 2 + 40 * ((1 / 5 : ℝ) * q_chp ^ 2 + h1)
  let sw : ℝ := Real.sqrt rad_w
  let w : ℝ := (-(2 / 5 : ℝ) * q_chp + sw) / 20
  let th1 : ℝ := (3 / 20 : ℝ) + ((15 / 2 : ℝ) - (17 / 10 : ℝ) * q_wh) / q_chp
  let T1 : ℝ := 30 + 10 * th1
  let T2_out : ℝ := (q12 * (T1 - 1 / 2) + q_wh * 48) / q2
  let th3 : ℝ := (15 / 2 : ℝ) / (q1 + q2)
  let T3 : ℝ := 30 + 10 * th3
  -- Exact rational brackets on q2 and sw
  have hrad_q2_pos : 0 ≤ rad_q2 := by simp only [rad_q2, q1, q12]; norm_num
  have hq2_sq : q2 ^ 2 = rad_q2 := Real.sq_sqrt hrad_q2_pos
  have hq2_lo : (38729 / 25000 : ℝ) ≤ q2 :=
    sqrt_ge_of_sq_le_B (by norm_num) (by simp only [rad_q2, q1, q12]; norm_num)
  have hq2_hi : q2 ≤ (154917 / 100000 : ℝ) :=
    sqrt_le_of_le_sq_B (by norm_num) (by simp only [rad_q2, q1, q12]; norm_num)
  have hrad_w_pos : 0 ≤ rad_w := by simp only [rad_w, h1, h3, q_chp, q1, q12]; norm_num
  have hsw_sq : sw ^ 2 = rad_w := Real.sq_sqrt hrad_w_pos
  have hsw_lo : (10843 / 800 : ℝ) ≤ sw :=
    sqrt_ge_of_sq_le_B (by norm_num) (by simp only [rad_w, h1, h3, q_chp, q1, q12]; norm_num)
  have hsw_hi : sw ≤ (84711 / 6250 : ℝ) :=
    sqrt_le_of_le_sq_B (by norm_num) (by simp only [rad_w, h1, h3, q_chp, q1, q12]; norm_num)
  have hqchp_val : q_chp = 12863 / 10000 := by simp only [q_chp, q1, q12]; norm_num
  have hqchp_ne : q_chp ≠ 0 := by rw [hqchp_val]; norm_num
  have hq2_ne : q2 ≠ 0 := by linarith
  have hqtot_pos : 0 < q1 + q2 := by simp only [q1]; linarith
  have hqtot_ne : q1 + q2 ≠ 0 := ne_of_gt hqtot_pos
  have hth1_lo : (5 / 2 : ℝ) ≤ th1 := by
    simp only [th1, q_wh, q12, hqchp_val]; linarith
  have hth1_hi : th1 ≤ (9 / 2 : ℝ) := by
    simp only [th1, q_wh, q12, hqchp_val]; linarith
  refine ⟨⟨q1, q2, q12, q_chp, q_wh, 0, h1, h2, h3, w, T1, T2_out, T3, 30⟩, ?_, ?_⟩
  · -- Verify ALL physical constraints identically!
    have hq1_pos : 0 ≤ q1 := by norm_num [q1]
    have hq2_pos : 0 ≤ q2 := by linarith
    have hq12_pos : 0 ≤ q12 := by norm_num [q12]
    refine ⟨rfl, by simp only [q_wh]; ring, by norm_num [q1], by norm_num [q1],
      by linarith, by linarith, by norm_num [q12], by norm_num [q12], by simp only [q_wh, q12]; linarith,
      rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Circulation pump curve
      simp only [dhPumpHead, w, sub_zero]
      have hquad : 10 * ((-(2 / 5) * q_chp + sw) / 20) ^ 2 +
          2 / 5 * ((-(2 / 5) * q_chp + sw) / 20) * q_chp - 1 / 5 * q_chp ^ 2 =
          (sw ^ 2 - ((2 / 5) * q_chp) ^ 2) / 40 - 1 / 5 * q_chp ^ 2 := by ring
      rw [hquad, hsw_sq]
      simp only [rad_w]; ring
    · -- Pipe 12 Darcy–Weisbach
      rw [abs_of_nonneg hq12_pos]; simp only [h2]; ring
    · -- Pipe 23 Darcy–Weisbach (Loop eq!)
      rw [abs_of_nonneg hq2_pos]
      have hsq : q2 * q2 = q2 ^ 2 := by ring
      rw [hsq, hq2_sq]
      simp only [rad_q2, h2, h1, h3]; ring
    · -- Pipe 13 Darcy–Weisbach
      rw [abs_of_nonneg hq1_pos]; simp only [h1, h3]; ring
    · -- h2 ≤ 21/5
      simp only [h2, h1, h3, q1, q12]; norm_num
    · -- 3 ≤ h3
      simp only [h3]; norm_num
    · -- 2/5 ≤ w
      simp only [w, hqchp_val]; linarith
    · -- w ≤ 9/5
      simp only [w, hqchp_val]; linarith
    · -- 55 ≤ T1
      simp only [T1]; linarith
    · -- T1 ≤ 75
      simp only [T1]; linarith
    · -- 55 ≤ T3 (since q1 + q2 ≤ 3 ⇒ th3 ≥ 5/2 ⇒ T3 ≥ 55)
      have hth3_ge : (5 / 2 : ℝ) ≤ th3 := by
        simp only [th3]
        rw [le_div_iff₀ hqtot_pos]
        simp only [q1]; linarith
      simp only [T3]; linarith
    · -- Node 2 bilinear mixing
      simp only [T2_out]
      field_simp [hq2_ne]
    · -- Node 3 bilinear mixing (exact energy conservation!)
      have hmix2_eq : q2 * T2_out = q12 * (T1 - 1 / 2) + q_wh * 48 := by
        simp only [T2_out]; field_simp [hq2_ne]
      have hth1_eq : q_chp * (th1 - 3 / 20) + q_wh * (17 / 10) = 15 / 2 := by
        simp only [th1]; field_simp [hqchp_ne]; ring
      have hth3_eq : (q1 + q2) * th3 = 15 / 2 := by
        simp only [th3]; field_simp [hqtot_ne]
      simp only [T3]
      have h1_rhs : q1 * (T1 - 3 / 2) + q2 * (T2_out - 1) =
          q1 * (T1 - 3 / 2) + q2 * T2_out - q2 := by ring
      rw [h1_rhs, hmix2_eq]
      simp only [T1, q_chp, q_wh] at hth1_eq ⊢
      linarith
    · -- Bilinear consumer thermal load (418/100) * (q1 + q2) * (T3 - 30) = 3135/10
      have hth3_eq : (q1 + q2) * th3 = 15 / 2 := by
        simp only [th3]; field_simp [hqtot_ne]
      simp only [T3]
      linarith
  · -- Prove objective ≤ 4089 / 200
    have hcost_eq : dh4gLoopedCost ⟨q1, q2, q12, q_chp, q_wh, 0, h1, h2, h3, w, T1, T2_out, T3, 30⟩ =
        3 * q_chp * th1 + (36 / 25 : ℝ) * q_wh + (1 / 2 : ℝ) * (th1 - 5 / 2) ^ 2 + (5 / 2 : ℝ) * w ^ 2 := by
      simp only [dh4gLoopedCost, T1]; ring
    rw [hcost_eq]
    have hth1_ub : th1 ≤ (3 / 20 : ℝ) + ((15 / 2 : ℝ) - (17 / 10 : ℝ) * (38729 / 25000 - 166 / 1000)) / (12863 / 10000) := by
      simp only [th1, q_wh, q12, hqchp_val]; linarith
    have hw_ub : w ≤ (-(2 / 5 : ℝ) * (12863 / 10000) + 84711 / 6250) / 20 := by
      simp only [w, hqchp_val]; linarith
    have hw_pos : 0 ≤ w := by simp only [w, hqchp_val]; linarith
    have hqwh_ub : q_wh ≤ 154917 / 100000 - 166 / 1000 := by simp only [q_wh, q12]; linarith
    rw [hqchp_val]
    nlinarith

end DK11SOS

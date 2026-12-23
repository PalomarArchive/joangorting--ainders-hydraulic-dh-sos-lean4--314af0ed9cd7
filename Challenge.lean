/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Physical Network Definitions for DK11: Looped Hydraulic Pump & 4G District Heating Networks

Defines the exact raw physical state spaces, governing equations, objectives, and Level-1
one-sided friction and box-strengthened Level-1 Shor-SDP relaxations for:
- **Benchmark A:** 2-loop meshed hydraulic pump network (synthetic canonically parameterized benchmark inspired by published AAU/Grundfos pressure-management equations; implies no corporate endorsement) with nonsmooth Darcy–Weisbach friction `h_i - h_j = r_e q_e |q_e|` across all
  flow directions and two variable-speed centrifugal pumps (`a₀ ω² + a₁ ω q - a₂ q²`).
- **Benchmark B:** Looped coupled thermo-hydraulic 4th-generation district heating (4GDH)
  network (synthetic canonically parameterized benchmark inspired by published DTU/Danfoss 4GDH equations; heads in 10 m ≈ 1 bar units; fixed per-pipe temperature drops; return-pipe hydraulics omitted; implies no corporate endorsement) with Darcy–Weisbach loop hydraulics, variable-speed
  circulation pump, bilinear thermal junction mixing at two substations/confluences, and
  bilinear consumer heat delivery `c_p (q₁ + q₂)(T₃ - T_ret) = P_load` (`c_p = 4.18 kJ/(kg·K)`).
-/

@[expose] public section

namespace DK11SOS

noncomputable section

open scoped BigOperators

/-! ## Benchmark A: 2-Loop Meshed Hydraulic Network with Variable-Speed Centrifugal Pumps -/

/-- Raw physical operating state of the 5-node, 5-pipe, 2-loop meshed hydraulic network
    with main variable-speed pump `(0 → 1)` and booster pump on pipe `e₄ = (2 → 4)`. -/
structure Hydraulic2LoopState where
  q1 : ℝ
  q2 : ℝ
  q3 : ℝ
  q4 : ℝ
  q5 : ℝ
  h0 : ℝ
  h1 : ℝ
  h2 : ℝ
  h3 : ℝ
  h4 : ℝ
  w1 : ℝ
  w2 : ℝ

/-- Variable-speed booster pump affinity head curve `Δh₂(q₄, ω₂) = 10 ω₂² + (1/2) ω₂ q₄ - (1/2) q₄²`. -/
def boosterPumpHead (q4 w2 : ℝ) : ℝ :=
  10 * w2 ^ 2 + (1 / 2) * w2 * q4 - (1 / 2) * q4 ^ 2

/-- Main variable-speed pump affinity head curve `Δh₁(D, ω₁) = 12 ω₁² + (1/2) ω₁ D - (1/4) D²` at `D = 3`. -/
def mainPumpHead (w1 : ℝ) : ℝ :=
  12 * w1 ^ 2 + (1 / 2) * w1 * 3 - (1 / 4) * 3 ^ 2

/-- Dimensionless quadratic pumping-power surrogate `P₁(D, ω₁) + P₂(q₄, ω₂)`. -/
def hydraulic2LoopPower (s : Hydraulic2LoopState) : ℝ :=
  2 * s.w1 ^ 2 + (1 / 4) * s.w1 * 3 + 4 * s.w2 ^ 2 + (1 / 4) * s.w2 * s.q4

/-- Exact physical feasibility for the 2-loop hydraulic pump network over ALL flow directions
    `q₁, …, q₅ ∈ ℝ` (nonsmooth Darcy–Weisbach law `h_i - h_j = r_e q_e |q_e|`). -/
def IsFeasibleHydraulic2Loop (s : Hydraulic2LoopState) : Prop :=
  -- Reference reservoir datum
  s.h0 = 0 ∧
  -- Nodal mass conservation (demands d₂ = d₃ = d₄ = 1, total D = 3)
  s.q1 + s.q2 = 3 ∧
  s.q1 - s.q3 - s.q4 = 1 ∧
  s.q2 + s.q3 - s.q5 = 1 ∧
  s.q4 + s.q5 = 1 ∧
  -- Main variable-speed centrifugal pump curve (0 → 1)
  s.h1 - s.h0 = mainPumpHead s.w1 ∧
  -- Nonsmooth Darcy–Weisbach head-loss laws on all 5 meshed pipes (no assumed flow signs!)
  s.h1 - s.h2 = (1 / 2) * (s.q1 * |s.q1|) ∧
  s.h1 - s.h3 = (1 / 2) * (s.q2 * |s.q2|) ∧
  s.h2 - s.h3 = s.q3 * |s.q3| ∧
  s.h2 + boosterPumpHead s.q4 s.w2 - s.h4 = s.q4 * |s.q4| ∧
  s.h3 - s.h4 = s.q5 * |s.q5| ∧
  -- Variable-speed drive operating envelopes
  (2 / 5 : ℝ) ≤ s.w1 ∧ s.w1 ≤ (3 / 2 : ℝ) ∧
  (0 : ℝ) ≤ s.w2 ∧ s.w2 ≤ (3 / 2 : ℝ) ∧
  -- Nodal service-pressure bounds (low-elevation burst ceiling h₃ ≤ 5, critical zone h₄ ≥ 7.5)
  (2 : ℝ) ≤ s.h2 ∧ (2 : ℝ) ≤ s.h3 ∧ s.h3 ≤ (5 : ℝ) ∧ (15 / 2 : ℝ) ≤ s.h4

/-! ## Benchmark B: Looped Coupled Thermo-Hydraulic 4G District Heating Network -/

/-- Raw SI-parameterized operating state of the 4th-generation district heating (4GDH)
    looped thermo-hydraulic network: flows in `kg/s`, heads in `10 m` (`1 bar`), pump speed
    `w` in `p.u.`, temperatures `T₁, T₂_out, T₃, T_ret` in `°C`. -/
structure DH4GLoopedState where
  q1 : ℝ
  q2 : ℝ
  q12 : ℝ
  q_chp : ℝ
  q_wh : ℝ
  h0 : ℝ
  h1 : ℝ
  h2 : ℝ
  h3 : ℝ
  w : ℝ
  T1 : ℝ
  T2_out : ℝ
  T3 : ℝ
  T_ret : ℝ

/-- Variable-speed circulation pump affinity head curve at the main CHP plant. -/
def dhPumpHead (q_chp w : ℝ) : ℝ :=
  10 * w ^ 2 + (2 / 5) * w * q_chp - (1 / 5) * q_chp ^ 2

/-- Combined thermal generation, waste-heat, high-temperature COP penalty, and pumping cost. -/
def dh4gLoopedCost (s : DH4GLoopedState) : ℝ :=
  (3 / 10) * s.q_chp * (s.T1 - s.T_ret) +
  (36 / 25) * s.q_wh +
  (1 / 200) * (s.T1 - 55) ^ 2 +
  (5 / 2) * s.w ^ 2

/-- Exact physical feasibility for the looped coupled thermo-hydraulic 4G district heating
    network (`c_p = 4.18 kJ/(kg·K)`, consumer load `P_load = 313.5 kW`, return `30 °C`,
    CHP supply `55–75 °C`, waste-heat prosumer `48 °C`, minimum delivery `55 °C`). -/
def IsFeasibleDH4GLooped (s : DH4GLoopedState) : Prop :=
  -- Mass conservation & forward-supply check-valve bounds
  s.q_chp = s.q1 + s.q12 ∧
  s.q2 = s.q12 + s.q_wh ∧
  (1 / 10 : ℝ) ≤ s.q1 ∧ s.q1 ≤ (5 : ℝ) ∧
  (1 / 10 : ℝ) ≤ s.q2 ∧ s.q2 ≤ (5 : ℝ) ∧
  (0 : ℝ) ≤ s.q12 ∧ s.q12 ≤ (3 : ℝ) ∧
  (0 : ℝ) ≤ s.q_wh ∧
  -- Hydraulic Darcy–Weisbach loop & variable-speed circulation pump
  s.h0 = 0 ∧
  s.h1 - s.h0 = dhPumpHead s.q_chp s.w ∧
  s.h1 - s.h2 = 2 * (s.q12 * |s.q12|) ∧
  s.h2 - s.h3 = (1 / 2) * (s.q2 * |s.q2|) ∧
  s.h1 - s.h3 = s.q1 * |s.q1| ∧
  s.h2 ≤ (21 / 5 : ℝ) ∧
  (3 : ℝ) ≤ s.h3 ∧
  (2 / 5 : ℝ) ≤ s.w ∧ s.w ≤ (9 / 5 : ℝ) ∧
  -- Bilinear 4GDH thermal transport, node mixing, and consumer heat delivery
  s.T_ret = 30 ∧
  (55 : ℝ) ≤ s.T1 ∧ s.T1 ≤ (75 : ℝ) ∧
  (55 : ℝ) ≤ s.T3 ∧
  s.q2 * s.T2_out = s.q12 * (s.T1 - 1 / 2) + s.q_wh * 48 ∧
  (s.q1 + s.q2) * s.T3 = s.q1 * (s.T1 - 3 / 2) + s.q2 * (s.T2_out - 1) ∧
  (418 / 100 : ℝ) * (s.q1 + s.q2) * (s.T3 - s.T_ret) = (3135 / 10 : ℝ)

/-! ## Relaxations (One-Sided Darcy–Weisbach Friction Relaxation & Archimedean Level-1 Shor SDP) -/

/-- One-sided Darcy–Weisbach friction-cone relaxation of Benchmark A in the unique feasible
    flow-direction orthant `(+, +, -, +, -)` (relaxing Darcy–Weisbach head-loss equalities to
    one-sided inequalities `s_e (h_i - h_j) ≥ r_e q_e²`, permitting phantom head dissipation;
    pump curves and objective remain exact, so any further convex SOCP/SDP relaxation that
    contains this set achieves an equal or lower relaxed objective). -/
def IsFeasibleHydraulic2LoopOneSidedFriction (s : Hydraulic2LoopState) : Prop :=
  s.h0 = 0 ∧
  s.q1 + s.q2 = 3 ∧
  s.q1 - s.q3 - s.q4 = 1 ∧
  s.q2 + s.q3 - s.q5 = 1 ∧
  s.q4 + s.q5 = 1 ∧
  0 ≤ s.q1 ∧ 0 ≤ s.q2 ∧ s.q3 ≤ 0 ∧ 0 ≤ s.q4 ∧ s.q5 ≤ 0 ∧
  s.h1 - s.h0 = mainPumpHead s.w1 ∧
  (1 / 2) * s.q1 ^ 2 ≤ s.h1 - s.h2 ∧
  (1 / 2) * s.q2 ^ 2 ≤ s.h1 - s.h3 ∧
  s.q3 ^ 2 ≤ s.h3 - s.h2 ∧
  s.q4 ^ 2 ≤ s.h2 + boosterPumpHead s.q4 s.w2 - s.h4 ∧
  s.q5 ^ 2 ≤ s.h4 - s.h3 ∧
  (2 / 5 : ℝ) ≤ s.w1 ∧ s.w1 ≤ (3 / 2 : ℝ) ∧
  (0 : ℝ) ≤ s.w2 ∧ s.w2 ≤ (3 / 2 : ℝ) ∧
  (2 : ℝ) ≤ s.h2 ∧ (2 : ℝ) ≤ s.h3 ∧ s.h3 ≤ (5 : ℝ) ∧ (15 / 2 : ℝ) ≤ s.h4

/-- Level-1 Shor SDP lifted objective for Benchmark A on `5 × 5` moment matrix `M`
    indexed by `[1, q₁, q₃, ω₁, ω₂]`. -/
def shorHydraulicPower (M : Fin 5 → Fin 5 → ℝ) : ℝ :=
  2 * M 3 3 + (3 / 4) * M 0 3 + 4 * M 4 4 + (1 / 4) * (M 1 4 - M 2 4 - M 0 4)

/-- Box-strengthened Level-1 Shor SDP feasibility for Benchmark A in the optimal orthant
    (single-variable degree-2 box products, without cross-variable McCormick/RLT cuts):
    symmetric PSD `5 × 5` moment matrix `M ⪰ 0` (`M 0 0 = 1`) satisfying EVERY lifted
    Darcy–Weisbach loop & pump equality, EVERY flow/speed/pressure-zone inequality, AND
    all four degree-2 Archimedean box-product inequalities. -/
def IsFeasibleHydraulic2LoopShor (M : Fin 5 → Fin 5 → ℝ) : Prop :=
  M 0 0 = 1 ∧
  (∀ i j : Fin 5, M i j = M j i) ∧
  (∀ v : Fin 5 → ℝ, 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, M i j * v i * v j) ∧
  -- Lifted flow-sign, speed, and box bounds
  0 ≤ M 0 1 ∧ M 0 1 ≤ 3 ∧
  M 0 2 ≤ 0 ∧ -3 ≤ M 0 2 ∧
  0 ≤ M 0 1 - M 0 2 - 1 ∧
  M 0 1 - M 0 2 - 2 ≥ 0 ∧
  (2 / 5 : ℝ) ≤ M 0 3 ∧ M 0 3 ≤ (3 / 2 : ℝ) ∧
  (0 : ℝ) ≤ M 0 4 ∧ M 0 4 ≤ (3 / 2 : ℝ) ∧
  -- Lifted Loop 1 Darcy–Weisbach equality: (1/2)q₁² - q₃² - (1/2)(3 - q₁)² = 0
  3 * M 0 1 - M 2 2 - (9 / 2 : ℝ) = 0 ∧
  -- Lifted Loop 2 Darcy–Weisbach + booster pump equality:
  -- -q₃² + (10 ω₂² + (1/2)ω₂ q₄ - (1/2)q₄²) - q₄² - q₅² = 0
  (let q4_sq := M 1 1 + M 2 2 + 1 - 2 * M 1 2 - 2 * M 0 1 + 2 * M 0 2
   let q5_sq := 4 + M 1 1 + M 2 2 - 4 * M 0 1 + 4 * M 0 2 - 2 * M 1 2
   let w2q4 := M 1 4 - M 2 4 - M 0 4
   let h1 := 12 * M 3 3 + (3 / 2) * M 0 3 - (9 / 4 : ℝ)
   let q2_sq := 9 - 6 * M 0 1 + M 1 1
   let h2 := h1 - (1 / 2) * M 1 1
   let h3 := h1 - (1 / 2) * q2_sq
   let h4 := h3 + q5_sq
   (-M 2 2 + (10 * M 4 4 + (1 / 2) * w2q4 - (1 / 2) * q4_sq) - q4_sq - q5_sq = 0) ∧
   h3 ≤ 5 ∧ 2 ≤ h2 ∧ 2 ≤ h3 ∧ (15 / 2 : ℝ) ≤ h4) ∧
  -- Lifted Archimedean degree-2 box-product inequalities (u_i - x_i)(x_i - l_i) ≥ 0
  3 * M 0 1 - M 1 1 ≥ 0 ∧
  -3 * M 0 2 - M 2 2 ≥ 0 ∧
  (19 / 10 : ℝ) * M 0 3 - M 3 3 - (3 / 5 : ℝ) ≥ 0 ∧
  (3 / 2 : ℝ) * M 0 4 - M 4 4 ≥ 0

/-- Level-1 Shor SDP lifted objective for Benchmark B on `6 × 6` moment matrix `M`
    indexed by `[1, q₁, q₂, q₁₂, ω, θ₁]` where `θ₁ = (T₁ - 30) / 10`. -/
def shorDH4GCost (M : Fin 6 → Fin 6 → ℝ) : ℝ :=
  3 * (M 1 5 + M 3 5) + (36 / 25) * (M 0 2 - M 0 3) +
  (1 / 2) * (M 5 5 - 5 * M 0 5 + 25 / 4) + (5 / 2) * M 4 4

/-- Box-strengthened Level-1 Shor SDP feasibility for Benchmark B
    (single-variable degree-2 box products, without cross-variable McCormick/RLT cuts):
    symmetric PSD `6 × 6` moment matrix `M ⪰ 0` (`M 0 0 = 1`) satisfying EVERY lifted
    Darcy–Weisbach loop equality, bilinear thermal mixing/load equality, pressure-zone
    inequality, delivery temperature bound, AND all five degree-2 Archimedean box products. -/
def IsFeasibleDH4GLoopedShor (M : Fin 6 → Fin 6 → ℝ) : Prop :=
  M 0 0 = 1 ∧
  (∀ i j : Fin 6, M i j = M j i) ∧
  (∀ v : Fin 6 → ℝ, 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, M i j * v i * v j) ∧
  -- Lifted linear flow, pump-speed, temperature, and delivery-temp (q₁ + q₂ ≤ 3) bounds
  (1 / 10 : ℝ) ≤ M 0 1 ∧ M 0 1 ≤ 5 ∧
  (1 / 10 : ℝ) ≤ M 0 2 ∧ M 0 2 ≤ 5 ∧
  0 ≤ M 0 3 ∧ M 0 3 ≤ 3 ∧
  0 ≤ M 0 2 - M 0 3 ∧
  M 0 1 + M 0 2 ≤ 3 ∧
  (2 / 5 : ℝ) ≤ M 0 4 ∧ M 0 4 ≤ (9 / 5 : ℝ) ∧
  (5 / 2 : ℝ) ≤ M 0 5 ∧ M 0 5 ≤ (9 / 2 : ℝ) ∧
  -- Lifted Darcy–Weisbach hydraulic loop equality: 2 q₁₂² + (1/2) q₂² - q₁² = 0
  2 * M 3 3 + (1 / 2) * M 2 2 - M 1 1 = 0 ∧
  -- Lifted bilinear thermal mixing + consumer load equality:
  -- (q₁ + q₁₂)(θ₁ - 3/20) + (q₂ - q₁₂)(17/10) - 15/2 = 0
  (M 1 5 + M 3 5) - (3 / 20 : ℝ) * (M 0 1 + M 0 3) +
    (17 / 10 : ℝ) * (M 0 2 - M 0 3) - (15 / 2 : ℝ) = 0 ∧
  -- Lifted nodal pressure-zone bounds (h₂ ≤ 21/5, h₃ ≥ 3)
  (let qchp_sq := M 1 1 + 2 * M 1 3 + M 3 3
   let wqchp := M 1 4 + M 3 4
   let h1 := 10 * M 4 4 + (2 / 5) * wqchp - (1 / 5) * qchp_sq
   let h2 := h1 - 2 * M 3 3
   let h3 := h1 - M 1 1
   h2 ≤ (21 / 5 : ℝ) ∧ (3 : ℝ) ≤ h3) ∧
  -- Lifted Archimedean degree-2 box-product inequalities (u_i - x_i)(x_i - l_i) ≥ 0
  (51 / 10 : ℝ) * M 0 1 - M 1 1 - (1 / 2 : ℝ) ≥ 0 ∧
  (51 / 10 : ℝ) * M 0 2 - M 2 2 - (1 / 2 : ℝ) ≥ 0 ∧
  3 * M 0 3 - M 3 3 ≥ 0 ∧
  (11 / 5 : ℝ) * M 0 4 - M 4 4 - (18 / 25 : ℝ) ≥ 0 ∧
  7 * M 0 5 - M 5 5 - (45 / 4 : ℝ) ≥ 0


theorem hydraulic_2loop_certified_global_opt :
    (∀ s : Hydraulic2LoopState, IsFeasibleHydraulic2Loop s →
      (7577 / 1000 : ℝ) ≤ hydraulic2LoopPower s ∧
      0 ≤ s.q1 ∧ 0 ≤ s.q2 ∧ s.q3 < 0 ∧ 0 ≤ s.q4 ∧ s.q5 < 0) ∧
    (∃ s : Hydraulic2LoopState,
      IsFeasibleHydraulic2Loop s ∧ hydraulic2LoopPower s ≤ (7579 / 1000 : ℝ)) := by
  sorry

theorem dh4g_looped_certified_global_opt :
    (∀ s : DH4GLoopedState, IsFeasibleDH4GLooped s →
      (511 / 25 : ℝ) ≤ dh4gLoopedCost s) ∧
    (∃ s : DH4GLoopedState,
      IsFeasibleDH4GLooped s ∧ dh4gLoopedCost s ≤ (4089 / 200 : ℝ)) := by
  sorry

theorem level1_relaxation_strict_failure :
    (∀ s : Hydraulic2LoopState, IsFeasibleHydraulic2Loop s →
      IsFeasibleHydraulic2LoopOneSidedFriction s) ∧
    (∀ s : Hydraulic2LoopState, IsFeasibleHydraulic2Loop s →
      ∃ M : Fin 5 → Fin 5 → ℝ,
        IsFeasibleHydraulic2LoopShor M ∧ shorHydraulicPower M = hydraulic2LoopPower s) ∧
    (∀ s : DH4GLoopedState, IsFeasibleDH4GLooped s →
      ∃ M : Fin 6 → Fin 6 → ℝ,
        IsFeasibleDH4GLoopedShor M ∧ shorDH4GCost M = dh4gLoopedCost s) ∧
    (∃ s : Hydraulic2LoopState,
      IsFeasibleHydraulic2LoopOneSidedFriction s ∧ hydraulic2LoopPower s ≤ (237 / 50 : ℝ)) ∧
    (∃ M : Fin 5 → Fin 5 → ℝ,
      IsFeasibleHydraulic2LoopShor M ∧ shorHydraulicPower M ≤ (101 / 20 : ℝ)) ∧
    (∃ M : Fin 6 → Fin 6 → ℝ,
      IsFeasibleDH4GLoopedShor M ∧ shorDH4GCost M ≤ (393 / 20 : ℝ)) := by
  sorry

end

end DK11SOS

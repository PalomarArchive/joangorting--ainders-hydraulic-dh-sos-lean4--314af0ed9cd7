/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import DK11SOS.Defs
import DK11SOS.BenchmarkA
import DK11SOS.BenchmarkB
import DK11SOS.ShorFailure

/-!
# Main Flagship Theorems for DK11: Exact Chordal-Sparse Level-2 SOS ε-Optimality Brackets

Assembles the three flagship theorems exposed by `Solution.lean` and matched by `Challenge.lean`.
-/

@[expose] public section

namespace DK11SOS

theorem hydraulic_2loop_certified_global_opt_proof :
    (∀ s : Hydraulic2LoopState, IsFeasibleHydraulic2Loop s →
      (7577 / 1000 : ℝ) ≤ hydraulic2LoopPower s ∧
      0 ≤ s.q1 ∧ 0 ≤ s.q2 ∧ s.q3 < 0 ∧ 0 ≤ s.q4 ∧ s.q5 < 0) ∧
    (∃ s : Hydraulic2LoopState,
      IsFeasibleHydraulic2Loop s ∧ hydraulic2LoopPower s ≤ (7579 / 1000 : ℝ)) := by
  refine ⟨fun s hf => ?_, hydraulic_2loop_upper_bound⟩
  have hlb := hydraulic_2loop_lower_bound s hf
  have hsg := hydraulic_2loop_unique_sign_regime hf
  exact ⟨hlb, hsg.1, hsg.2.1, hsg.2.2.2.2.2.2.1, hsg.2.2.2.2.1, hsg.2.2.2.2.2.2.2⟩

theorem dh4g_looped_certified_global_opt_proof :
    (∀ s : DH4GLoopedState, IsFeasibleDH4GLooped s →
      (511 / 25 : ℝ) ≤ dh4gLoopedCost s) ∧
    (∃ s : DH4GLoopedState,
      IsFeasibleDH4GLooped s ∧ dh4gLoopedCost s ≤ (4089 / 200 : ℝ)) :=
  ⟨dh4g_looped_lower_bound, dh4g_looped_upper_bound⟩

theorem level1_relaxation_strict_failure_proof :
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
      IsFeasibleDH4GLoopedShor M ∧ shorDH4GCost M ≤ (393 / 20 : ℝ)) :=
  ⟨feasibleA_implies_oneSidedFriction, feasibleA_implies_shorA, feasibleB_implies_shorB,
   benchmarkA_oneSidedFriction_strict_failure, benchmarkA_shor_strict_failure,
   benchmarkB_shor_strict_failure⟩

end DK11SOS

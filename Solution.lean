/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import DK11SOS.Defs
import DK11SOS.Main

/-!
# Solution: Lean 4.36.0 Certified Chordal-Sparse Level-2 Moment-SOS ε-Optimality Certificates

Exposes the exact `Challenge.lean` physical definitions (via `DK11SOS.Defs`) and proves:
- `DK11SOS.hydraulic_2loop_certified_global_opt` (Benchmark A: synthetic 2-loop meshed
  hydraulic pump network — exact global lower bound `7577/1000` over ALL 32 flow-direction
  orthants on nonsmooth Darcy–Weisbach `q_e |q_e|`, mandatory reverse flow `q3 < 0, q5 < 0`,
  and an explicit feasible near-optimal witness `≤ 7579/1000`, `0.026%` certified bracket).
- `DK11SOS.dh4g_looped_certified_global_opt` (Benchmark B: synthetic looped coupled
  thermo-hydraulic 4G district heating network — exact global lower bound `511/25 = 20.44`
  and an explicit feasible near-optimal witness `≤ 4089/200 = 20.445`, `0.024%` certified bracket).
- `DK11SOS.level1_relaxation_strict_failure` (Machine-checked relaxation embeddings proving
  each relaxation contains the physical feasible set, plus strict failure of the one-sided
  friction relaxation `≤ 237/50 = 4.74` (`37.4%` gap) and box-strengthened Level-1 Shor SDP (single-variable degree-2 box products, without cross-variable McCormick/RLT cuts)
  `≤ 101/20 = 5.05` (`≥ 33.35%` gap) on Benchmark A and `≤ 393/20 = 19.65` (`≥ 3.86%` gap)
  on Benchmark B).

Zero `sorry`, zero `native_decide`, zero floating-point arithmetic, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`). Does not import `Challenge.lean`.
-/

@[expose] public section

namespace DK11SOS

theorem hydraulic_2loop_certified_global_opt :
    (∀ s : Hydraulic2LoopState, IsFeasibleHydraulic2Loop s →
      (7577 / 1000 : ℝ) ≤ hydraulic2LoopPower s ∧
      0 ≤ s.q1 ∧ 0 ≤ s.q2 ∧ s.q3 < 0 ∧ 0 ≤ s.q4 ∧ s.q5 < 0) ∧
    (∃ s : Hydraulic2LoopState,
      IsFeasibleHydraulic2Loop s ∧ hydraulic2LoopPower s ≤ (7579 / 1000 : ℝ)) :=
  hydraulic_2loop_certified_global_opt_proof

theorem dh4g_looped_certified_global_opt :
    (∀ s : DH4GLoopedState, IsFeasibleDH4GLooped s →
      (511 / 25 : ℝ) ≤ dh4gLoopedCost s) ∧
    (∃ s : DH4GLoopedState,
      IsFeasibleDH4GLooped s ∧ dh4gLoopedCost s ≤ (4089 / 200 : ℝ)) :=
  dh4g_looped_certified_global_opt_proof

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
      IsFeasibleDH4GLoopedShor M ∧ shorDH4GCost M ≤ (393 / 20 : ℝ)) :=
  level1_relaxation_strict_failure_proof

end DK11SOS

/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import DK11SOS.CholeskyNat

/-!
# Exact Rational Level-1 Shor SDP Counterexample PSD Certificates (`CholeskyNat`)

Kernel-verified pure-`Nat` positive-semidefiniteness (`M ⪰ 0`) for the explicit rational
Level-1 Shor SDP moment matrices `M_A` (`5 × 5`, Benchmark A) and `M_B` (`6 × 6`, Benchmark B)
that strictly violate the certified global lower bounds (`5.048 ≤ 5.05 < 7.577` on Benchmark A;
`19.648 ≤ 19.65 < 20.44` on Benchmark B).
-/

@[expose] public section

namespace DK11SOS

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def shorA_n : Nat := 5
def shorA_D : Nat := 72890000
def shorA_S2 : Nat := 1152921504606846976
def shorA_DEN : Nat := 1
def shorA_W : List (List SNat) := [
    [SNat.p 72890000, SNat.p 118358719, SNat.m 27495368, SNat.p 48275047, SNat.p 40293502],
    [SNat.p 118358719, SNat.p 292171826, SNat.m 77488459, SNat.p 89086158, SNat.p 20183331],
    [SNat.m 27495368, SNat.m 77488459, SNat.p 27071157, SNat.m 21342192, SNat.p 2055408],
    [SNat.p 48275047, SNat.p 89086158, SNat.m 21342192, SNat.p 47917886, SNat.p 25701014],
    [SNat.p 40293502, SNat.p 20183331, SNat.p 2055408, SNat.p 25701014, SNat.p 60362009]
  ]
def shorA_R : List (List SNat) := [
    [SNat.p 9102730824975, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 14990920309148, SNat.p 10533126293821, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 3482471541101, SNat.m 3525321576198, SNat.p 2340657773117, SNat.p 0, SNat.p 0],
    [SNat.p 6114356328049, SNat.p 1049025574864, SNat.p 164634185233, SNat.p 3944097976450, SNat.p 0],
    [SNat.p 5103440477913, SNat.m 5054099958300, SNat.p 993303124200, SNat.p 903970092726, SNat.p 3875961056737]
  ]
theorem shorA_meta : checkMatMeta shorA_n shorA_W shorA_R = true := by rfl
theorem shorA_rows : checkRowsRange shorA_S2 shorA_DEN 0 shorA_n shorA_W shorA_R = true := by rfl

def shorB_n : Nat := 6
def shorB_D : Nat := 350070000
def shorB_S2 : Nat := 1152921504606846976
def shorB_DEN : Nat := 1
def shorB_W : List (List SNat) := [
    [SNat.p 350070000, SNat.p 459887904, SNat.p 540567384, SNat.p 34703592, SNat.p 213437679, SNat.p 1200880128],
    [SNat.p 459887904, SNat.p 626933695, SNat.p 712567485, SNat.p 89757948, SNat.p 308796747, SNat.p 1625158668],
    [SNat.p 540567384, SNat.p 712567485, SNat.p 838771054, SNat.p 53770752, SNat.p 330746136, SNat.p 1860657057],
    [SNat.p 34703592, SNat.p 89757948, SNat.p 53770752, SNat.p 103774084, SNat.p 83001597, SNat.p 214586610],
    [SNat.p 213437679, SNat.p 308796747, SNat.p 330746136, SNat.p 83001597, SNat.p 170274048, SNat.p 793993767],
    [SNat.p 1200880128, SNat.p 1625158668, SNat.p 1860657057, SNat.p 214586610, SNat.p 793993767, SNat.p 4225940019]
  ]
def shorB_R : List (List SNat) := [
    [SNat.p 20083183326126, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 26400926866033, SNat.p 5052466816870, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 31032518679045, SNat.p 444757166611, SNat.p 1884988723812, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 1992239818468, SNat.p 10071692216108, SNat.m 2286602735937, SNat.p 2955983558012, SNat.p 0, SNat.p 0],
    [SNat.p 12252882723645, SNat.p 6438627043586, SNat.m 942766782605, SNat.p 1447924922174, SNat.p 1212140246126, SNat.p 0],
    [SNat.p 68939296203364, SNat.p 10612451584169, SNat.p 589697249278, SNat.p 1529427872968, SNat.p 593338556223, SNat.p 1902239135512]
  ]
theorem shorB_meta : checkMatMeta shorB_n shorB_W shorB_R = true := by rfl
theorem shorB_rows : checkRowsRange shorB_S2 shorB_DEN 0 shorB_n shorB_W shorB_R = true := by rfl

end DK11SOS

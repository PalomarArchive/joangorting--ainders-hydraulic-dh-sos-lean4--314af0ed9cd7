/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import DK11SOS.Poly5

/-!
# Benchmark A Exact Rational Chordal-Sparse Level-2 SOS Certificate

Pure GMP-`Nat` (`SNat`) Chordal-Sparse Level-2 Putinar SOS certificate data and kernel-verified
`rfl` checks (`CholeskyNat` PSD checks on each clique Gram matrix + exact normalized polynomial
identity check `polyEq5`).
-/

@[expose] public section

namespace DK11SOS

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

def certA_L : Nat := 240000000000000
def certA_D_lhs : Nat := 1000
def certA_lhs_base : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 7577),
    ((0, 0, 0, 1, 0), SNat.m 250),
    ((0, 0, 0, 2, 0), SNat.p 4000),
    ((0, 0, 1, 0, 0), SNat.p 750),
    ((0, 0, 2, 0, 0), SNat.p 2000),
    ((0, 1, 0, 1, 0), SNat.m 250),
    ((1, 0, 0, 1, 0), SNat.p 250)
  ]
def certA_lhs_scaled : Poly5 := polyScaleNat5 240000000000 certA_lhs_base

def certA_D_g0 : Nat := 1
def certA_g0 : Poly5 := [
    ((1, 0, 0, 0, 0), SNat.p 1)
  ]
def certA_D_g1 : Nat := 1
def certA_g1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 3),
    ((1, 0, 0, 0, 0), SNat.m 1)
  ]
def certA_D_g2 : Nat := 1
def certA_g2 : Poly5 := [
    ((0, 1, 0, 0, 0), SNat.m 1)
  ]
def certA_D_g3 : Nat := 1
def certA_g3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 1),
    ((0, 1, 0, 0, 0), SNat.m 1),
    ((1, 0, 0, 0, 0), SNat.p 1)
  ]
def certA_D_g4 : Nat := 1
def certA_g4 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 2),
    ((0, 1, 0, 0, 0), SNat.m 1),
    ((1, 0, 0, 0, 0), SNat.p 1)
  ]
def certA_D_g5 : Nat := 5
def certA_g5 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 2),
    ((0, 0, 1, 0, 0), SNat.p 5)
  ]
def certA_D_g6 : Nat := 2
def certA_g6 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 3),
    ((0, 0, 1, 0, 0), SNat.m 2)
  ]
def certA_D_g7 : Nat := 1
def certA_g7 : Poly5 := [
    ((0, 0, 0, 1, 0), SNat.p 1)
  ]
def certA_D_g8 : Nat := 2
def certA_g8 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 3),
    ((0, 0, 0, 1, 0), SNat.m 2)
  ]
def certA_D_g9 : Nat := 4
def certA_g9 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 47),
    ((0, 0, 1, 0, 0), SNat.m 6),
    ((0, 0, 2, 0, 0), SNat.m 48),
    ((1, 0, 0, 0, 0), SNat.m 12),
    ((2, 0, 0, 0, 0), SNat.p 2)
  ]
def certA_D_g10 : Nat := 4
def certA_g10 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 17),
    ((0, 0, 1, 0, 0), SNat.p 6),
    ((0, 0, 2, 0, 0), SNat.p 48),
    ((2, 0, 0, 0, 0), SNat.m 2)
  ]
def certA_D_g11 : Nat := 4
def certA_g11 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 35),
    ((0, 0, 1, 0, 0), SNat.p 6),
    ((0, 0, 2, 0, 0), SNat.p 48),
    ((1, 0, 0, 0, 0), SNat.p 12),
    ((2, 0, 0, 0, 0), SNat.m 2)
  ]
def certA_D_g12 : Nat := 4
def certA_g12 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 41),
    ((0, 0, 1, 0, 0), SNat.p 6),
    ((0, 0, 2, 0, 0), SNat.p 48),
    ((0, 1, 0, 0, 0), SNat.p 16),
    ((0, 2, 0, 0, 0), SNat.p 4),
    ((1, 0, 0, 0, 0), SNat.m 4),
    ((1, 1, 0, 0, 0), SNat.m 8),
    ((2, 0, 0, 0, 0), SNat.p 2)
  ]
def certA_D_g13 : Nat := 1
def certA_g13 : Poly5 := [
    ((1, 0, 0, 0, 0), SNat.p 3),
    ((2, 0, 0, 0, 0), SNat.m 1)
  ]
def certA_D_g14 : Nat := 1
def certA_g14 : Poly5 := [
    ((0, 1, 0, 0, 0), SNat.m 3),
    ((0, 2, 0, 0, 0), SNat.m 1)
  ]
def certA_D_g15 : Nat := 10
def certA_g15 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 6),
    ((0, 0, 1, 0, 0), SNat.p 19),
    ((0, 0, 2, 0, 0), SNat.m 10)
  ]
def certA_D_g16 : Nat := 2
def certA_g16 : Poly5 := [
    ((0, 0, 0, 1, 0), SNat.p 3),
    ((0, 0, 0, 2, 0), SNat.m 2)
  ]
def certA_D_h0 : Nat := 2
def certA_h0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 9),
    ((0, 2, 0, 0, 0), SNat.m 2),
    ((1, 0, 0, 0, 0), SNat.p 6)
  ]
def certA_D_h1 : Nat := 2
def certA_h1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 11),
    ((0, 0, 0, 1, 0), SNat.m 1),
    ((0, 0, 0, 2, 0), SNat.p 20),
    ((0, 1, 0, 0, 0), SNat.m 14),
    ((0, 1, 0, 1, 0), SNat.m 1),
    ((0, 2, 0, 0, 0), SNat.m 7),
    ((1, 0, 0, 0, 0), SNat.p 14),
    ((1, 0, 0, 1, 0), SNat.p 1),
    ((1, 1, 0, 0, 0), SNat.p 10),
    ((2, 0, 0, 0, 0), SNat.m 5)
  ]

def certA_Q0_n : Nat := 10
def certA_Q0_D : Nat := 240000000000000
def certA_Q0_S2 : Nat := 1152921504606846976
def certA_Q0_DEN : Nat := 1
def certA_Q0_basis : List Mono5 := [(0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (2, 0, 0, 0, 0), (1, 1, 0, 0, 0), (1, 0, 1, 0, 0), (0, 2, 0, 0, 0), (0, 1, 1, 0, 0), (0, 0, 2, 0, 0)]
def certA_Q0_W : List (List SNat) := [
    [SNat.p 2463785840922, SNat.m 1822013006232, SNat.p 1437754237446, SNat.m 1264166927520, SNat.m 275592312276, SNat.m 1762152678153, SNat.p 1226555886972, SNat.m 2143032515670, SNat.m 2825697428664, SNat.m 482546535196],
    [SNat.m 1822013006232, SNat.p 2597327687724, SNat.m 2094912678153, SNat.m 193644113028, SNat.m 1198810484640, SNat.p 2243414071830, SNat.p 1575804690102, SNat.p 5583860679360, SNat.p 7266651561216, SNat.m 434357138916],
    [SNat.p 1437754237446, SNat.m 2094912678153, SNat.p 5621567484330, SNat.m 4218297428664, SNat.m 2462865928170, SNat.m 6479499320640, SNat.p 5807091561216, SNat.m 5923504282980, SNat.m 6898287454950, SNat.p 2350053967320],
    [SNat.m 1264166927520, SNat.m 193644113028, SNat.m 4218297428664, SNat.p 6692973464804, SNat.p 5351844690102, SNat.p 5323971561216, SNat.m 11013437138916, SNat.m 1043127454950, SNat.m 2225906032680, SNat.m 1275496794852],
    [SNat.m 275592312276, SNat.m 1198810484640, SNat.m 2462865928170, SNat.p 5351844690102, SNat.p 4706641537560, SNat.p 3274824768780, SNat.m 9317602100400, SNat.m 3103674844500, SNat.m 4719168145080, SNat.m 812783813960],
    [SNat.m 1762152678153, SNat.p 2243414071830, SNat.m 6479499320640, SNat.p 5323971561216, SNat.p 3274824768780, SNat.p 7542125155500, SNat.m 7540008145080, SNat.p 6157776297840, SNat.p 7055404589640, SNat.m 2610875410320],
    [SNat.p 1226555886972, SNat.p 1575804690102, SNat.p 5807091561216, SNat.m 11013437138916, SNat.m 9317602100400, SNat.m 7540008145080, SNat.p 18746136186040, SNat.p 4515364589640, SNat.p 7278804589680, SNat.p 1811580362880],
    [SNat.m 2143032515670, SNat.p 5583860679360, SNat.m 5923504282980, SNat.m 1043127454950, SNat.m 3103674844500, SNat.p 6157776297840, SNat.p 4515364589640, SNat.p 15229823712000, SNat.p 19478731678080, SNat.m 2792057854080],
    [SNat.m 2825697428664, SNat.p 7266651561216, SNat.m 6898287454950, SNat.m 2225906032680, SNat.m 4719168145080, SNat.p 7055404589640, SNat.p 7278804589680, SNat.p 19478731678080, SNat.p 25084662145920, SNat.m 3200600835600],
    [SNat.m 482546535196, SNat.m 434357138916, SNat.p 2350053967320, SNat.m 1275496794852, SNat.m 812783813960, SNat.m 2610875410320, SNat.p 1811580362880, SNat.m 2792057854080, SNat.m 3200600835600, SNat.p 1606797893280]
  ]
def certA_Q0_R : List (List SNat) := [
    [SNat.p 1685243891392736, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 1246489002148058, SNat.p 1200114747823476, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 983607053648008, SNat.m 990917330418090, SNat.p 2128690053837179, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 864851220404700, SNat.m 1084299646545706, SNat.m 2389799942714348, SNat.p 284870512575591, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 188540249248279, SNat.m 1347494260671906, SNat.m 1874061928762774, SNat.p 236868767839020, SNat.p 79877429318297, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 1205536912146376, SNat.p 903073498964986, SNat.m 2531936627011478, SNat.p 83867938652683, SNat.p 4235147056303, SNat.p 91420648963592, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 839120477406668, SNat.p 2385383202760742, SNat.p 3867859231160192, SNat.m 498592199567230, SNat.m 40775258660944, SNat.m 5033181178530, SNat.p 86749432951799, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 1466107241217028, SNat.p 3841521414662428, SNat.m 742537364142067, SNat.m 280001426335607, SNat.m 44105696847999, SNat.p 70252399577506, SNat.p 41262890256614, SNat.p 114819281736729, SNat.p 0, SNat.p 0],
    [SNat.m 1933137006256494, SNat.p 4973061821205587, SNat.m 527950798121409, SNat.m 377639800385188, SNat.m 51250098029996, SNat.p 87182477419343, SNat.p 39968340287444, SNat.p 98778730071648, SNat.p 94091600795649, SNat.p 0],
    [SNat.m 330123301584092, SNat.m 760156270529660, SNat.p 1071498096924065, SNat.m 68895543911206, SNat.p 9380794584087, SNat.m 32044986460603, SNat.p 4078519758560, SNat.m 35097755877648, SNat.m 17557048292560, SNat.p 98294479468682]
  ]
theorem certA_Q0_meta : checkMatMeta certA_Q0_n certA_Q0_W certA_Q0_R = true := by rfl
theorem certA_Q0_rows : checkRowsRange certA_Q0_S2 certA_Q0_DEN 0 certA_Q0_n certA_Q0_W certA_Q0_R = true := by rfl
def certA_Q0_term : Poly5 := polyScaleNat5 1 (gramToPoly5 certA_Q0_W certA_Q0_basis)


def certA_Q1_n : Nat := 10
def certA_Q1_D : Nat := 240000000000000
def certA_Q1_S2 : Nat := 1152921504606846976
def certA_Q1_DEN : Nat := 1
def certA_Q1_basis : List Mono5 := [(0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 1, 0), (2, 0, 0, 0, 0), (1, 1, 0, 0, 0), (1, 0, 0, 1, 0), (0, 2, 0, 0, 0), (0, 1, 0, 1, 0), (0, 0, 0, 2, 0)]
def certA_Q1_W : List (List SNat) := [
    [SNat.p 15790385840922, SNat.m 1394693006232, SNat.m 2939125762554, SNat.m 4956584205840, SNat.m 5238672312276, SNat.p 3917207321847, SNat.p 2676205468380, SNat.m 3346992515670, SNat.m 9999106737780, SNat.p 7124485590000],
    [SNat.m 1394693006232, SNat.p 217247687724, SNat.p 470447321847, SNat.p 647245468380, SNat.p 357829515360, SNat.m 731265928170, SNat.m 264593195700, SNat.m 205179320640, SNat.p 724482194560, SNat.m 634421262660],
    [SNat.m 2939125762554, SNat.p 470447321847, SNat.p 1105127484330, SNat.p 1438693262220, SNat.p 799574071830, SNat.m 1409619320640, SNat.m 691157805440, SNat.m 288784282980, SNat.p 1323316828950, SNat.m 1394679956940],
    [SNat.m 4956584205840, SNat.p 647245468380, SNat.p 1438693262220, SNat.p 2067445590000, SNat.p 1413606804300, SNat.m 2095757805440, SNat.m 937301262660, SNat.m 80323171050, SNat.p 2723120043060, SNat.m 2265994615560],
    [SNat.m 5238672312276, SNat.p 357829515360, SNat.p 799574071830, SNat.p 1413606804300, SNat.p 1994161537560, SNat.m 413735231220, SNat.m 1068420000000, SNat.p 2205005155500, SNat.p 3234585000000, SNat.m 2440894794400],
    [SNat.p 3917207321847, SNat.m 731265928170, SNat.m 1409619320640, SNat.m 2095757805440, SNat.m 413735231220, SNat.p 4122245155500, SNat.p 67785000000, SNat.p 3057096297840, SNat.m 2705745000000, SNat.p 1519623543600],
    [SNat.p 2676205468380, SNat.m 264593195700, SNat.m 691157805440, SNat.m 937301262660, SNat.m 1068420000000, SNat.p 67785000000, SNat.p 826105205600, SNat.m 1246185000000, SNat.m 1186256456400, SNat.p 1350854299920],
    [SNat.m 3346992515670, SNat.m 205179320640, SNat.m 288784282980, SNat.m 80323171050, SNat.p 2205005155500, SNat.p 3057096297840, SNat.m 1246185000000, SNat.p 5537063712000, SNat.p 1953000000000, SNat.m 1799904972080],
    [SNat.m 9999106737780, SNat.p 724482194560, SNat.p 1323316828950, SNat.p 2723120043060, SNat.p 3234585000000, SNat.m 2705745000000, SNat.m 1186256456400, SNat.p 1953000000000, SNat.p 7209215027920, SNat.m 4323373224240],
    [SNat.p 7124485590000, SNat.m 634421262660, SNat.m 1394679956940, SNat.m 2265994615560, SNat.m 2440894794400, SNat.p 1519623543600, SNat.p 1350854299920, SNat.m 1799904972080, SNat.m 4323373224240, SNat.p 3279449574240]
  ]
def certA_Q1_R : List (List SNat) := [
    [SNat.p 4266633224719600, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 376871288090464, SNat.p 327904308387176, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 794204966285847, SNat.p 741300981026149, SNat.p 304828216074913, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 1339358744782461, SNat.p 736365328899971, SNat.p 161096284743362, SNat.p 143591067859352, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 1415584055694969, SNat.m 368838225466956, SNat.p 232925921372090, SNat.m 223697894716687, SNat.p 232336618517954, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 1058500302579349, SNat.m 1354583731701969, SNat.p 720537032527179, SNat.m 815788553661990, SNat.p 737928067760570, SNat.p 259164754181627, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 723159145099592, SNat.m 99166939730176, SNat.m 488805021814546, SNat.p 276497087201883, SNat.m 296902057688256, SNat.m 95636741052055, SNat.p 77760472537025, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 904417943571353, SNat.m 1760894235493142, SNat.p 833629495011687, SNat.m 985991305829672, SNat.p 850899180749299, SNat.p 245852541709543, SNat.m 13960946207390, SNat.p 111258198484021, SNat.p 0, SNat.p 0],
    [SNat.m 2701939580382704, SNat.m 558127305763721, SNat.m 677342429772892, SNat.p 284002334062486, SNat.m 345005175044583, SNat.m 159021399147222, SNat.p 47179851693509, SNat.p 28451614768274, SNat.p 109349082676533, SNat.p 0],
    [SNat.p 1925164928258490, SNat.m 17988572428929, SNat.m 215354149017130, SNat.p 96882590123802, SNat.m 102128541678093, SNat.m 2230856402503, SNat.p 10995394967224, SNat.m 27120646594830, SNat.m 14547046657996, SNat.p 78620058897149]
  ]
theorem certA_Q1_meta : checkMatMeta certA_Q1_n certA_Q1_W certA_Q1_R = true := by rfl
theorem certA_Q1_rows : checkRowsRange certA_Q1_S2 certA_Q1_DEN 0 certA_Q1_n certA_Q1_W certA_Q1_R = true := by rfl
def certA_Q1_term : Poly5 := polyScaleNat5 1 (gramToPoly5 certA_Q1_W certA_Q1_basis)

def certA_S0_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 174),
    ((0, 0, 1, 0, 0), SNat.p 123),
    ((0, 1, 0, 0, 0), SNat.p 145),
    ((1, 0, 0, 0, 0), SNat.m 28)
  ]
def certA_S0_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 199),
    ((0, 0, 1, 0, 0), SNat.m 471),
    ((0, 1, 0, 0, 0), SNat.p 200),
    ((1, 0, 0, 0, 0), SNat.p 199)
  ]
def certA_S0_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 431),
    ((0, 0, 1, 0, 0), SNat.p 185),
    ((0, 1, 0, 0, 0), SNat.p 443),
    ((1, 0, 0, 0, 0), SNat.p 425)
  ]
def certA_Sg0_term : Poly5 := polyMul5 (sosScaled5 [(240, certA_S0_p0), (240, certA_S0_p1), (240, certA_S0_p2)]) certA_g0
def certA_S1_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 92),
    ((0, 0, 1, 0, 0), SNat.m 134),
    ((0, 1, 0, 0, 0), SNat.m 129),
    ((1, 0, 0, 0, 0), SNat.p 4)
  ]
def certA_S1_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 245),
    ((0, 0, 1, 0, 0), SNat.m 357),
    ((0, 1, 0, 0, 0), SNat.p 201),
    ((1, 0, 0, 0, 0), SNat.p 140)
  ]
def certA_S1_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 163632),
    ((0, 0, 1, 0, 0), SNat.m 8657),
    ((0, 1, 0, 0, 0), SNat.m 113209),
    ((1, 0, 0, 0, 0), SNat.m 146478)
  ]
def certA_Sg1_term : Poly5 := polyMul5 (sosScaled5 [(240, certA_S1_p0), (240, certA_S1_p1), (240, certA_S1_p2)]) certA_g1
def certA_S2_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 486),
    ((0, 0, 1, 0, 0), SNat.p 114),
    ((0, 1, 0, 0, 0), SNat.p 182),
    ((1, 0, 0, 0, 0), SNat.m 145)
  ]
def certA_S2_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 263),
    ((0, 0, 1, 0, 0), SNat.m 1129),
    ((0, 1, 0, 0, 0), SNat.p 447),
    ((1, 0, 0, 0, 0), SNat.p 554)
  ]
def certA_S2_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 7904),
    ((0, 0, 1, 0, 0), SNat.p 14290),
    ((0, 1, 0, 0, 0), SNat.p 23334),
    ((1, 0, 0, 0, 0), SNat.p 14027)
  ]
def certA_Sg2_term : Poly5 := polyMul5 (sosScaled5 [(240, certA_S2_p0), (240, certA_S2_p1), (240, certA_S2_p2)]) certA_g2
def certA_S3_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 317),
    ((0, 0, 1, 0, 0), SNat.p 69),
    ((0, 1, 0, 0, 0), SNat.p 103),
    ((1, 0, 0, 0, 0), SNat.m 103)
  ]
def certA_S3_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 94),
    ((0, 0, 1, 0, 0), SNat.m 503),
    ((0, 1, 0, 0, 0), SNat.p 506),
    ((1, 0, 0, 0, 0), SNat.p 458)
  ]
def certA_S3_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 1634),
    ((0, 0, 1, 0, 0), SNat.p 4547),
    ((0, 1, 0, 0, 0), SNat.p 3480),
    ((1, 0, 0, 0, 0), SNat.p 1482)
  ]
def certA_Sg3_term : Poly5 := polyMul5 (sosScaled5 [(240, certA_S3_p0), (240, certA_S3_p1), (240, certA_S3_p2)]) certA_g3
def certA_S4_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 471),
    ((0, 0, 1, 0, 0), SNat.p 28),
    ((0, 1, 0, 0, 0), SNat.p 119),
    ((1, 0, 0, 0, 0), SNat.p 285)
  ]
def certA_S4_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 32640),
    ((0, 0, 1, 0, 0), SNat.m 58997),
    ((0, 1, 0, 0, 0), SNat.p 51089),
    ((1, 0, 0, 0, 0), SNat.p 38313)
  ]
def certA_S4_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 156562),
    ((0, 0, 1, 0, 0), SNat.m 471569),
    ((0, 1, 0, 0, 0), SNat.m 415431),
    ((1, 0, 0, 0, 0), SNat.m 38824)
  ]
def certA_Sg4_term : Poly5 := polyMul5 (sosScaled5 [(240, certA_S4_p0), (240, certA_S4_p1), (240, certA_S4_p2)]) certA_g4
def certA_S5_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 239),
    ((0, 0, 1, 0, 0), SNat.p 184),
    ((0, 1, 0, 0, 0), SNat.p 235),
    ((1, 0, 0, 0, 0), SNat.m 19)
  ]
def certA_S5_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 1663),
    ((0, 0, 1, 0, 0), SNat.m 90),
    ((0, 1, 0, 0, 0), SNat.p 1929),
    ((1, 0, 0, 0, 0), SNat.p 2057)
  ]
def certA_S5_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 201274),
    ((0, 0, 1, 0, 0), SNat.m 351567),
    ((0, 1, 0, 0, 0), SNat.p 76017),
    ((1, 0, 0, 0, 0), SNat.p 76091)
  ]
def certA_Sg5_term : Poly5 := polyMul5 (sosScaled5 [(48, certA_S5_p0), (48, certA_S5_p1), (48, certA_S5_p2)]) certA_g5
def certA_S6_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 21),
    ((0, 0, 1, 0, 0), SNat.p 349),
    ((0, 1, 0, 0, 0), SNat.p 112),
    ((1, 0, 0, 0, 0), SNat.m 55)
  ]
def certA_S6_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 311),
    ((0, 0, 1, 0, 0), SNat.p 97),
    ((0, 1, 0, 0, 0), SNat.m 282),
    ((1, 0, 0, 0, 0), SNat.m 73)
  ]
def certA_S6_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 9411),
    ((0, 0, 1, 0, 0), SNat.m 445),
    ((0, 1, 0, 0, 0), SNat.p 7760),
    ((1, 0, 0, 0, 0), SNat.p 9559)
  ]
def certA_Sg6_term : Poly5 := polyMul5 (sosScaled5 [(120, certA_S6_p0), (120, certA_S6_p1), (120, certA_S6_p2)]) certA_g6
def certA_S7_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 249),
    ((0, 0, 0, 1, 0), SNat.p 47),
    ((0, 1, 0, 0, 0), SNat.p 162),
    ((1, 0, 0, 0, 0), SNat.m 34)
  ]
def certA_S7_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 109),
    ((0, 0, 0, 1, 0), SNat.p 293),
    ((0, 1, 0, 0, 0), SNat.p 71),
    ((1, 0, 0, 0, 0), SNat.m 58)
  ]
def certA_S7_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 490),
    ((0, 0, 0, 1, 0), SNat.m 230),
    ((0, 1, 0, 0, 0), SNat.p 1029),
    ((1, 0, 0, 0, 0), SNat.p 1019)
  ]
def certA_Sg7_term : Poly5 := polyMul5 (sosScaled5 [(240, certA_S7_p0), (240, certA_S7_p1), (240, certA_S7_p2)]) certA_g7
def certA_S8_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 139),
    ((0, 0, 0, 1, 0), SNat.p 246),
    ((0, 1, 0, 0, 0), SNat.m 190),
    ((1, 0, 0, 0, 0), SNat.m 189)
  ]
def certA_S8_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 220),
    ((0, 0, 0, 1, 0), SNat.p 659),
    ((0, 1, 0, 0, 0), SNat.p 689),
    ((1, 0, 0, 0, 0), SNat.p 1)
  ]
def certA_S8_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 298471),
    ((0, 0, 0, 1, 0), SNat.m 22239),
    ((0, 1, 0, 0, 0), SNat.m 73831),
    ((1, 0, 0, 0, 0), SNat.m 174263)
  ]
def certA_Sg8_term : Poly5 := polyMul5 (sosScaled5 [(120, certA_S8_p0), (120, certA_S8_p1), (120, certA_S8_p2)]) certA_g8
def certA_S9_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 139),
    ((0, 0, 1, 0, 0), SNat.p 33),
    ((0, 1, 0, 0, 0), SNat.p 337),
    ((1, 0, 0, 0, 0), SNat.m 57)
  ]
def certA_S9_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 63457),
    ((0, 0, 1, 0, 0), SNat.m 22569),
    ((0, 1, 0, 0, 0), SNat.m 25791),
    ((1, 0, 0, 0, 0), SNat.m 319147)
  ]
def certA_S9_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 206694),
    ((0, 0, 1, 0, 0), SNat.m 385919),
    ((0, 1, 0, 0, 0), SNat.p 132688),
    ((1, 0, 0, 0, 0), SNat.p 57665)
  ]
def certA_S9_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 801778),
    ((0, 0, 1, 0, 0), SNat.m 545076),
    ((0, 1, 0, 0, 0), SNat.m 294167),
    ((1, 0, 0, 0, 0), SNat.m 97101)
  ]
def certA_Sg9_term : Poly5 := polyMul5 (sosScaled5 [(240, certA_S9_p0), (60, certA_S9_p1), (60, certA_S9_p2), (60, certA_S9_p3)]) certA_g9
def certA_S10_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 57),
    ((0, 0, 1, 0, 0), SNat.m 76),
    ((0, 1, 0, 0, 0), SNat.m 67),
    ((1, 0, 0, 0, 0), SNat.p 8)
  ]
def certA_S10_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 150),
    ((0, 0, 1, 0, 0), SNat.m 199),
    ((0, 1, 0, 0, 0), SNat.p 105),
    ((1, 0, 0, 0, 0), SNat.p 67)
  ]
def certA_S10_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 209182),
    ((0, 0, 1, 0, 0), SNat.m 13565),
    ((0, 1, 0, 0, 0), SNat.m 187524),
    ((1, 0, 0, 0, 0), SNat.m 214347)
  ]
def certA_Sg10_term : Poly5 := polyMul5 (sosScaled5 [(60, certA_S10_p0), (60, certA_S10_p1), (60, certA_S10_p2)]) certA_g10
def certA_S11_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 81),
    ((0, 0, 1, 0, 0), SNat.p 77),
    ((0, 1, 0, 0, 0), SNat.p 75),
    ((1, 0, 0, 0, 0), SNat.m 15)
  ]
def certA_S11_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 147),
    ((0, 0, 1, 0, 0), SNat.m 228),
    ((0, 1, 0, 0, 0), SNat.p 89),
    ((1, 0, 0, 0, 0), SNat.p 68)
  ]
def certA_S11_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 377),
    ((0, 0, 1, 0, 0), SNat.p 57),
    ((0, 1, 0, 0, 0), SNat.p 437),
    ((1, 0, 0, 0, 0), SNat.p 439)
  ]
def certA_Sg11_term : Poly5 := polyMul5 (sosScaled5 [(60, certA_S11_p0), (60, certA_S11_p1), (60, certA_S11_p2)]) certA_g11
def certA_S12_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 1),
    ((0, 0, 1, 0, 0), SNat.m 4),
    ((0, 1, 0, 0, 0), SNat.p 34),
    ((1, 0, 0, 0, 0), SNat.m 46)
  ]
def certA_S12_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 38721),
    ((0, 0, 1, 0, 0), SNat.p 8484),
    ((0, 1, 0, 0, 0), SNat.m 126452),
    ((1, 0, 0, 0, 0), SNat.m 96847)
  ]
def certA_S12_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 214034),
    ((0, 0, 1, 0, 0), SNat.p 550777),
    ((0, 1, 0, 0, 0), SNat.p 854),
    ((1, 0, 0, 0, 0), SNat.m 38442)
  ]
def certA_S12_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 520423),
    ((0, 0, 1, 0, 0), SNat.m 206300),
    ((0, 1, 0, 0, 0), SNat.m 126479),
    ((1, 0, 0, 0, 0), SNat.m 61001)
  ]
def certA_Sg12_term : Poly5 := polyMul5 (sosScaled5 [(60, certA_S12_p0), (60, certA_S12_p1), (60, certA_S12_p2), (240, certA_S12_p3)]) certA_g12
def certA_S13_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 74),
    ((0, 0, 1, 0, 0), SNat.m 50),
    ((0, 1, 0, 0, 0), SNat.m 183),
    ((1, 0, 0, 0, 0), SNat.m 68)
  ]
def certA_S13_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 72),
    ((0, 0, 1, 0, 0), SNat.p 289),
    ((0, 1, 0, 0, 0), SNat.m 20),
    ((1, 0, 0, 0, 0), SNat.m 78)
  ]
def certA_S13_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 414775),
    ((0, 0, 1, 0, 0), SNat.p 28201),
    ((0, 1, 0, 0, 0), SNat.m 81389),
    ((1, 0, 0, 0, 0), SNat.m 254151)
  ]
def certA_Sg13_term : Poly5 := polyMul5 (sosScaled5 [(240, certA_S13_p0), (240, certA_S13_p1), (240, certA_S13_p2)]) certA_g13
def certA_S14_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 294),
    ((0, 0, 1, 0, 0), SNat.m 375),
    ((0, 1, 0, 0, 0), SNat.m 158),
    ((1, 0, 0, 0, 0), SNat.m 112)
  ]
def certA_S14_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 14608),
    ((0, 0, 1, 0, 0), SNat.m 21577),
    ((0, 1, 0, 0, 0), SNat.p 53210),
    ((1, 0, 0, 0, 0), SNat.p 35314)
  ]
def certA_S14_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 421468),
    ((0, 0, 1, 0, 0), SNat.m 326891),
    ((0, 1, 0, 0, 0), SNat.m 153226),
    ((1, 0, 0, 0, 0), SNat.p 205491)
  ]
def certA_Sg14_term : Poly5 := polyMul5 (sosScaled5 [(240, certA_S14_p0), (240, certA_S14_p1), (240, certA_S14_p2)]) certA_g14
def certA_S15_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 214),
    ((0, 0, 1, 0, 0), SNat.m 141),
    ((0, 1, 0, 0, 0), SNat.m 216),
    ((1, 0, 0, 0, 0), SNat.p 6)
  ]
def certA_S15_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 1250),
    ((0, 0, 1, 0, 0), SNat.p 88),
    ((0, 1, 0, 0, 0), SNat.m 1337),
    ((1, 0, 0, 0, 0), SNat.m 1479)
  ]
def certA_S15_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 288366),
    ((0, 0, 1, 0, 0), SNat.m 578177),
    ((0, 1, 0, 0, 0), SNat.p 93775),
    ((1, 0, 0, 0, 0), SNat.p 124450)
  ]
def certA_Sg15_term : Poly5 := polyMul5 (sosScaled5 [(24, certA_S15_p0), (24, certA_S15_p1), (24, certA_S15_p2)]) certA_g15
def certA_S16_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 285),
    ((0, 0, 0, 1, 0), SNat.p 81),
    ((0, 1, 0, 0, 0), SNat.p 556),
    ((1, 0, 0, 0, 0), SNat.p 189)
  ]
def certA_S16_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 11440),
    ((0, 0, 0, 1, 0), SNat.p 164768),
    ((0, 1, 0, 0, 0), SNat.p 1272),
    ((1, 0, 0, 0, 0), SNat.m 91207)
  ]
def certA_S16_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 216257),
    ((0, 0, 0, 1, 0), SNat.p 72221),
    ((0, 1, 0, 0, 0), SNat.p 65027),
    ((1, 0, 0, 0, 0), SNat.p 104250)
  ]
def certA_Sg16_term : Poly5 := polyMul5 (sosScaled5 [(120, certA_S16_p0), (120, certA_S16_p1), (120, certA_S16_p2)]) certA_g16
def certA_L0_poly : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 831040),
    ((0, 0, 1, 0, 0), SNat.p 941327),
    ((0, 0, 2, 0, 0), SNat.p 1125713),
    ((0, 1, 0, 0, 0), SNat.p 827613),
    ((0, 1, 1, 0, 0), SNat.p 543957),
    ((0, 2, 0, 0, 0), SNat.p 281743),
    ((1, 0, 0, 0, 0), SNat.p 128163),
    ((1, 0, 1, 0, 0), SNat.m 252184),
    ((1, 1, 0, 0, 0), SNat.p 124222),
    ((2, 0, 0, 0, 0), SNat.m 192490)
  ]
def certA_Lh0_term : Poly5 := polyScaleNat5 60000000 (polyMul5 certA_L0_poly certA_h0)
def certA_L1_poly : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 802719),
    ((0, 0, 0, 1, 0), SNat.m 11140),
    ((0, 0, 0, 2, 0), SNat.p 3740),
    ((0, 1, 0, 0, 0), SNat.m 7591),
    ((0, 1, 0, 1, 0), SNat.p 9355),
    ((0, 2, 0, 0, 0), SNat.m 385),
    ((1, 0, 0, 0, 0), SNat.m 3099),
    ((1, 0, 0, 1, 0), SNat.m 5438),
    ((1, 1, 0, 0, 0), SNat.m 500),
    ((2, 0, 0, 0, 0), SNat.p 8424)
  ]
def certA_Lh1_term : Poly5 := polyScaleNat5 60000000 (polyMul5 certA_L1_poly certA_h1)

def certA_rhs_list : List Poly5 := [certA_Q0_term, certA_Q1_term, certA_Sg0_term, certA_Sg1_term, certA_Sg2_term, certA_Sg3_term, certA_Sg4_term, certA_Sg5_term, certA_Sg6_term, certA_Sg7_term, certA_Sg8_term, certA_Sg9_term, certA_Sg10_term, certA_Sg11_term, certA_Sg12_term, certA_Sg13_term, certA_Sg14_term, certA_Sg15_term, certA_Sg16_term, certA_Lh0_term, certA_Lh1_term]
def certA_rhs_scaled : Poly5 := polySum5 certA_rhs_list

theorem certA_poly_eq : polyEq5 certA_lhs_scaled certA_rhs_scaled = true := by rfl

end DK11SOS

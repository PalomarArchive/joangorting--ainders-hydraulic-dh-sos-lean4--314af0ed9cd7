/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import DK11SOS.Poly5

/-!
# Benchmark B Exact Rational Chordal-Sparse Level-2 SOS Certificate

Pure GMP-`Nat` (`SNat`) Chordal-Sparse Level-2 Putinar SOS certificate data and kernel-verified
`rfl` checks (`CholeskyNat` PSD checks on each clique Gram matrix + exact normalized polynomial
identity check `polyEq5`).
-/

@[expose] public section

namespace DK11SOS

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

def certB_L : Nat := 1200000000000000
def certB_D_lhs : Nat := 200
def certB_lhs_base : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 3463),
    ((0, 0, 0, 0, 1), SNat.m 500),
    ((0, 0, 0, 0, 2), SNat.p 100),
    ((0, 0, 0, 2, 0), SNat.p 500),
    ((0, 0, 1, 0, 0), SNat.m 288),
    ((0, 0, 1, 0, 1), SNat.p 600),
    ((0, 1, 0, 0, 0), SNat.p 288),
    ((1, 0, 0, 0, 1), SNat.p 600)
  ]
def certB_lhs_scaled : Poly5 := polyScaleNat5 6000000000000 certB_lhs_base

def certB_D_g0 : Nat := 10
def certB_g0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 1),
    ((1, 0, 0, 0, 0), SNat.p 10)
  ]
def certB_D_g1 : Nat := 1
def certB_g1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 5),
    ((1, 0, 0, 0, 0), SNat.m 1)
  ]
def certB_D_g2 : Nat := 10
def certB_g2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 1),
    ((0, 1, 0, 0, 0), SNat.p 10)
  ]
def certB_D_g3 : Nat := 1
def certB_g3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 5),
    ((0, 1, 0, 0, 0), SNat.m 1)
  ]
def certB_D_g4 : Nat := 1
def certB_g4 : Poly5 := [
    ((0, 0, 1, 0, 0), SNat.p 1)
  ]
def certB_D_g5 : Nat := 1
def certB_g5 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 3),
    ((0, 0, 1, 0, 0), SNat.m 1)
  ]
def certB_D_g6 : Nat := 1
def certB_g6 : Poly5 := [
    ((0, 0, 1, 0, 0), SNat.m 1),
    ((0, 1, 0, 0, 0), SNat.p 1)
  ]
def certB_D_g7 : Nat := 1
def certB_g7 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 3),
    ((0, 1, 0, 0, 0), SNat.m 1),
    ((1, 0, 0, 0, 0), SNat.m 1)
  ]
def certB_D_g8 : Nat := 5
def certB_g8 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 2),
    ((0, 0, 0, 1, 0), SNat.p 5)
  ]
def certB_D_g9 : Nat := 5
def certB_g9 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 9),
    ((0, 0, 0, 1, 0), SNat.m 5)
  ]
def certB_D_g10 : Nat := 2
def certB_g10 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 5),
    ((0, 0, 0, 0, 1), SNat.p 2)
  ]
def certB_D_g11 : Nat := 2
def certB_g11 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 9),
    ((0, 0, 0, 0, 1), SNat.m 2)
  ]
def certB_D_g12 : Nat := 5
def certB_g12 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 21),
    ((0, 0, 0, 2, 0), SNat.m 50),
    ((0, 0, 1, 1, 0), SNat.m 2),
    ((0, 0, 2, 0, 0), SNat.p 11),
    ((1, 0, 0, 1, 0), SNat.m 2),
    ((1, 0, 1, 0, 0), SNat.p 2),
    ((2, 0, 0, 0, 0), SNat.p 1)
  ]
def certB_D_g13 : Nat := 5
def certB_g13 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 15),
    ((0, 0, 0, 2, 0), SNat.p 50),
    ((0, 0, 1, 1, 0), SNat.p 2),
    ((0, 0, 2, 0, 0), SNat.m 1),
    ((1, 0, 0, 1, 0), SNat.p 2),
    ((1, 0, 1, 0, 0), SNat.m 2),
    ((2, 0, 0, 0, 0), SNat.m 6)
  ]
def certB_D_g14 : Nat := 10
def certB_g14 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 5),
    ((1, 0, 0, 0, 0), SNat.p 51),
    ((2, 0, 0, 0, 0), SNat.m 10)
  ]
def certB_D_g15 : Nat := 10
def certB_g15 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 5),
    ((0, 1, 0, 0, 0), SNat.p 51),
    ((0, 2, 0, 0, 0), SNat.m 10)
  ]
def certB_D_g16 : Nat := 1
def certB_g16 : Poly5 := [
    ((0, 0, 1, 0, 0), SNat.p 3),
    ((0, 0, 2, 0, 0), SNat.m 1)
  ]
def certB_D_g17 : Nat := 25
def certB_g17 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 18),
    ((0, 0, 0, 1, 0), SNat.p 55),
    ((0, 0, 0, 2, 0), SNat.m 25)
  ]
def certB_D_g18 : Nat := 4
def certB_g18 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 45),
    ((0, 0, 0, 0, 1), SNat.p 28),
    ((0, 0, 0, 0, 2), SNat.m 4)
  ]
def certB_D_h0 : Nat := 2
def certB_h0 : Poly5 := [
    ((0, 0, 2, 0, 0), SNat.p 4),
    ((0, 2, 0, 0, 0), SNat.p 1),
    ((2, 0, 0, 0, 0), SNat.m 2)
  ]
def certB_D_h1 : Nat := 20
def certB_h1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 150),
    ((0, 0, 1, 0, 0), SNat.m 37),
    ((0, 0, 1, 0, 1), SNat.p 20),
    ((0, 1, 0, 0, 0), SNat.p 34),
    ((1, 0, 0, 0, 0), SNat.m 3),
    ((1, 0, 0, 0, 1), SNat.p 20)
  ]

def certB_Q0_n : Nat := 15
def certB_Q0_D : Nat := 1200000000000000
def certB_Q0_S2 : Nat := 1152921504606846976
def certB_Q0_DEN : Nat := 1
def certB_Q0_basis : List Mono5 := [(0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (2, 0, 0, 0, 0), (1, 1, 0, 0, 0), (1, 0, 1, 0, 0), (1, 0, 0, 1, 0), (0, 2, 0, 0, 0), (0, 1, 1, 0, 0), (0, 1, 0, 1, 0), (0, 0, 2, 0, 0), (0, 0, 1, 1, 0), (0, 0, 0, 2, 0)]
def certB_Q0_W : List (List SNat) := [
    [SNat.p 18451506896760, SNat.p 28741726305558, SNat.p 45732410925252, SNat.m 32286228391914, SNat.m 250788939912, SNat.p 2215159326440, SNat.m 9467119489443, SNat.p 62170241433, SNat.m 15503037118188, SNat.m 30589117785844, SNat.p 19024037309943, SNat.m 26208689510292, SNat.p 7894083745768, SNat.m 5044100689584, SNat.p 10124880187048],
    [SNat.p 28741726305558, SNat.p 115836559326440, SNat.p 55946680510557, SNat.m 20696629758567, SNat.p 5044562881812, SNat.p 10350794832930, SNat.m 4598570438520, SNat.m 80856059763600, SNat.m 19014703345620, SNat.m 76701064810485, SNat.p 67814371588420, SNat.m 59310204630040, SNat.p 6197826558465, SNat.m 5929653634840, SNat.p 13795558807380],
    [SNat.p 45732410925252, SNat.p 55946680510557, SNat.p 129678082214156, SNat.m 110367162690057, SNat.p 9236310489708, SNat.p 8515029561480, SNat.m 24969064810485, SNat.p 14296171588420, SNat.m 43876404630040, SNat.m 79173142004790, SNat.p 57421840226280, SNat.m 67668205650720, SNat.p 36610270644675, SNat.m 16853931405360, SNat.p 22163865397170],
    [SNat.m 32286228391914, SNat.m 20696629758567, SNat.m 110367162690057, SNat.p 157575483745768, SNat.m 8074700689584, SNat.m 8285459763600, SNat.p 20998771588420, SNat.m 10894973441535, SNat.p 37210346365160, SNat.p 61219240226280, SNat.m 77450329355325, SNat.p 39972668594640, SNat.m 88015307818260, SNat.m 16613270311380, SNat.m 20557549703100],
    [SNat.m 250788939912, SNat.p 5044562881812, SNat.p 9236310489708, SNat.m 8074700689584, SNat.p 11924880187048, SNat.p 4484896654380, SNat.p 1722995369960, SNat.m 5289453634840, SNat.m 3089041192620, SNat.m 9412405650720, SNat.p 12633668594640, SNat.m 8941934602830, SNat.p 3627129688620, SNat.m 10102549703100, SNat.m 5068436856720],
    [SNat.p 2215159326440, SNat.p 10350794832930, SNat.p 8515029561480, SNat.m 8285459763600, SNat.p 4484896654380, SNat.p 3157467908760, SNat.p 823090404480, SNat.m 9452583831000, SNat.m 2878294233600, SNat.m 10555857546880, SNat.p 13147734239160, SNat.m 7905752039280, SNat.p 4896210316240, SNat.m 4306770660480, SNat.p 456339715840],
    [SNat.m 9467119489443, SNat.m 4598570438520, SNat.m 24969064810485, SNat.p 20998771588420, SNat.p 1722995369960, SNat.p 823090404480, SNat.p 7202342453120, SNat.m 12174065760840, SNat.p 8448447960720, SNat.p 10224717476400, SNat.m 2664564097620, SNat.p 9654181908840, SNat.m 5419061399100, SNat.m 432277826880, SNat.m 5019177856560],
    [SNat.p 62170241433, SNat.m 80856059763600, SNat.p 14296171588420, SNat.m 10894973441535, SNat.m 5289453634840, SNat.m 9452583831000, SNat.m 12174065760840, SNat.p 100631610316240, SNat.m 4820370660480, SNat.p 37282235902380, SNat.m 59790461399100, SNat.p 19235722173120, SNat.m 13252684386960, SNat.m 11516036676240, SNat.m 1045599540000],
    [SNat.m 15503037118188, SNat.m 19014703345620, SNat.m 43876404630040, SNat.p 37210346365160, SNat.m 3089041192620, SNat.m 2878294233600, SNat.p 8448447960720, SNat.m 4820370660480, SNat.p 14860539715840, SNat.p 26817781908840, SNat.m 19382077826880, SNat.p 22932422143440, SNat.m 12269636676240, SNat.p 5770400460000, SNat.m 7537153905600],
    [SNat.m 30589117785844, SNat.m 76701064810485, SNat.m 79173142004790, SNat.p 61219240226280, SNat.m 9412405650720, SNat.m 10555857546880, SNat.p 10224717476400, SNat.p 37282235902380, SNat.p 26817781908840, SNat.p 70779081079800, SNat.m 63717213543600, SNat.p 55956709863600, SNat.m 24303302710680, SNat.p 11112698726040, SNat.m 14891574330400],
    [SNat.p 19024037309943, SNat.p 67814371588420, SNat.p 57421840226280, SNat.m 77450329355325, SNat.p 12633668594640, SNat.p 13147734239160, SNat.m 2664564097620, SNat.m 59790461399100, SNat.m 19382077826880, SNat.m 63717213543600, SNat.p 84503697289320, SNat.m 41203701273960, SNat.p 52261628400360, SNat.p 5973947164560, SNat.p 11123006447040],
    [SNat.m 26208689510292, SNat.m 59310204630040, SNat.m 67668205650720, SNat.p 39972668594640, SNat.m 8941934602830, SNat.m 7905752039280, SNat.p 9654181908840, SNat.p 19235722173120, SNat.p 22932422143440, SNat.p 55956709863600, SNat.m 41203701273960, SNat.p 48228425669600, SNat.m 7700052835440, SNat.p 17718206447040, SNat.m 10713429865200],
    [SNat.p 7894083745768, SNat.p 6197826558465, SNat.p 36610270644675, SNat.m 88015307818260, SNat.p 3627129688620, SNat.p 4896210316240, SNat.m 5419061399100, SNat.m 13252684386960, SNat.m 12269636676240, SNat.m 24303302710680, SNat.p 52261628400360, SNat.m 7700052835440, SNat.p 63801001723200, SNat.p 24788842409280, SNat.p 8378169954160],
    [SNat.m 5044100689584, SNat.m 5929653634840, SNat.m 16853931405360, SNat.m 16613270311380, SNat.m 10102549703100, SNat.m 4306770660480, SNat.m 432277826880, SNat.m 11516036676240, SNat.p 5770400460000, SNat.p 11112698726040, SNat.p 5973947164560, SNat.p 17718206447040, SNat.p 24788842409280, SNat.p 32775969954160, SNat.p 2085939820800],
    [SNat.p 10124880187048, SNat.p 13795558807380, SNat.p 22163865397170, SNat.m 20557549703100, SNat.m 5068436856720, SNat.p 456339715840, SNat.m 5019177856560, SNat.m 1045599540000, SNat.m 7537153905600, SNat.m 14891574330400, SNat.p 11123006447040, SNat.m 10713429865200, SNat.p 8378169954160, SNat.p 2085939820800, SNat.p 9135534151200]
  ]
def certB_Q0_R : List (List SNat) := [
    [SNat.p 4612083162707738, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 7184812842305196, SNat.p 9051358831370120, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 11432118232292446, SNat.m 1948381358720996, SNat.p 3875216699851294, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 8070862060048373, SNat.p 3770267480469084, SNat.m 7130364370471254, SNat.p 7174573749922833, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 62691836149014, SNat.p 692317502156205, SNat.p 3280936517916665, SNat.p 1528812419633276, SNat.p 401966633476212, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 553742145031857, SNat.p 878886852892975, SNat.p 1341633819442155, SNat.p 162991034315620, SNat.m 134384162777076, SNat.p 845461831696359, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 2366576070075320, SNat.p 1292802065364475, SNat.p 202950486249491, SNat.p 234512558859926, SNat.m 202279117141417, SNat.p 929093400242384, SNat.p 171963950872695, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 15541221995794, SNat.m 10311418715070814, SNat.m 976947027516536, SNat.p 2714474886874782, SNat.p 240824396280819, SNat.m 1115945790084011, SNat.m 122783181319063, SNat.p 227410694250031, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 3875425539764870, SNat.p 654238430598021, SNat.m 1292062327668760, SNat.m 7937126879982, SNat.m 14955037799252, SNat.m 17391614911630, SNat.p 1899076933493, SNat.m 32797288703873, SNat.p 114731554293774, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 7646620942876989, SNat.m 3700081647360746, SNat.m 2857263031512278, SNat.p 340525691902558, SNat.p 209928882652681, SNat.m 1038197749779732, SNat.m 101579492270514, SNat.p 52303947991740, SNat.p 30991909196486, SNat.p 153725540868300, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 4755599789792029, SNat.p 4862977338891389, SNat.p 5499364658602327, SNat.m 4186257313740363, SNat.m 363271439009629, SNat.p 1781622158436582, SNat.p 188666480350522, SNat.m 125320662048230, SNat.m 36685515386535, SNat.m 76827859594092, SNat.p 166041004889990, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 6551608173136128, SNat.m 2354114141034462, SNat.m 1988039103701370, SNat.m 1685337727359102, SNat.p 22162841189603, SNat.m 559358467017429, SNat.m 46962526166989, SNat.p 9330660779628, SNat.m 16418534967124, SNat.p 58796687201183, SNat.m 21364901729015, SNat.p 154358716799893, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 1973350997495886, SNat.m 776960697186495, SNat.p 4679833945899402, SNat.m 6864495126860579, SNat.m 40551579450106, SNat.p 82626168687299, SNat.p 10785967849364, SNat.m 56260403536442, SNat.p 9431376689039, SNat.p 12642197398207, SNat.p 30507318292272, SNat.p 31895249141001, SNat.p 147810189606390, SNat.p 0, SNat.p 0],
    [SNat.m 1260916586120140, SNat.p 245601188945231, SNat.m 1170976498624650, SNat.m 5380940117920123, SNat.p 427442582280704, SNat.m 2338950447392626, SNat.m 237472607007751, SNat.m 21049106328388, SNat.p 133701644432392, SNat.p 132914863780097, SNat.m 103191522210565, SNat.p 75338556380766, SNat.p 74110367521127, SNat.p 206803337281409, SNat.p 0],
    [SNat.p 2531002084611619, SNat.m 251849463355872, SNat.m 999225884736940, SNat.m 1317036742587130, SNat.m 543771659680753, SNat.p 979505663642021, SNat.p 117998706839524, SNat.m 19194194329249, SNat.m 84835079664034, SNat.m 45140913548733, SNat.p 120557957477206, SNat.p 5571040873558, SNat.m 22071556523495, SNat.m 80951710125254, SNat.p 167441249982712]
  ]
theorem certB_Q0_meta : checkMatMeta certB_Q0_n certB_Q0_W certB_Q0_R = true := by rfl
theorem certB_Q0_rows : checkRowsRange certB_Q0_S2 certB_Q0_DEN 0 certB_Q0_n certB_Q0_W certB_Q0_R = true := by rfl
def certB_Q0_term : Poly5 := polyScaleNat5 1 (gramToPoly5 certB_Q0_W certB_Q0_basis)


def certB_Q1_n : Nat := 15
def certB_Q1_D : Nat := 1200000000000000
def certB_Q1_S2 : Nat := 1152921504606846976
def certB_Q1_DEN : Nat := 1
def certB_Q1_basis : List Mono5 := [(0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 0, 1), (2, 0, 0, 0, 0), (1, 1, 0, 0, 0), (1, 0, 1, 0, 0), (1, 0, 0, 0, 1), (0, 2, 0, 0, 0), (0, 1, 1, 0, 0), (0, 1, 0, 0, 1), (0, 0, 2, 0, 0), (0, 0, 1, 0, 1), (0, 0, 0, 0, 2)]
def certB_Q1_W : List (List SNat) := [
    [SNat.p 17604306896760, SNat.m 2379073694442, SNat.m 1533789074748, SNat.m 52395228391914, SNat.m 64687318202700, SNat.p 24542359326440, SNat.p 21872680510557, SNat.m 25621429758567, SNat.p 32831062558650, SNat.m 18348517785844, SNat.m 24870762690057, SNat.m 9892538765250, SNat.m 53989316254232, SNat.p 48572500905300, SNat.p 7553760630600],
    [SNat.m 2379073694442, SNat.p 197814559326440, SNat.p 90584080510557, SNat.m 17272429758567, SNat.p 153842662558650, SNat.p 160228394832930, SNat.p 105387429561480, SNat.m 169323059763600, SNat.m 68736720816600, SNat.m 8833864810485, SNat.p 63490771588420, SNat.m 105446925066400, SNat.m 290558573441535, SNat.p 4580102979200, SNat.m 19651325722800],
    [SNat.m 1533789074748, SNat.p 90584080510557, SNat.p 184585882214156, SNat.m 84664362690057, SNat.p 108311061234750, SNat.p 46405029561480, SNat.p 30021535189515, SNat.m 29096428411580, SNat.m 34040925066400, SNat.m 14742142004790, SNat.p 57996640226280, SNat.m 126413961768600, SNat.m 174296929355325, SNat.m 2377967117600, SNat.p 4209001816200],
    [SNat.m 52395228391914, SNat.m 17272429758567, SNat.m 84664362690057, SNat.p 342399483745768, SNat.p 17413300905300, SNat.m 32897459763600, SNat.p 22634371588420, SNat.p 25769826558465, SNat.m 64427697020800, SNat.p 243504040226280, SNat.p 41651470644675, SNat.p 61480032882400, SNat.p 43268892181740, SNat.m 155312318054100, SNat.m 29790605685600],
    [SNat.m 64687318202700, SNat.p 153842662558650, SNat.p 108311061234750, SNat.p 17413300905300, SNat.p 617427960630600, SNat.m 52026720816600, SNat.m 127595925066400, SNat.p 92669702979200, SNat.m 200299925722800, SNat.m 154829361768600, SNat.p 48454632882400, SNat.m 70808398183800, SNat.p 65533881945900, SNat.m 145913405685600, SNat.m 42213715200000],
    [SNat.p 24542359326440, SNat.p 160228394832930, SNat.p 46405029561480, SNat.m 32897459763600, SNat.m 52026720816600, SNat.p 343407267908760, SNat.p 244762090404480, SNat.m 234897783831000, SNat.m 44399100000000, SNat.p 55532342453120, SNat.m 11854265760840, SNat.m 89119200000000, SNat.m 525197189683760, SNat.p 88579800000000, SNat.m 15145782680800],
    [SNat.p 21872680510557, SNat.p 105387429561480, SNat.p 30021535189515, SNat.p 22634371588420, SNat.m 127595925066400, SNat.p 244762090404480, SNat.p 204369542453120, SNat.m 189001865760840, SNat.m 3186600000000, SNat.p 110986317476400, SNat.m 5751564097620, SNat.m 69164400000000, SNat.m 418675061399100, SNat.p 66293500000000, SNat.m 7215902104200],
    [SNat.m 25621429758567, SNat.m 169323059763600, SNat.m 29096428411580, SNat.p 25769826558465, SNat.p 92669702979200, SNat.m 234897783831000, SNat.m 189001865760840, SNat.p 257483610316240, SNat.p 877800000000, SNat.m 46426764097620, SNat.m 54035261399100, SNat.p 72488500000000, SNat.p 360974515613040, SNat.m 72285150000000, SNat.p 8076567143400],
    [SNat.p 32831062558650, SNat.m 68736720816600, SNat.m 34040925066400, SNat.m 64427697020800, SNat.m 200299925722800, SNat.m 44399100000000, SNat.m 3186600000000, SNat.p 877800000000, SNat.p 102121217319200, SNat.m 3618000000000, SNat.m 47774300000000, SNat.p 15437097895800, SNat.p 25610850000000, SNat.p 78441567143400, SNat.p 22738373773200],
    [SNat.m 18348517785844, SNat.m 8833864810485, SNat.m 14742142004790, SNat.p 243504040226280, SNat.m 154829361768600, SNat.p 55532342453120, SNat.p 110986317476400, SNat.m 46426764097620, SNat.m 3618000000000, SNat.p 266359881079800, SNat.p 28944386456400, SNat.p 0, SNat.m 156697502710680, SNat.m 66491400000000, SNat.m 10361801680800],
    [SNat.m 24870762690057, SNat.p 63490771588420, SNat.p 57996640226280, SNat.p 41651470644675, SNat.p 48454632882400, SNat.m 11854265760840, SNat.m 5751564097620, SNat.m 54035261399100, SNat.m 47774300000000, SNat.p 28944386456400, SNat.p 155336097289320, SNat.m 6291000000000, SNat.p 100781228400360, SNat.m 82034850000000, SNat.m 5932912381800],
    [SNat.m 9892538765250, SNat.m 105446925066400, SNat.m 126413961768600, SNat.p 61480032882400, SNat.m 70808398183800, SNat.m 89119200000000, SNat.m 69164400000000, SNat.p 72488500000000, SNat.p 15437097895800, SNat.p 0, SNat.m 6291000000000, SNat.p 118396398319200, SNat.p 265348350000000, SNat.m 33415312381800, SNat.p 526263596400],
    [SNat.m 53989316254232, SNat.m 290558573441535, SNat.m 174296929355325, SNat.p 43268892181740, SNat.p 65533881945900, SNat.m 525197189683760, SNat.m 418675061399100, SNat.p 360974515613040, SNat.p 25610850000000, SNat.m 156697502710680, SNat.p 100781228400360, SNat.p 265348350000000, SNat.p 1096563001723200, SNat.m 180531000000000, SNat.p 17549234791200],
    [SNat.p 48572500905300, SNat.p 4580102979200, SNat.m 2377967117600, SNat.m 155312318054100, SNat.m 145913405685600, SNat.p 88579800000000, SNat.p 66293500000000, SNat.m 72285150000000, SNat.p 78441567143400, SNat.m 66491400000000, SNat.m 82034850000000, SNat.m 33415312381800, SNat.m 180531000000000, SNat.p 139513634791200, SNat.p 17914315003200],
    [SNat.p 7553760630600, SNat.m 19651325722800, SNat.p 4209001816200, SNat.m 29790605685600, SNat.m 42213715200000, SNat.m 15145782680800, SNat.m 7215902104200, SNat.p 8076567143400, SNat.p 22738373773200, SNat.m 10361801680800, SNat.m 5932912381800, SNat.p 526263596400, SNat.p 17549234791200, SNat.p 17914315003200, SNat.p 7116262581600]
  ]
def certB_Q1_R : List (List SNat) := [
    [SNat.p 4504905850536223, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 608866270321754, SNat.p 15089457709403156, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 392536152025801, SNat.p 6905306630593959, SNat.p 12844200305413222, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 13409289240669594, SNat.m 1860783877978466, SNat.m 7009055435742864, SNat.p 12742021347580700, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 16555151806859962, SNat.p 11086458087247312, SNat.p 3255964759485134, SNat.m 12436481279547230, SNat.p 12230853963799212, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 6281022241091467, SNat.p 12495814512920690, SNat.m 2360641011905703, SNat.p 4159622729800374, SNat.m 2871143613835110, SNat.p 13007853132261380, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 5597782630909939, SNat.p 8278079788870317, SNat.m 1584596408931507, SNat.p 8276169895925598, SNat.m 3117092834667206, SNat.p 7416619861670174, SNat.p 172063640517460, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 6557184173762388, SNat.m 13201842566869538, SNat.p 4285431544010288, SNat.m 4139495539385838, SNat.p 6476523685569306, SNat.m 1440281942171694, SNat.p 41144038361627, SNat.p 221499214454346, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.p 8402315009192648, SNat.m 4912844371981863, SNat.m 157550122148926, SNat.p 2208674350149419, SNat.m 767021925495159, SNat.m 4177108511406514, SNat.p 120972069956163, SNat.p 60387826058368, SNat.p 206638347461289, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 4695858567264559, SNat.m 864438129706824, SNat.m 1002056658950934, SNat.p 16413480229014102, SNat.m 3211108106229394, SNat.p 1880567698738977, SNat.p 89567522270680, SNat.p 41775993254954, SNat.p 34084076313804, SNat.p 162346575170366, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 6365069125235382, SNat.p 4594227396690895, SNat.p 2541419807307370, SNat.m 860802210791402, SNat.m 9764169462181308, SNat.m 3809302778789811, SNat.m 375509157675950, SNat.m 318698059235368, SNat.m 304283000966377, SNat.m 29936847902963, SNat.p 285379435988260, SNat.p 0, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 2531755613994908, SNat.m 8158910046519371, SNat.m 7038149734507416, SNat.m 2164502827221326, SNat.m 3033274759440452, SNat.m 93266695015748, SNat.m 179626608938082, SNat.m 92949184562152, SNat.m 145640929420493, SNat.m 43627173862979, SNat.p 85351530805294, SNat.p 143399442819348, SNat.p 0, SNat.p 0, SNat.p 0],
    [SNat.m 13817257406415036, SNat.m 22757881447108416, SNat.m 3832414651679332, SNat.m 16057347955825396, SNat.m 7203566798109668, SNat.m 15166475686810846, SNat.m 648667796985443, SNat.m 370199061656937, SNat.m 467037055337657, SNat.m 124948648572964, SNat.p 348812582636003, SNat.p 111677344025296, SNat.p 214961589924470, SNat.p 0, SNat.p 0],
    [SNat.p 12430954760040134, SNat.p 851540759566892, SNat.m 291350200393337, SNat.m 1006920294574582, SNat.p 1353556311887709, SNat.p 1598468805588544, SNat.p 185936497643703, SNat.p 106268099562388, SNat.p 174171208551662, SNat.m 4812120552735, SNat.m 113525497943252, SNat.m 18002591599855, SNat.m 29193034684189, SNat.p 126591863536118, SNat.p 0],
    [SNat.p 1933202015894448, SNat.m 1423468949799870, SNat.p 1202176048144002, SNat.m 207660493878108, SNat.m 603410608975381, SNat.m 757062866308867, SNat.p 779640241326, SNat.p 7814177315508, SNat.p 5974952342010, SNat.m 1418565257955, SNat.m 2077158993083, SNat.m 1904405794517, SNat.p 1523912053212, SNat.p 1531363295085, SNat.p 114194292052033]
  ]
theorem certB_Q1_meta : checkMatMeta certB_Q1_n certB_Q1_W certB_Q1_R = true := by rfl
theorem certB_Q1_rows : checkRowsRange certB_Q1_S2 certB_Q1_DEN 0 certB_Q1_n certB_Q1_W certB_Q1_R = true := by rfl
def certB_Q1_term : Poly5 := polyScaleNat5 1 (gramToPoly5 certB_Q1_W certB_Q1_basis)

def certB_S0_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 1),
    ((0, 0, 0, 1, 0), SNat.m 3),
    ((0, 0, 1, 0, 0), SNat.m 61),
    ((0, 1, 0, 0, 0), SNat.p 9),
    ((1, 0, 0, 0, 0), SNat.m 1)
  ]
def certB_S0_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 24),
    ((0, 0, 0, 1, 0), SNat.p 66),
    ((0, 0, 1, 0, 0), SNat.m 40),
    ((0, 1, 0, 0, 0), SNat.m 217),
    ((1, 0, 0, 0, 0), SNat.p 289)
  ]
def certB_S0_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 117),
    ((0, 0, 0, 1, 0), SNat.p 355),
    ((0, 0, 1, 0, 0), SNat.m 30),
    ((0, 1, 0, 0, 0), SNat.m 108),
    ((1, 0, 0, 0, 0), SNat.m 157)
  ]
def certB_S0_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 127798),
    ((0, 0, 0, 1, 0), SNat.m 62095),
    ((0, 0, 1, 0, 0), SNat.m 5372),
    ((0, 1, 0, 0, 0), SNat.m 47352),
    ((1, 0, 0, 0, 0), SNat.m 11662)
  ]
def certB_Sg0_term : Poly5 := polyMul5 (sosScaled5 [(120, certB_S0_p0), (120, certB_S0_p1), (120, certB_S0_p2), (120, certB_S0_p3)]) certB_g0
def certB_S1_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 1),
    ((0, 0, 0, 1, 0), SNat.m 1),
    ((0, 0, 1, 0, 0), SNat.m 32),
    ((0, 1, 0, 0, 0), SNat.p 2),
    ((1, 0, 0, 0, 0), SNat.p 3)
  ]
def certB_S1_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 43),
    ((0, 0, 0, 1, 0), SNat.p 12),
    ((0, 0, 1, 0, 0), SNat.m 6),
    ((0, 1, 0, 0, 0), SNat.m 8),
    ((1, 0, 0, 0, 0), SNat.m 33)
  ]
def certB_S1_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 34),
    ((0, 0, 0, 1, 0), SNat.m 52),
    ((0, 0, 1, 0, 0), SNat.p 1),
    ((0, 1, 0, 0, 0), SNat.p 109),
    ((1, 0, 0, 0, 0), SNat.m 91)
  ]
def certB_S1_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 5464),
    ((0, 0, 0, 1, 0), SNat.m 11375),
    ((0, 0, 1, 0, 0), SNat.p 387),
    ((0, 1, 0, 0, 0), SNat.m 1062),
    ((1, 0, 0, 0, 0), SNat.p 3154)
  ]
def certB_Sg1_term : Poly5 := polyMul5 (sosScaled5 [(1200, certB_S1_p0), (4800, certB_S1_p1), (1200, certB_S1_p2), (1200, certB_S1_p3)]) certB_g1
def certB_S2_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 2),
    ((0, 0, 0, 1, 0), SNat.p 2),
    ((0, 0, 1, 0, 0), SNat.p 52),
    ((0, 1, 0, 0, 0), SNat.m 5),
    ((1, 0, 0, 0, 0), SNat.m 4)
  ]
def certB_S2_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 50),
    ((0, 0, 0, 1, 0), SNat.p 140),
    ((0, 0, 1, 0, 0), SNat.m 4),
    ((0, 1, 0, 0, 0), SNat.m 165),
    ((1, 0, 0, 0, 0), SNat.p 192)
  ]
def certB_S2_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 102),
    ((0, 0, 0, 1, 0), SNat.p 232),
    ((0, 0, 1, 0, 0), SNat.m 31),
    ((0, 1, 0, 0, 0), SNat.m 35),
    ((1, 0, 0, 0, 0), SNat.m 173)
  ]
def certB_S2_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 143188),
    ((0, 0, 0, 1, 0), SNat.m 63543),
    ((0, 0, 1, 0, 0), SNat.m 10060),
    ((0, 1, 0, 0, 0), SNat.m 76929),
    ((1, 0, 0, 0, 0), SNat.p 17008)
  ]
def certB_Sg2_term : Poly5 := polyMul5 (sosScaled5 [(120, certB_S2_p0), (120, certB_S2_p1), (120, certB_S2_p2), (120, certB_S2_p3)]) certB_g2
def certB_S3_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 1),
    ((0, 0, 0, 1, 0), SNat.m 1),
    ((0, 0, 1, 0, 0), SNat.m 34),
    ((0, 1, 0, 0, 0), SNat.p 3),
    ((1, 0, 0, 0, 0), SNat.p 2)
  ]
def certB_S3_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 83),
    ((0, 0, 0, 1, 0), SNat.p 23),
    ((0, 0, 1, 0, 0), SNat.m 8),
    ((0, 1, 0, 0, 0), SNat.m 22),
    ((1, 0, 0, 0, 0), SNat.m 56)
  ]
def certB_S3_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 28),
    ((0, 0, 0, 1, 0), SNat.m 38),
    ((0, 0, 1, 0, 0), SNat.p 3),
    ((0, 1, 0, 0, 0), SNat.p 105),
    ((1, 0, 0, 0, 0), SNat.m 99)
  ]
def certB_S3_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 61714),
    ((0, 0, 0, 1, 0), SNat.m 142736),
    ((0, 0, 1, 0, 0), SNat.p 4845),
    ((0, 1, 0, 0, 0), SNat.m 4051),
    ((1, 0, 0, 0, 0), SNat.p 32873)
  ]
def certB_Sg3_term : Poly5 := polyMul5 (sosScaled5 [(1200, certB_S3_p0), (1200, certB_S3_p1), (1200, certB_S3_p2), (1200, certB_S3_p3)]) certB_g3
def certB_S4_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 25),
    ((0, 0, 0, 1, 0), SNat.m 4),
    ((0, 0, 1, 0, 0), SNat.m 19),
    ((0, 1, 0, 0, 0), SNat.p 42),
    ((1, 0, 0, 0, 0), SNat.m 75)
  ]
def certB_S4_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 26382),
    ((0, 0, 0, 1, 0), SNat.m 69594),
    ((0, 0, 1, 0, 0), SNat.p 3117),
    ((0, 1, 0, 0, 0), SNat.p 2459),
    ((1, 0, 0, 0, 0), SNat.p 13091)
  ]
def certB_S4_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 127788),
    ((0, 0, 0, 1, 0), SNat.p 42901),
    ((0, 0, 1, 0, 0), SNat.m 38596),
    ((0, 1, 0, 0, 0), SNat.m 94486),
    ((1, 0, 0, 0, 0), SNat.m 2524)
  ]
def certB_S4_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 82790),
    ((0, 0, 0, 1, 0), SNat.m 29569),
    ((0, 0, 1, 0, 0), SNat.m 411213),
    ((0, 1, 0, 0, 0), SNat.p 39905),
    ((1, 0, 0, 0, 0), SNat.p 100072)
  ]
def certB_Sg4_term : Poly5 := polyMul5 (sosScaled5 [(4800, certB_S4_p0), (1200, certB_S4_p1), (1200, certB_S4_p2), (1200, certB_S4_p3)]) certB_g4
def certB_S5_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 1),
    ((0, 0, 0, 1, 0), SNat.p 1),
    ((0, 0, 1, 0, 0), SNat.p 36),
    ((0, 1, 0, 0, 0), SNat.m 3),
    ((1, 0, 0, 0, 0), SNat.m 3)
  ]
def certB_S5_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 113),
    ((0, 0, 0, 1, 0), SNat.m 52),
    ((0, 0, 1, 0, 0), SNat.p 15),
    ((0, 1, 0, 0, 0), SNat.p 59),
    ((1, 0, 0, 0, 0), SNat.p 48)
  ]
def certB_S5_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 21),
    ((0, 0, 0, 1, 0), SNat.p 48),
    ((0, 0, 1, 0, 0), SNat.p 1),
    ((0, 1, 0, 0, 0), SNat.m 80),
    ((1, 0, 0, 0, 0), SNat.p 101)
  ]
def certB_S5_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 796),
    ((0, 0, 0, 1, 0), SNat.p 1512),
    ((0, 0, 1, 0, 0), SNat.m 46),
    ((0, 1, 0, 0, 0), SNat.p 331),
    ((1, 0, 0, 0, 0), SNat.m 621)
  ]
def certB_Sg5_term : Poly5 := polyMul5 (sosScaled5 [(1200, certB_S5_p0), (1200, certB_S5_p1), (4800, certB_S5_p2), (1200, certB_S5_p3)]) certB_g5
def certB_S6_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 3),
    ((0, 0, 0, 1, 0), SNat.p 2),
    ((0, 0, 1, 0, 0), SNat.p 49),
    ((0, 1, 0, 0, 0), SNat.m 4),
    ((1, 0, 0, 0, 0), SNat.m 5)
  ]
def certB_S6_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 76),
    ((0, 0, 0, 1, 0), SNat.m 212),
    ((0, 0, 1, 0, 0), SNat.p 28),
    ((0, 1, 0, 0, 0), SNat.p 108),
    ((1, 0, 0, 0, 0), SNat.p 39)
  ]
def certB_S6_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 49986),
    ((0, 0, 0, 1, 0), SNat.m 28737),
    ((0, 0, 1, 0, 0), SNat.m 3270),
    ((0, 1, 0, 0, 0), SNat.m 21049),
    ((1, 0, 0, 0, 0), SNat.p 1688)
  ]
def certB_S6_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 85293),
    ((0, 0, 0, 1, 0), SNat.p 636),
    ((0, 0, 1, 0, 0), SNat.p 19277),
    ((0, 1, 0, 0, 0), SNat.m 180537),
    ((1, 0, 0, 0, 0), SNat.p 322569)
  ]
def certB_Sg6_term : Poly5 := polyMul5 (sosScaled5 [(1200, certB_S6_p0), (1200, certB_S6_p1), (1200, certB_S6_p2), (1200, certB_S6_p3)]) certB_g6
def certB_S7_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 47),
    ((0, 0, 0, 1, 0), SNat.m 6),
    ((0, 0, 1, 0, 0), SNat.p 9),
    ((0, 1, 0, 0, 0), SNat.p 19),
    ((1, 0, 0, 0, 0), SNat.p 18)
  ]
def certB_S7_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 10),
    ((0, 0, 0, 1, 0), SNat.m 4),
    ((0, 0, 1, 0, 0), SNat.p 107),
    ((0, 1, 0, 0, 0), SNat.p 23),
    ((1, 0, 0, 0, 0), SNat.m 54)
  ]
def certB_S7_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 23095),
    ((0, 0, 0, 1, 0), SNat.m 26914),
    ((0, 0, 1, 0, 0), SNat.p 77615),
    ((0, 1, 0, 0, 0), SNat.m 96845),
    ((1, 0, 0, 0, 0), SNat.p 117706)
  ]
def certB_S7_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 65669),
    ((0, 0, 0, 1, 0), SNat.p 283088),
    ((0, 0, 1, 0, 0), SNat.p 30533),
    ((0, 1, 0, 0, 0), SNat.m 76213),
    ((1, 0, 0, 0, 0), SNat.m 5225)
  ]
def certB_Sg7_term : Poly5 := polyMul5 (sosScaled5 [(1200, certB_S7_p0), (1200, certB_S7_p1), (1200, certB_S7_p2), (1200, certB_S7_p3)]) certB_g7
def certB_S8_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 2),
    ((0, 0, 0, 1, 0), SNat.p 2),
    ((0, 0, 1, 0, 0), SNat.p 126),
    ((0, 1, 0, 0, 0), SNat.m 16),
    ((1, 0, 0, 0, 0), SNat.p 1)
  ]
def certB_S8_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 61),
    ((0, 0, 0, 1, 0), SNat.p 234),
    ((0, 0, 1, 0, 0), SNat.p 59),
    ((0, 1, 0, 0, 0), SNat.p 445),
    ((1, 0, 0, 0, 0), SNat.m 705)
  ]
def certB_S8_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 2038),
    ((0, 0, 0, 1, 0), SNat.m 1613),
    ((0, 0, 1, 0, 0), SNat.p 2),
    ((0, 1, 0, 0, 0), SNat.m 84),
    ((1, 0, 0, 0, 0), SNat.m 764)
  ]
def certB_S8_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 105556),
    ((0, 0, 0, 1, 0), SNat.p 152698),
    ((0, 0, 1, 0, 0), SNat.m 17792),
    ((0, 1, 0, 0, 0), SNat.m 109600),
    ((1, 0, 0, 0, 0), SNat.m 28953)
  ]
def certB_Sg8_term : Poly5 := polyMul5 (sosScaled5 [(240, certB_S8_p0), (240, certB_S8_p1), (240, certB_S8_p2), (240, certB_S8_p3)]) certB_g8
def certB_S9_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 2),
    ((0, 0, 0, 1, 0), SNat.p 2),
    ((0, 0, 1, 0, 0), SNat.p 59),
    ((0, 1, 0, 0, 0), SNat.m 5),
    ((1, 0, 0, 0, 0), SNat.m 6)
  ]
def certB_S9_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 150),
    ((0, 0, 0, 1, 0), SNat.m 71),
    ((0, 0, 1, 0, 0), SNat.p 23),
    ((0, 1, 0, 0, 0), SNat.p 51),
    ((1, 0, 0, 0, 0), SNat.p 101)
  ]
def certB_S9_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 8),
    ((0, 0, 0, 1, 0), SNat.p 101),
    ((0, 0, 1, 0, 0), SNat.m 2),
    ((0, 1, 0, 0, 0), SNat.m 170),
    ((1, 0, 0, 0, 0), SNat.p 168)
  ]
def certB_S9_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 14261),
    ((0, 0, 0, 1, 0), SNat.m 22743),
    ((0, 0, 1, 0, 0), SNat.p 613),
    ((0, 1, 0, 0, 0), SNat.m 5273),
    ((1, 0, 0, 0, 0), SNat.p 7707)
  ]
def certB_Sg9_term : Poly5 := polyMul5 (sosScaled5 [(240, certB_S9_p0), (240, certB_S9_p1), (240, certB_S9_p2), (240, certB_S9_p3)]) certB_g9
def certB_S10_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 11),
    ((0, 0, 0, 0, 1), SNat.p 10),
    ((0, 0, 1, 0, 0), SNat.m 49),
    ((0, 1, 0, 0, 0), SNat.m 14)
  ]
def certB_S10_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 22),
    ((0, 0, 0, 0, 1), SNat.p 58),
    ((0, 0, 1, 0, 0), SNat.p 27),
    ((0, 1, 0, 0, 0), SNat.m 31),
    ((1, 0, 0, 0, 0), SNat.m 156)
  ]
def certB_S10_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 56248),
    ((0, 0, 0, 0, 1), SNat.p 33599),
    ((0, 0, 1, 0, 0), SNat.p 42376),
    ((0, 1, 0, 0, 0), SNat.m 163248),
    ((1, 0, 0, 0, 0), SNat.p 44720)
  ]
def certB_S10_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 464044),
    ((0, 0, 0, 0, 1), SNat.p 93943),
    ((0, 0, 1, 0, 0), SNat.p 141082),
    ((0, 1, 0, 0, 0), SNat.m 66438),
    ((1, 0, 0, 0, 0), SNat.p 136864)
  ]
def certB_Sg10_term : Poly5 := polyMul5 (sosScaled5 [(600, certB_S10_p0), (600, certB_S10_p1), (600, certB_S10_p2), (600, certB_S10_p3)]) certB_g10
def certB_S11_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 8),
    ((0, 0, 0, 0, 1), SNat.p 6),
    ((0, 0, 1, 0, 0), SNat.p 64),
    ((0, 1, 0, 0, 0), SNat.m 22),
    ((1, 0, 0, 0, 0), SNat.p 5)
  ]
def certB_S11_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 129),
    ((0, 0, 0, 0, 1), SNat.p 27),
    ((0, 0, 1, 0, 0), SNat.m 18),
    ((0, 1, 0, 0, 0), SNat.p 4),
    ((1, 0, 0, 0, 0), SNat.p 11)
  ]
def certB_S11_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 824),
    ((0, 0, 0, 0, 1), SNat.p 37920),
    ((0, 0, 1, 0, 0), SNat.m 10340),
    ((0, 1, 0, 0, 0), SNat.m 40173),
    ((1, 0, 0, 0, 0), SNat.m 84265)
  ]
def certB_S11_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 28121),
    ((0, 0, 0, 0, 1), SNat.m 45737),
    ((0, 0, 1, 0, 0), SNat.p 92703),
    ((0, 1, 0, 0, 0), SNat.p 235310),
    ((1, 0, 0, 0, 0), SNat.m 144415)
  ]
def certB_Sg11_term : Poly5 := polyMul5 (sosScaled5 [(600, certB_S11_p0), (600, certB_S11_p1), (600, certB_S11_p2), (600, certB_S11_p3)]) certB_g11
def certB_S12_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 71),
    ((0, 0, 0, 1, 0), SNat.p 3),
    ((0, 0, 1, 0, 0), SNat.p 76),
    ((0, 1, 0, 0, 0), SNat.m 5),
    ((1, 0, 0, 0, 0), SNat.m 3)
  ]
def certB_S12_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 33776),
    ((0, 0, 0, 1, 0), SNat.p 13881),
    ((0, 0, 1, 0, 0), SNat.p 32680),
    ((0, 1, 0, 0, 0), SNat.m 11694),
    ((1, 0, 0, 0, 0), SNat.p 55017)
  ]
def certB_S12_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 30542),
    ((0, 0, 0, 1, 0), SNat.m 226834),
    ((0, 0, 1, 0, 0), SNat.m 20062),
    ((0, 1, 0, 0, 0), SNat.m 51353),
    ((1, 0, 0, 0, 0), SNat.p 76983)
  ]
def certB_S12_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 140550),
    ((0, 0, 0, 1, 0), SNat.p 117691),
    ((0, 0, 1, 0, 0), SNat.m 146190),
    ((0, 1, 0, 0, 0), SNat.m 240898),
    ((1, 0, 0, 0, 0), SNat.p 92230)
  ]
def certB_S12_p4 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 451578),
    ((0, 0, 0, 1, 0), SNat.m 126092),
    ((0, 0, 1, 0, 0), SNat.p 349229),
    ((0, 1, 0, 0, 0), SNat.m 773317),
    ((1, 0, 0, 0, 0), SNat.m 617229)
  ]
def certB_Sg12_term : Poly5 := polyMul5 (sosScaled5 [(240, certB_S12_p0), (240, certB_S12_p1), (240, certB_S12_p2), (240, certB_S12_p3), (240, certB_S12_p4)]) certB_g12
def certB_S13_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 2495),
    ((0, 0, 0, 1, 0), SNat.p 10360),
    ((0, 0, 1, 0, 0), SNat.p 50503),
    ((0, 1, 0, 0, 0), SNat.m 6964),
    ((1, 0, 0, 0, 0), SNat.p 33236)
  ]
def certB_S13_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 38183),
    ((0, 0, 0, 1, 0), SNat.p 171610),
    ((0, 0, 1, 0, 0), SNat.p 64390),
    ((0, 1, 0, 0, 0), SNat.p 84151),
    ((1, 0, 0, 0, 0), SNat.m 136565)
  ]
def certB_S13_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 97848),
    ((0, 0, 0, 1, 0), SNat.p 207936),
    ((0, 0, 1, 0, 0), SNat.m 124346),
    ((0, 1, 0, 0, 0), SNat.m 107787),
    ((1, 0, 0, 0, 0), SNat.p 108891)
  ]
def certB_S13_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 358705),
    ((0, 0, 0, 1, 0), SNat.m 32697),
    ((0, 0, 1, 0, 0), SNat.p 39260),
    ((0, 1, 0, 0, 0), SNat.p 246723),
    ((1, 0, 0, 0, 0), SNat.p 29162)
  ]
def certB_S13_p4 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 527139),
    ((0, 0, 0, 1, 0), SNat.m 120331),
    ((0, 0, 1, 0, 0), SNat.p 345024),
    ((0, 1, 0, 0, 0), SNat.m 765431),
    ((1, 0, 0, 0, 0), SNat.m 607575)
  ]
def certB_Sg13_term : Poly5 := polyMul5 (sosScaled5 [(240, certB_S13_p0), (240, certB_S13_p1), (240, certB_S13_p2), (240, certB_S13_p3), (240, certB_S13_p4)]) certB_g13
def certB_S14_p0 : Poly5 := [
    ((0, 0, 0, 1, 0), SNat.p 1),
    ((0, 0, 1, 0, 0), SNat.p 31),
    ((0, 1, 0, 0, 0), SNat.m 5),
    ((1, 0, 0, 0, 0), SNat.p 1)
  ]
def certB_S14_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 142),
    ((0, 0, 0, 1, 0), SNat.m 229),
    ((0, 0, 1, 0, 0), SNat.p 22),
    ((0, 1, 0, 0, 0), SNat.p 91),
    ((1, 0, 0, 0, 0), SNat.p 131)
  ]
def certB_S14_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 65162),
    ((0, 0, 0, 1, 0), SNat.m 62657),
    ((0, 0, 1, 0, 0), SNat.p 7124),
    ((0, 1, 0, 0, 0), SNat.p 24448),
    ((1, 0, 0, 0, 0), SNat.m 56502)
  ]
def certB_S14_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 147416),
    ((0, 0, 0, 1, 0), SNat.p 71061),
    ((0, 0, 1, 0, 0), SNat.p 28740),
    ((0, 1, 0, 0, 0), SNat.p 182501),
    ((1, 0, 0, 0, 0), SNat.m 166223)
  ]
def certB_Sg14_term : Poly5 := polyMul5 (sosScaled5 [(120, certB_S14_p0), (120, certB_S14_p1), (120, certB_S14_p2), (120, certB_S14_p3)]) certB_g14
def certB_S15_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 2),
    ((0, 0, 0, 1, 0), SNat.p 1),
    ((0, 0, 1, 0, 0), SNat.p 28),
    ((0, 1, 0, 0, 0), SNat.m 3),
    ((1, 0, 0, 0, 0), SNat.m 2)
  ]
def certB_S15_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 71),
    ((0, 0, 0, 1, 0), SNat.p 12),
    ((0, 0, 1, 0, 0), SNat.p 9),
    ((0, 1, 0, 0, 0), SNat.m 66),
    ((1, 0, 0, 0, 0), SNat.p 146)
  ]
def certB_S15_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 22),
    ((0, 0, 0, 1, 0), SNat.m 763),
    ((0, 0, 1, 0, 0), SNat.p 55),
    ((0, 1, 0, 0, 0), SNat.p 188),
    ((1, 0, 0, 0, 0), SNat.p 156)
  ]
def certB_S15_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 195285),
    ((0, 0, 0, 1, 0), SNat.m 23381),
    ((0, 0, 1, 0, 0), SNat.m 25151),
    ((0, 1, 0, 0, 0), SNat.m 139632),
    ((1, 0, 0, 0, 0), SNat.p 36022)
  ]
def certB_Sg15_term : Poly5 := polyMul5 (sosScaled5 [(120, certB_S15_p0), (120, certB_S15_p1), (120, certB_S15_p2), (120, certB_S15_p3)]) certB_g15
def certB_S16_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 21),
    ((0, 0, 0, 1, 0), SNat.m 2),
    ((0, 0, 1, 0, 0), SNat.m 8),
    ((0, 1, 0, 0, 0), SNat.p 26),
    ((1, 0, 0, 0, 0), SNat.m 52)
  ]
def certB_S16_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 274),
    ((0, 0, 0, 1, 0), SNat.m 85),
    ((0, 0, 1, 0, 0), SNat.m 135),
    ((0, 1, 0, 0, 0), SNat.m 165),
    ((1, 0, 0, 0, 0), SNat.p 54)
  ]
def certB_S16_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 11928),
    ((0, 0, 0, 1, 0), SNat.p 179459),
    ((0, 0, 1, 0, 0), SNat.m 25816),
    ((0, 1, 0, 0, 0), SNat.m 60275),
    ((1, 0, 0, 0, 0), SNat.m 27852)
  ]
def certB_S16_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 330644),
    ((0, 0, 0, 1, 0), SNat.m 10929),
    ((0, 0, 1, 0, 0), SNat.m 904687),
    ((0, 1, 0, 0, 0), SNat.p 234463),
    ((1, 0, 0, 0, 0), SNat.p 119135)
  ]
def certB_Sg16_term : Poly5 := polyMul5 (sosScaled5 [(4800, certB_S16_p0), (1200, certB_S16_p1), (1200, certB_S16_p2), (1200, certB_S16_p3)]) certB_g16
def certB_S17_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 2),
    ((0, 0, 0, 1, 0), SNat.p 1),
    ((0, 0, 1, 0, 0), SNat.m 117),
    ((0, 1, 0, 0, 0), SNat.p 14),
    ((1, 0, 0, 0, 0), SNat.m 4)
  ]
def certB_S17_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 393),
    ((0, 0, 0, 1, 0), SNat.p 335),
    ((0, 0, 1, 0, 0), SNat.p 17),
    ((0, 1, 0, 0, 0), SNat.p 154),
    ((1, 0, 0, 0, 0), SNat.m 60)
  ]
def certB_S17_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 51531),
    ((0, 0, 0, 1, 0), SNat.p 5075),
    ((0, 0, 1, 0, 0), SNat.p 13798),
    ((0, 1, 0, 0, 0), SNat.p 64501),
    ((1, 0, 0, 0, 0), SNat.m 140070)
  ]
def certB_S17_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 161296),
    ((0, 0, 0, 1, 0), SNat.m 277585),
    ((0, 0, 1, 0, 0), SNat.p 19525),
    ((0, 1, 0, 0, 0), SNat.p 200846),
    ((1, 0, 0, 0, 0), SNat.p 25013)
  ]
def certB_Sg17_term : Poly5 := polyMul5 (sosScaled5 [(48, certB_S17_p0), (48, certB_S17_p1), (48, certB_S17_p2), (48, certB_S17_p3)]) certB_g17
def certB_S18_p0 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 103),
    ((0, 0, 0, 0, 1), SNat.p 40),
    ((0, 0, 1, 0, 0), SNat.p 63),
    ((0, 1, 0, 0, 0), SNat.m 78),
    ((1, 0, 0, 0, 0), SNat.p 42)
  ]
def certB_S18_p1 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 7995),
    ((0, 0, 0, 0, 1), SNat.m 19285),
    ((0, 0, 1, 0, 0), SNat.m 67438),
    ((0, 1, 0, 0, 0), SNat.m 20144),
    ((1, 0, 0, 0, 0), SNat.p 102215)
  ]
def certB_S18_p2 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 18686),
    ((0, 0, 0, 0, 1), SNat.p 67388),
    ((0, 0, 1, 0, 0), SNat.m 106981),
    ((0, 1, 0, 0, 0), SNat.m 121133),
    ((1, 0, 0, 0, 0), SNat.m 83203)
  ]
def certB_S18_p3 : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 386140),
    ((0, 0, 0, 0, 1), SNat.p 31893),
    ((0, 0, 1, 0, 0), SNat.m 268702),
    ((0, 1, 0, 0, 0), SNat.p 257517),
    ((1, 0, 0, 0, 0), SNat.m 90310)
  ]
def certB_Sg18_term : Poly5 := polyMul5 (sosScaled5 [(300, certB_S18_p0), (300, certB_S18_p1), (300, certB_S18_p2), (300, certB_S18_p3)]) certB_g18
def certB_L0_poly : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.m 519642),
    ((0, 0, 0, 1, 0), SNat.m 285535),
    ((0, 0, 0, 2, 0), SNat.m 148492),
    ((0, 0, 1, 0, 0), SNat.m 679356),
    ((0, 0, 1, 1, 0), SNat.p 194623),
    ((0, 0, 2, 0, 0), SNat.m 437863),
    ((0, 1, 0, 0, 0), SNat.m 909655),
    ((0, 1, 0, 1, 0), SNat.m 346928),
    ((0, 1, 1, 0, 0), SNat.p 259914),
    ((0, 2, 0, 0, 0), SNat.m 1045808),
    ((1, 0, 0, 0, 0), SNat.m 427608),
    ((1, 0, 0, 1, 0), SNat.m 260573),
    ((1, 0, 1, 0, 0), SNat.p 120511),
    ((1, 1, 0, 0, 0), SNat.m 848312),
    ((2, 0, 0, 0, 0), SNat.m 288528)
  ]
def certB_Lh0_term : Poly5 := polyScaleNat5 300000000 (polyMul5 certB_L0_poly certB_h0)
def certB_L1_poly : Poly5 := [
    ((0, 0, 0, 0, 0), SNat.p 3943719),
    ((0, 0, 0, 0, 1), SNat.p 1101099),
    ((0, 0, 0, 0, 2), SNat.m 117628),
    ((0, 0, 1, 0, 0), SNat.m 1173518),
    ((0, 0, 1, 0, 1), SNat.m 114633),
    ((0, 0, 2, 0, 0), SNat.p 601770),
    ((0, 1, 0, 0, 0), SNat.p 1363568),
    ((0, 1, 0, 0, 1), SNat.m 88351),
    ((0, 1, 1, 0, 0), SNat.m 611045),
    ((0, 2, 0, 0, 0), SNat.p 242608),
    ((1, 0, 0, 0, 0), SNat.p 49323),
    ((1, 0, 0, 0, 1), SNat.m 68663),
    ((1, 0, 1, 0, 0), SNat.m 446189),
    ((1, 1, 0, 0, 0), SNat.p 307686),
    ((2, 0, 0, 0, 0), SNat.p 147997)
  ]
def certB_Lh1_term : Poly5 := polyScaleNat5 30000000 (polyMul5 certB_L1_poly certB_h1)

def certB_rhs_list : List Poly5 := [certB_Q0_term, certB_Q1_term, certB_Sg0_term, certB_Sg1_term, certB_Sg2_term, certB_Sg3_term, certB_Sg4_term, certB_Sg5_term, certB_Sg6_term, certB_Sg7_term, certB_Sg8_term, certB_Sg9_term, certB_Sg10_term, certB_Sg11_term, certB_Sg12_term, certB_Sg13_term, certB_Sg14_term, certB_Sg15_term, certB_Sg16_term, certB_Sg17_term, certB_Sg18_term, certB_Lh0_term, certB_Lh1_term]
def certB_rhs_scaled : Poly5 := polySum5 certB_rhs_list

theorem certB_poly_eq : polyEq5 certB_lhs_scaled certB_rhs_scaled = true := by rfl

end DK11SOS

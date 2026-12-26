import LogicUnity.CrossRepo.RoadFootCert
/-!
# The order of the ranks for `Loop_PodelskiRybalchenkoVMCAI04_Ex2.py`

Written by `foothills/Q/proveorder.py --lean`. Elements: 1 natural number(s). `step_iff` says what the steps are, `main` that all runs end and that
the automaton `L` (18 states) reads "rank x ≤ rank y".
The data below need not be trusted or read: `RoadFootCert.cert` turns finite checks, evaluated by the kernel, into the proof.
-/
namespace LogicUnity.CrossRepo.Loop_PodelskiRybalchenkoVMCAI04_Ex2
open Ordinal LogicUnity.CrossRepo.RoadFootCert
set_option maxRecDepth 100000

def phi : Fm := (.and (.le [-1, 0] (-1)) (.or (.eq [2, 1] (13)) (.and (.le [-2, 0] (-14)) (.eq [0, 1] (0)))))
def LD : ℕ := 0x745d173a107460f739ce745cd73a0c7398c7458f8420c6418c63d8f841ce63dcd62d285a9074a0c641cc520c41
def RD : ℕ := 0x6c6c666b66b66c696b6ab66666666969a6866965686765654321
def SD : ℕ := 0x962589625894af79625696253962f19625394a52962f194af096253c66cfc66cfc4ad294e539d6cf94ef19d6cfb4ad29d6349ca307b96a6b1075a92641cc520c41
def WD : ℕ := 0x2527461083dce7360c6318f8318c63dce7352841cc631441
def L : Aut := ⟨18, look LD 5 4, Nat.testBit 0x7b77⟩
def A : Aut := ⟨13, look RD 4 4, Nat.testBit 6144⟩
def lkF : List Fm := [(.and (.le [-1, 0] (-1)) (.or (.eq [2, 1] (13)) (.and (.le [-2, 0] (-14)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-7)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (-1)) (.or (.eq [2, 1] (6)) (.and (.le [-2, 0] (-7)) .ff))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-6)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (5)) (.and (.le [-2, 0] (-6)) .ff))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-4)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-4)) .ff))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-3)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-3)) .ff))), (.and (.le [-1, 0] (-1)) (.or (.eq [2, 1] (3)) (.and (.le [-2, 0] (-4)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (2)) (.and (.le [-2, 0] (-3)) .ff))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-2)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-2)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (1)) (.and (.le [-2, 0] (-2)) .ff))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-2)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-2)) .ff))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-1)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-1)) .ff))), (.and (.le [-1, 0] (-1)) (.or (.eq [2, 1] (1)) (.and (.le [-2, 0] (-2)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (0)) (.and (.le [-2, 0] (-1)) .ff))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (0)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (0)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (-1)) (.and (.le [-2, 0] (0)) .ff))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-1)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-1)) .ff))), (.and (.le [-1, 0] (-1)) (.or (.eq [2, 1] (0)) (.and (.le [-2, 0] (-1)) .ff))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (1)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (1)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (-2)) (.and (.le [-2, 0] (1)) .ff)))]
def lk : Link := ⟨29, look 0xdf2b6deeb5deab4adb19ad718ad317e6ed5deeb5deab4ada33b5738ad631ad230ad718ad317b5671ad631ad2308cd8d9c64f8c58c8c18b8c5ef8c1ee6b14862d07428c941cc520c41 5 4, fun i => lkF.getD (look 0x1c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000 16 1 i 0) .ff, fun i => look 0x60006000c00060006000900060006000c000b00060006000900060009000a0006000900080007000600050006000500040003000200010000 16 1 i 0⟩
def t1 : T := (.n (.n (.n (.n (.n .l 0 0 .l) 257 0 (.n .l 515 0 .l)) 770 0 (.n (.n .l 1028 0 .l) 1285 0 .l)) 1543 0 (.n (.n (.n .l 1546 0 .l) 1798 0 .l) 2056 0 (.n (.n .l 2315 0 .l) 2566 0 .l))) 2825 0 (.n (.n (.n (.n .l 3084 0 .l) 3088 0 .l) 3341 0 (.n (.n .l 3598 0 .l) 3599 0 .l)) 3600 0 (.n (.n (.n .l 3601 0 .l) 3854 0 .l) 4108 0 (.n (.n .l 4110 0 .l) 4366 0 .l))))
def t2 : T := (.n (.n (.n (.n (.n (.n .l 0 0 .l) 65793 0 (.n .l 66050 0 .l)) 131841 0 (.n (.n .l 132098 0 .l) 196867 0 (.n .l 197124 0 .l))) 262915 0 (.n (.n (.n .l 263172 0 .l) 328965 0 (.n .l 329222 0 .l)) 395013 0 (.n (.n .l 395270 0 .l) 395526 0 .l))) 395781 0 (.n (.n (.n (.n .l 396038 0 .l) 396294 0 (.n .l 460039 0 .l)) 460296 0 (.n (.n .l 460297 0 .l) 526087 0 (.n .l 526344 0 .l))) 526601 0 (.n (.n (.n .l 592391 0 .l) 592648 0 (.n .l 592905 0 .l)) 656650 0 (.n (.n .l 656907 0 .l) 656908 0 .l)))) 722698 0 (.n (.n (.n (.n (.n .l 722955 0 .l) 723212 0 (.n .l 789002 0 .l)) 789259 0 (.n (.n .l 789516 0 .l) 790287 0 (.n .l 790540 0 .l))) 790544 0 (.n (.n (.n .l 855309 0 .l) 855566 0 (.n .l 920590 0 .l)) 921102 0 (.n (.n .l 921357 0 .l) 921361 0 .l))) 921614 0 (.n (.n (.n (.n .l 921869 0 .l) 921873 0 (.n .l 986383 0 .l)) 986636 0 (.n (.n .l 986640 0 .l) 1051660 0 (.n .l 1051664 0 .l))) 1052172 0 (.n (.n (.n .l 1052176 0 .l) 1052431 0 (.n .l 1052688 0 .l)) 1052943 0 (.n (.n .l 1117457 0 .l) 1117710 0 .l)))))
def t3 : T := (.n (.n (.n (.n (.n .l 0 0 .l) 257 0 .l) 514 0 (.n (.n .l 771 0 .l) 1028 0 .l)) 1285 0 (.n (.n (.n .l 1287 0 .l) 1542 0 .l) 1544 0 (.n (.n .l 1545 0 .l) 1547 0 .l))) 1548 0 (.n (.n (.n (.n .l 1550 0 .l) 1552 0 .l) 1798 0 (.n (.n .l 2056 0 .l) 2057 0 .l)) 2314 0 (.n (.n (.n .l 2317 0 .l) 2319 0 .l) 2572 0 (.n (.n .l 2832 0 .l) 3089 0 .l))))
def t4 : T := (.n (.n (.n (.n (.n (.n (.n .l 0 0 .l) 4608 3 .l) 65793 0 (.n .l 66051 0 .l)) 66305 2 (.n (.n .l 70145 3 .l) 70147 3 (.n .l 262402 0 .l))) 262660 0 (.n (.n (.n (.n .l 263172 1 .l) 266754 3 .l) 266756 3 (.n .l 328965 0 .l)) 329223 0 (.n (.n .l 329226 0 .l) 329477 2 (.n .l 329735 2 .l)))) 330245 2 (.n (.n (.n (.n (.n .l 332293 3 .l) 332295 3 .l) 332298 3 (.n .l 525574 0 .l)) 525832 0 (.n (.n .l 525835 0 .l) 526086 1 (.n .l 526344 1 .l))) 526603 1 (.n (.n (.n (.n .l 527112 1 .l) 528902 3 .l) 528904 3 (.n .l 528907 2 .l)) 787718 0 (.n (.n .l 787977 0 .l) 787980 0 (.n .l 788489 1 .l))))) 788748 1 (.n (.n (.n (.n (.n (.n .l 789516 1 .l) 789520 1 .l) 789774 0 (.n .l 790028 0 .l)) 790030 0 (.n (.n .l 790032 0 .l) 790286 1 (.n .l 790540 2 .l))) 790542 1 (.n (.n (.n (.n .l 791046 3 .l) 791049 3 .l) 791052 2 (.n .l 791054 1 .l)) 791056 3 (.n (.n .l 855055 2 .l) 855309 0 (.n .l 855567 0 .l)))) 855569 0 (.n (.n (.n (.n (.n .l 855821 2 .l) 856081 2 .l) 856333 1 (.n .l 856589 2 .l)) 856591 3 (.n (.n .l 856593 2 .l) 920592 1 (.n .l 920846 0 .l))) 921102 0 (.n (.n (.n .l 921104 0 .l) 921358 1 (.n .l 921614 1 .l)) 921616 2 (.n (.n .l 921870 1 .l) 922126 1 (.n .l 922128 2 .l))))))
def sets : List (List ℕ) := [[0], [257, 514], [769, 1026], [516], [1028], [1285, 1798], [1285, 2054], [1800], [2056], [2309, 2566], [2057], [2569], [1803], [2059], [2060], [2572], [2317], [2317, 2830], [], [2832], [2317, 2574], [2576], [2828], [3085], [2830], [2574]]
def labs : List ℕ := [0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 8, 11, 6, 9, 9, 12, 13, 15, 14, 12, 15, 12, 16, 17, 16, 16]
def S : Sub := ⟨26, look SD 5 4, fun i => labs.getD i 0, fun i => sets.getD i [], 3⟩

theorem c1 : L.ok (2 ^ 1 * 2 ^ 1) = true := by decide +kernel
theorem c2 : A.ok (2 ^ 1 * 2 ^ 1) = true := by decide +kernel
theorem c3 : ckLink 1 A phi lk = true := by decide +kernel
theorem c4 : ckTotal (2 ^ 1) L t1 = true := by decide +kernel
theorem c5 : ckTrans (2 ^ 1) L t2 = true := by decide +kernel
theorem c6 : ckDown (2 ^ 1) L A t3 = true := by decide +kernel
theorem c7 : ckAll (2 ^ 1) L A S = true := by decide +kernel
theorem c8 : ckWf (2 ^ 1) L (look WD 5 2) t4 = true := by decide +kernel

/-- x steps to y -/
theorem step_iff (x y : Fin 1 → ℕ) : Step phi y x ↔ (1 ≤ x 0 ∧ (2 * x 0 + y 0 = 13 ∨ (14 ≤ 2 * x 0 ∧ y 0 = 0))) := by
  simp [Step, phi, Fm.eval, dot, jn]; omega

theorem main : ∃ _ : IsWellFounded (Fin 1 → ℕ) (Step phi), ∀ x y : Fin 1 → ℕ, RankLe L x y ↔ IsWellFounded.rank (Step phi) x ≤ IsWellFounded.rank (Step phi) y :=
  cert c1 c2 c3 c4 c5 c6 c7 c8

#print axioms main
end LogicUnity.CrossRepo.Loop_PodelskiRybalchenkoVMCAI04_Ex2

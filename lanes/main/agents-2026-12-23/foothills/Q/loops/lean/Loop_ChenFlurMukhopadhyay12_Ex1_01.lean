import LogicUnity.CrossRepo.RoadFootCert
/-!
# The order of the ranks for `Loop_ChenFlurMukhopadhyay12_Ex1_01.py`

Written by `foothills/Q/proveorder.py --lean`. Elements: 1 natural number(s). `step_iff` says what the steps are, `main` that all runs end and that
the automaton `L` (15 states) reads "rank x ≤ rank y".
The data below need not be trusted or read: `RoadFootCert.cert` turns finite checks, evaluated by the kernel, into the proof.
-/
namespace LogicUnity.CrossRepo.Loop_ChenFlurMukhopadhyay12_Ex1_01
open Ordinal LogicUnity.CrossRepo.RoadFootCert
set_option maxRecDepth 100000

def phi : Fm := (.and (.le [-1, 0] (-1)) (.or (.eq [2, 1] (10)) (.and (.le [-2, 0] (-11)) (.eq [0, 1] (0)))))
def LD : ℕ := 0xdededddddedcddbbdebab8ddddb8de8abbdd8adc8b88ba87889687654321
def RD : ℕ := 0x2b2b222a2ba62b2922a22b262a2226262928222276542321
def SD : ℕ := 0x9de779deb29de779de769ceb59de749ce739deb29ceb19de749e6709de74bce939de769e6709dab29c2b89de74bced39d2b2a4e5183d8b7350762d4941cc520c41
def WD : ℕ := 0xffdedddcbbbaddb88adddc8887966521
def L : Aut := ⟨15, look LD 4 4, Nat.testBit 0x3377⟩
def A : Aut := ⟨12, look RD 4 4, Nat.testBit 3072⟩
def lkF : List Fm := [(.and (.le [-1, 0] (-1)) (.or (.eq [2, 1] (10)) (.and (.le [-2, 0] (-11)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (-1)) (.or (.eq [2, 1] (5)) (.and (.le [-2, 0] (-6)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-6)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (4)) (.and (.le [-2, 0] (-5)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-5)) .ff))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-3)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (-1)) (.or (.eq [2, 1] (2)) (.and (.le [-2, 0] (-3)) .ff))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-2)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (1)) (.and (.le [-2, 0] (-2)) .ff))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-3)) .ff))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-2)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (2)) (.and (.le [-2, 0] (-3)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-3)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (1)) (.and (.le [-2, 0] (-2)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-2)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-2)) .ff))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-1)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (-1)) .ff))), (.and (.le [-1, 0] (-1)) (.or (.eq [2, 1] (1)) (.and (.le [-2, 0] (-2)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (0)) (.and (.le [-2, 0] (-1)) .ff))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (0)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (0)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (-1)) (.and (.le [-2, 0] (0)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (0)) (.and (.le [-2, 0] (-1)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-1)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (-1)) (.or .ff (.and (.le [-2, 0] (-1)) .ff))), (.and (.le [-1, 0] (-1)) (.or (.eq [2, 1] (0)) (.and (.le [-2, 0] (-1)) .ff))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (1)) (.eq [0, 1] (0))))), (.and (.le [-1, 0] (0)) (.or .ff (.and (.le [-2, 0] (1)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (-2)) (.and (.le [-2, 0] (1)) .ff))), (.and (.le [-1, 0] (0)) (.or (.eq [2, 1] (-1)) (.and (.le [-2, 0] (0)) (.eq [0, 1] (0)))))]
def lk : Link := ⟨31, look 0xeeed4e76b6e72b5e6eb4adb3aad739ad338afa37ef2d5e72b5e6eb4ada33b5759ad631ad230ad739ad338b52708c54a8dd4dad6318c5efb5671ad2308cdf28c1ee5298c5358b5292941cc520c41 5 4, fun i => lkF.getD (look 0x1e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000 16 1 i 0) .ff, fun i => look 0xb00020002000b000200020006000b00020002000b000a0002000200060002000600090002000800020002000700060005000400020003000200010000 16 1 i 0⟩
def t1 : T := (.n (.n (.n (.n (.n .l 0 0 .l) 257 0 .l) 515 0 (.n (.n .l 770 0 .l) 1028 0 .l)) 1285 0 (.n (.n (.n .l 1543 0 .l) 1798 0 .l) 2056 0 (.n .l 2059 0 .l))) 2314 0 (.n (.n (.n (.n .l 2569 0 .l) 2573 0 .l) 2824 0 (.n (.n .l 2829 0 .l) 3084 0 .l)) 3338 0 (.n (.n (.n .l 3339 0 .l) 3341 0 .l) 3342 0 (.n .l 3597 0 .l))))
def t2 : T := (.n (.n (.n (.n (.n (.n .l 0 0 .l) 65793 0 (.n .l 66050 0 .l)) 131841 0 (.n (.n .l 132098 0 .l) 196867 0 .l)) 197124 0 (.n (.n (.n .l 262915 0 .l) 263172 0 (.n .l 328965 0 .l)) 329222 0 (.n (.n .l 329993 0 .l) 395013 0 .l))) 395270 0 (.n (.n (.n (.n .l 395273 0 .l) 460039 0 (.n .l 460296 0 .l)) 461064 0 (.n (.n .l 526087 0 .l) 526344 0 .l)) 526855 0 (.n (.n (.n .l 526858 0 .l) 527112 0 .l) 527115 0 (.n (.n .l 591881 0 .l) 592389 0 .l)))) 592646 0 (.n (.n (.n (.n (.n .l 656650 0 .l) 656907 0 (.n .l 657672 0 .l)) 658442 0 (.n (.n .l 658696 0 .l) 658699 0 .l)) 722698 0 (.n (.n (.n .l 722952 0 .l) 722955 0 .l) 723466 0 (.n (.n .l 723723 0 .l) 724232 0 .l))) 724235 0 (.n (.n (.n (.n .l 724490 0 .l) 789516 0 (.n .l 789773 0 .l)) 854029 0 (.n (.n .l 854540 0 .l) 854542 0 .l)) 854797 0 (.n (.n (.n .l 855309 0 .l) 855564 0 .l) 855566 0 (.n (.n .l 920590 0 .l) 920845 0 .l)))))
def t3 : T := (.n (.n (.n (.n (.n .l 0 0 .l) 257 0 .l) 514 0 (.n (.n .l 516 0 .l) 518 0 .l)) 520 0 (.n (.n (.n .l 521 0 .l) 523 0 .l) 525 0 (.n .l 771 0 .l))) 1029 0 (.n (.n (.n (.n .l 1286 0 .l) 1543 0 .l) 1546 0 (.n .l 1548 0 .l)) 1800 0 (.n (.n (.n .l 2055 0 .l) 2314 0 .l) 2571 0 (.n .l 2830 0 .l))))
def t4 : T := (.n (.n (.n (.n (.n (.n .l 0 0 .l) 3840 4 (.n .l 65793 0 .l)) 66051 0 (.n (.n .l 66305 2 .l) 69377 3 (.n .l 69379 4 .l))) 262402 0 (.n (.n (.n .l 262660 0 .l) 263172 1 (.n .l 265986 3 .l)) 265988 3 (.n (.n .l 328965 0 .l) 329223 0 (.n .l 329477 2 .l)))) 329735 2 (.n (.n (.n (.n .l 329994 0 .l) 330245 3 (.n .l 331525 3 .l)) 331527 3 (.n (.n .l 331530 4 .l) 525574 0 (.n .l 525577 0 .l))) 525832 0 (.n (.n (.n .l 526086 1 .l) 526344 1 (.n .l 526347 1 .l)) 526600 0 (.n (.n .l 526603 0 .l) 526861 1 (.n .l 527112 2 .l))))) 527117 1 (.n (.n (.n (.n (.n .l 527373 0 .l) 527624 0 (.n .l 527627 0 .l)) 527629 0 (.n (.n .l 528134 3 .l) 528136 2 (.n .l 528137 2 .l))) 528139 3 (.n (.n (.n .l 528141 1 .l) 788490 2 (.n .l 789004 2 .l)) 789258 3 (.n (.n .l 789262 2 .l) 789516 0 (.n .l 789770 0 .l)))) 789774 0 (.n (.n (.n (.n .l 790028 1 .l) 790282 3 (.n .l 790284 2 .l)) 790286 2 (.n (.n .l 854027 1 .l) 854541 1 (.n .l 854795 2 .l))) 854797 1 (.n (.n (.n .l 855053 0 .l) 855307 0 (.n .l 855309 0 .l)) 855565 1 (.n (.n .l 855819 2 .l) 855821 1 .l)))))
def sets : List (List ℕ) := [[0], [257], [769], [259], [771], [1029, 1286], [1541, 1798], [1288], [1800], [2053], [2309], [2055], [2311], [1291], [1803], [2058], [2314], [1548], [1548, 2573], [], [2571], [2828], [2568], [2573], [2316], [2318]]
def labs : List ℕ := [0, 1, 3, 2, 4, 5, 7, 6, 8, 7, 10, 8, 11, 9, 8, 8, 8, 12, 10, 13, 8, 14, 11, 11, 10, 11]
def S : Sub := ⟨26, look SD 5 4, fun i => labs.getD i 0, fun i => sets.getD i [], 3⟩

theorem c1 : L.ok (2 ^ 1 * 2 ^ 1) = true := by decide +kernel
theorem c2 : A.ok (2 ^ 1 * 2 ^ 1) = true := by decide +kernel
theorem c3 : ckLink 1 A phi lk = true := by decide +kernel
theorem c4 : ckTotal (2 ^ 1) L t1 = true := by decide +kernel
theorem c5 : ckTrans (2 ^ 1) L t2 = true := by decide +kernel
theorem c6 : ckDown (2 ^ 1) L A t3 = true := by decide +kernel
theorem c7 : ckAll (2 ^ 1) L A S = true := by decide +kernel
theorem c8 : ckWf (2 ^ 1) L (look WD 4 2) t4 = true := by decide +kernel

/-- x steps to y -/
theorem step_iff (x y : Fin 1 → ℕ) : Step phi y x ↔ (1 ≤ x 0 ∧ (2 * x 0 + y 0 = 10 ∨ (11 ≤ 2 * x 0 ∧ y 0 = 0))) := by
  simp [Step, phi, Fm.eval, dot, jn]; omega

theorem main : ∃ _ : IsWellFounded (Fin 1 → ℕ) (Step phi), ∀ x y : Fin 1 → ℕ, RankLe L x y ↔ IsWellFounded.rank (Step phi) x ≤ IsWellFounded.rank (Step phi) y :=
  cert c1 c2 c3 c4 c5 c6 c7 c8

#print axioms main
end LogicUnity.CrossRepo.Loop_ChenFlurMukhopadhyay12_Ex1_01

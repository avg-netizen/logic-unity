import LogicUnity.CrossRepo.RoadFootCert
/-!
# The order of the ranks for `Loop_ChenFlurMukhopadhyay12_Ex1_05.py`

Written by `foothills/Q/proveorder.py --lean`. Elements: 2 natural number(s). `step_iff` says what the steps are, `main` that all runs end and that
the automaton `L` (17 states) reads "rank x ≤ rank y".
The data below need not be trusted or read: `RoadFootCert.cert` turns finite checks, evaluated by the kernel, into the proof.
-/
namespace LogicUnity.CrossRepo.Loop_ChenFlurMukhopadhyay12_Ex1_05
open Ordinal LogicUnity.CrossRepo.RoadFootCert
set_option maxRecDepth 100000

def phi : Fm := (.and (.and (.le [-1, 0, 0, 0] (-1)) (.le [2, -1, 0, 0] (0))) (.eq [-1, 0, 0, 1] (0)))
def LD : ℕ := 0x188c541db0188c541db07b9ee30cc37b9ee30cc3525ee188c5525ee188c5314c56a1a8314c56a1a8188624310c188624310c188624310c525491ac6b525ee1acc3525ee1acc352549188625254918862188c5431a8188c5431a81886241d071886241d07314c56a1a87b9ee30cc3188c541db0525ee188c5314c520481314c520481188c5431a8525ee1acc31886241d075254918862188c508081188c50808118862080201886208020
def RD : ℕ := 0x90925290925248925b48925b48925b909252249249249249489240489240
def SD : ℕ := 0x19c676519419c676519419c676519453d4f44d1319c676499219c676499230cc38b22c30cc38b22c19cc364a3019cc364a3053d4f41d0753d4f41d07729ca68da3729ca68da330cc38b22c729ca6a1a819cc36522c19cc36522c1886262d8b1886262d8b53dca41da353dca41da35254940902525494090219cc36522c53dca44da819c676499253d4f41d0730cc38c230729ca68da319c670942519c670942530cc32048130cc32048119cc364a3053dca41da31886262d8b525494090219cc30948119cc30948118862080201886208020
def WD : ℕ := 0x8c63141db030cc3188c56a1a84310c1ac6b1acc318862431a841d0730cc3188c5204811acc3188620808108020
def L : Aut := ⟨17, look LD 5 16, Nat.testBit 0xde7f⟩
def A : Aut := ⟨5, look RD 3 16, Nat.testBit 8⟩
def lkF : List Fm := [(.and (.and (.le [-1, 0, 0, 0] (-1)) (.le [2, -1, 0, 0] (0))) (.eq [-1, 0, 0, 1] (0))), (.and (.and (.le [-1, 0, 0, 0] (-1)) (.le [2, -1, 0, 0] (0))) .ff), (.and (.and (.le [-1, 0, 0, 0] (0)) (.le [2, -1, 0, 0] (-1))) .ff), (.and (.and (.le [-1, 0, 0, 0] (0)) (.le [2, -1, 0, 0] (-1))) (.eq [-1, 0, 0, 1] (0))), (.and (.and (.le [-1, 0, 0, 0] (0)) (.le [2, -1, 0, 0] (-2))) .ff), (.and (.and (.le [-1, 0, 0, 0] (0)) (.le [2, -1, 0, 0] (0))) .ff), (.and (.and (.le [-1, 0, 0, 0] (0)) (.le [2, -1, 0, 0] (-2))) (.eq [-1, 0, 0, 1] (0))), (.and (.and (.le [-1, 0, 0, 0] (0)) (.le [2, -1, 0, 0] (0))) (.eq [-1, 0, 0, 1] (0)))]
def lk : Link := ⟨8, look 0x6d2b7f6d2b7fda449bda449b492b6d492b6d9244929244926d2b7fda449b492b6d9244924922494922496d22406d2240 3 16, fun i => lkF.getD (look 0x70006000500040003000200010000 16 1 i 0) .ff, fun i => look 0x30004000100010002000100010000 16 1 i 0⟩
def t1 : T := (.n (.n (.n (.n (.n .l 0 0 .l) 7 0 (.n .l 258 0 .l)) 513 0 (.n (.n .l 520 0 .l) 771 0 .l)) 773 0 (.n (.n (.n .l 1033 0 .l) 1283 0 (.n .l 1546 0 .l)) 1550 0 (.n (.n .l 1792 0 .l) 1804 0 .l))) 2050 0 (.n (.n (.n (.n .l 2059 0 .l) 2308 0 (.n .l 2317 0 .l)) 2566 0 (.n (.n .l 2824 0 .l) 2832 0 .l)) 3079 0 (.n (.n (.n .l 3084 0 .l) 3337 0 .l) 3590 0 (.n (.n .l 3855 0 .l) 4107 0 .l))))
def t2 : T := (.n (.n (.n (.n (.n (.n (.n .l 0 0 .l) 257 0 (.n .l 1028 0 .l)) 1792 0 (.n (.n .l 2049 0 .l) 3072 0 (.n .l 3332 0 .l))) 4097 0 (.n (.n (.n .l 66048 0 .l) 66305 0 (.n .l 66817 0 .l)) 67076 0 (.n (.n .l 68352 0 .l) 131074 0 .l))) 131083 0 (.n (.n (.n (.n .l 131331 0 .l) 131333 0 (.n .l 132102 0 .l)) 132866 0 (.n (.n .l 133123 0 .l) 133125 0 (.n .l 134146 0 .l))) 134155 0 (.n (.n (.n .l 134406 0 .l) 135173 0 (.n .l 197122 0 .l)) 197131 0 (.n (.n .l 197379 0 .l) 197891 0 .l)))) 197893 0 (.n (.n (.n (.n (.n .l 198150 0 .l) 199435 0 (.n .l 264448 0 .l)) 264705 0 (.n (.n .l 265729 0 .l) 265988 0 (.n .l 328194 0 .l))) 328451 0 (.n (.n (.n .l 328453 0 .l) 328965 0 (.n .l 329222 0 .l)) 330498 0 (.n (.n .l 330507 0 .l) 395522 0 .l))) 395531 0 (.n (.n (.n (.n .l 395779 0 .l) 396803 0 (.n .l 396805 0 .l)) 397062 0 (.n (.n .l 458759 0 .l) 458764 0 (.n .l 459016 0 .l))) 459024 0 (.n (.n (.n .l 459789 0 .l) 460551 0 (.n .l 460808 0 .l)) 460816 0 (.n (.n .l 461831 0 .l) 461836 0 .l))))) 462093 0 (.n (.n (.n (.n (.n (.n .l 462864 0 .l) 524807 0 (.n .l 524812 0 .l)) 525064 0 (.n (.n .l 525576 0 .l) 525584 0 (.n .l 525837 0 .l))) 527116 0 (.n (.n (.n .l 589833 0 .l) 590090 0 (.n .l 590094 0 .l)) 590863 0 (.n (.n .l 591625 0 .l) 591882 0 .l))) 591886 0 (.n (.n (.n (.n .l 592905 0 .l) 593167 0 (.n .l 593934 0 .l)) 655881 0 (.n (.n .l 656138 0 .l) 656654 0 (.n .l 656911 0 .l))) 722690 0 (.n (.n (.n .l 722699 0 .l) 722947 0 (.n .l 723979 0 .l)) 724230 0 (.n (.n .l 724995 0 .l) 724997 0 .l)))) 788231 0 (.n (.n (.n (.n (.n .l 788236 0 .l) 788488 0 (.n .l 789516 0 .l)) 789773 0 (.n (.n .l 790536 0 .l) 790544 0 (.n .l 854279 0 .l))) 854284 0 (.n (.n (.n .l 854536 0 .l) 855560 0 (.n .l 855568 0 .l)) 855821 0 (.n (.n .l 918025 0 .l) 918282 0 .l))) 918286 0 (.n (.n (.n (.n .l 918798 0 .l) 919055 0 (.n .l 920329 0 .l)) 985353 0 (.n (.n .l 985610 0 .l) 986638 0 (.n .l 986895 0 .l))) 1049095 0 (.n (.n (.n .l 1049352 0 .l) 1049360 0 (.n .l 1049872 0 .l)) 1050125 0 (.n (.n .l 1051399 0 .l) 1051404 0 .l))))))
def t3 : T := (.n (.n (.n (.n (.n (.n .l 0 0 .l) 1 0 .l) 4 0 (.n .l 256 0 .l)) 257 0 (.n (.n .l 258 0 .l) 259 0 (.n .l 260 0 .l))) 261 0 (.n (.n (.n .l 262 0 .l) 263 0 (.n .l 264 0 .l)) 265 0 (.n (.n .l 266 0 .l) 267 0 (.n .l 268 0 .l)))) 269 0 (.n (.n (.n (.n .l 270 0 .l) 271 0 (.n .l 272 0 .l)) 514 0 (.n (.n .l 515 0 .l) 517 0 (.n .l 518 0 .l))) 775 0 (.n (.n (.n .l 776 0 .l) 781 0 (.n .l 784 0 .l)) 1033 0 (.n (.n .l 1034 0 .l) 1038 0 (.n .l 1039 0 .l)))))
def t4 : T := (.n (.n (.n (.n (.n (.n (.n .l 0 0 .l) 7 0 (.n .l 258 0 .l)) 512 0 (.n (.n .l 770 0 .l) 1033 0 .l)) 1545 0 (.n (.n (.n .l 1792 1 .l) 2050 1 .l) 2304 0 (.n (.n .l 2823 0 .l) 3079 1 .l))) 3337 1 (.n (.n (.n (.n .l 4352 3 .l) 4354 3 (.n .l 4359 3 .l)) 4361 3 (.n (.n .l 196609 0 .l) 196616 0 .l)) 196624 0 (.n (.n (.n .l 196867 0 .l) 196869 0 .l) 197121 0 (.n (.n .l 197128 0 .l) 197379 0 .l)))) 197381 0 (.n (.n (.n (.n (.n .l 197642 0 .l) 197646 0 (.n .l 197891 0 .l)) 198154 0 (.n (.n .l 198158 0 .l) 198401 1 .l)) 198408 2 (.n (.n (.n .l 198659 1 .l) 198661 1 .l) 199171 0 (.n (.n .l 199432 0 .l) 199440 0 .l))) 199688 1 (.n (.n (.n (.n .l 199696 1 .l) 199946 1 .l) 199950 1 (.n (.n .l 200195 0 .l) 200707 2 .l)) 200961 3 (.n (.n (.n .l 200963 3 .l) 200965 3 .l) 200968 3 (.n (.n .l 200970 3 .l) 200974 3 .l))))) 200976 3 (.n (.n (.n (.n (.n (.n .l 786432 0 .l) 786439 0 (.n .l 786444 0 .l)) 786690 0 (.n (.n .l 786699 0 .l) 786944 0 .l)) 786956 0 (.n (.n (.n .l 787202 0 .l) 787211 0 .l) 787465 0 (.n (.n .l 787723 0 .l) 787977 0 .l))) 788224 1 (.n (.n (.n (.n .l 788236 2 .l) 788482 1 (.n .l 788491 1 .l)) 788748 0 (.n (.n .l 789255 0 .l) 789260 0 .l)) 789511 1 (.n (.n (.n .l 789516 1 .l) 789769 1 .l) 790539 2 (.n (.n .l 790784 3 .l) 790786 3 .l)))) 790791 3 (.n (.n (.n (.n (.n .l 790793 3 .l) 790795 3 (.n .l 790796 3 .l)) 983044 0 (.n (.n .l 983053 0 .l) 983302 0 .l)) 983556 0 (.n (.n (.n .l 983565 0 .l) 983814 0 .l) 984079 0 (.n (.n .l 984326 0 .l) 984591 0 .l))) 984836 1 (.n (.n (.n (.n .l 984845 2 .l) 985094 1 .l) 985869 0 (.n (.n .l 986125 1 .l) 986383 1 .l)) 986895 0 (.n (.n (.n .l 987142 2 .l) 987396 3 .l) 987398 3 (.n (.n .l 987405 3 .l) 987407 3 .l))))))
def sets : List (List ℕ) := [[0], [512], [2, 3], [514, 515], [1024], [768], [1026, 1027], [770, 771], [523], [9, 10], [521, 522], [7, 8], [524], [1035], [1033, 1034], [777, 778], [519, 520], [1036], [775, 776], [779], [780]]
def labs : List ℕ := [0, 2, 1, 3, 9, 7, 10, 8, 5, 4, 6, 0, 2, 14, 15, 13, 11, 9, 12, 16, 7]
def S : Sub := ⟨21, look SD 5 16, fun i => labs.getD i 0, fun i => sets.getD i [], 0⟩

theorem c1 : L.ok (2 ^ 2 * 2 ^ 2) = true := by decide +kernel
theorem c2 : A.ok (2 ^ 2 * 2 ^ 2) = true := by decide +kernel
theorem c3 : ckLink 2 A phi lk = true := by decide +kernel
theorem c4 : ckTotal (2 ^ 2) L t1 = true := by decide +kernel
theorem c5 : ckTrans (2 ^ 2) L t2 = true := by decide +kernel
theorem c6 : ckDown (2 ^ 2) L A t3 = true := by decide +kernel
theorem c7 : ckAll (2 ^ 2) L A S = true := by decide +kernel
theorem c8 : ckWf (2 ^ 2) L (look WD 5 4) t4 = true := by decide +kernel

/-- x steps to y -/
theorem step_iff (x y : Fin 2 → ℕ) : Step phi y x ↔ ((1 ≤ x 0 ∧ 2 * x 0 ≤ x 1) ∧ y 1 = x 0) := by
  simp [Step, phi, Fm.eval, dot, jn]; omega

theorem main : ∃ _ : IsWellFounded (Fin 2 → ℕ) (Step phi), ∀ x y : Fin 2 → ℕ, RankLe L x y ↔ IsWellFounded.rank (Step phi) x ≤ IsWellFounded.rank (Step phi) y :=
  cert c1 c2 c3 c4 c5 c6 c7 c8

#print axioms main
end LogicUnity.CrossRepo.Loop_ChenFlurMukhopadhyay12_Ex1_05

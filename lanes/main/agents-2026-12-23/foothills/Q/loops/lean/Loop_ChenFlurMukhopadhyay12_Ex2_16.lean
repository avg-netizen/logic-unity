import LogicUnity.CrossRepo.RoadFootCert
/-!
# The order of the ranks for `Loop_ChenFlurMukhopadhyay12_Ex2_16.py`

Written by `foothills/Q/proveorder.py --lean`. Elements: 2 natural number(s). `step_iff` says what the steps are, `main` that all runs end and that
the automaton `L` (8 states) reads "rank x ≤ rank y".
The data below need not be trusted or read: `RoadFootCert.cert` turns finite checks, evaluated by the kernel, into the proof.
-/
namespace LogicUnity.CrossRepo.Loop_ChenFlurMukhopadhyay12_Ex2_16
open Ordinal LogicUnity.CrossRepo.RoadFootCert
set_option maxRecDepth 100000

def phi : Fm := (.and (.and (.le [-1, 0, 0, 0] (-1)) (.eq [0, -1, 1, 0] (0))) (.or (.eq [0, -1, 0, 1] (-1)) (.and (.le [0, 1, 0, 0] (0)) (.eq [0, 0, 0, 1] (0)))))
def LD : ℕ := 0xffffffb7fb7ffbefbeb3eb3eb7fb7fb6db6db3eb3eb2cb2cfff6dbb7f25bfbe69ab3e21ab7f25bb6d249b3e21ab2c208
def RD : ℕ := 0xedbedb6df6df6fb6fb79b79b6db6db6dd6ddedb8db6df6dc6db6db6db6db6fb6e379b69b6db6db6dd6d96fb6e379d699
def SD : ℕ := 0xeeeeeeee88ee88eeedededed87ed87edeeeecccc88ee44ccededcbcb87ed43cbee66ccaa886644aaed65cba9876543a988ee88ee8888888887ed87ed87878787ee66ee6688668866ed65ed658765876588ee44cc8888444487ed43cb87874343ee66ccaa88664422ed65cba987654321ed65cba987654321
def WD : ℕ := 0x888855775476555554541133103211111010
def L : Aut := ⟨8, look LD 3 16, Nat.testBit 0x2f⟩
def A : Aut := ⟨8, look RD 3 16, Nat.testBit 160⟩
def lkF : List Fm := [(.and (.and (.le [-1, 0, 0, 0] (-1)) (.eq [0, -1, 1, 0] (0))) (.or (.eq [0, -1, 0, 1] (-1)) (.and (.le [0, 1, 0, 0] (0)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (-1)) (.eq [0, -1, 1, 0] (0))) (.or .ff (.and (.le [0, 1, 0, 0] (0)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (-1)) .ff) (.or .ff (.and (.le [0, 1, 0, 0] (0)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (-1)) (.eq [0, -1, 1, 0] (0))) (.or (.eq [0, -1, 0, 1] (-1)) (.and (.le [0, 1, 0, 0] (0)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (-1)) .ff) (.or (.eq [0, -1, 0, 1] (-1)) (.and (.le [0, 1, 0, 0] (0)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (0)) (.eq [0, -1, 1, 0] (0))) (.or .ff (.and (.le [0, 1, 0, 0] (0)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (0)) .ff) (.or .ff (.and (.le [0, 1, 0, 0] (0)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (0)) (.eq [0, -1, 1, 0] (0))) (.or (.eq [0, -1, 0, 1] (-1)) (.and (.le [0, 1, 0, 0] (0)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (0)) .ff) (.or (.eq [0, -1, 0, 1] (-1)) (.and (.le [0, 1, 0, 0] (0)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (-1)) .ff) (.or (.eq [0, -1, 0, 1] (0)) (.and (.le [0, 1, 0, 0] (-1)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (-1)) (.eq [0, -1, 1, 0] (0))) (.or (.eq [0, -1, 0, 1] (0)) (.and (.le [0, 1, 0, 0] (-1)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (-1)) .ff) (.or .ff (.and (.le [0, 1, 0, 0] (-1)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (-1)) (.eq [0, -1, 1, 0] (0))) (.or .ff (.and (.le [0, 1, 0, 0] (-1)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (0)) .ff) (.or (.eq [0, -1, 0, 1] (0)) (.and (.le [0, 1, 0, 0] (-1)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (0)) (.eq [0, -1, 1, 0] (0))) (.or (.eq [0, -1, 0, 1] (0)) (.and (.le [0, 1, 0, 0] (-1)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (0)) .ff) (.or .ff (.and (.le [0, 1, 0, 0] (-1)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (0)) (.eq [0, -1, 1, 0] (0))) (.or .ff (.and (.le [0, 1, 0, 0] (-1)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (-1)) (.eq [0, -1, 1, 0] (0))) (.or .ff (.and (.le [0, 1, 0, 0] (0)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (-1)) .ff) (.or .ff (.and (.le [0, 1, 0, 0] (0)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (0)) (.eq [0, -1, 1, 0] (0))) (.or .ff (.and (.le [0, 1, 0, 0] (0)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (0)) .ff) (.or .ff (.and (.le [0, 1, 0, 0] (0)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (-1)) .ff) (.or .ff (.and (.le [0, 1, 0, 0] (-1)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (-1)) (.eq [0, -1, 1, 0] (0))) (.or .ff (.and (.le [0, 1, 0, 0] (-1)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (0)) .ff) (.or .ff (.and (.le [0, 1, 0, 0] (-1)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (0)) (.eq [0, -1, 1, 0] (0))) (.or .ff (.and (.le [0, 1, 0, 0] (-1)) (.eq [0, 0, 0, 1] (0))))), (.and (.and (.le [-1, 0, 0, 0] (-1)) .ff) (.or (.eq [0, -1, 0, 1] (0)) (.and (.le [0, 1, 0, 0] (-1)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (-1)) (.eq [0, -1, 1, 0] (0))) (.or (.eq [0, -1, 0, 1] (0)) (.and (.le [0, 1, 0, 0] (-1)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (0)) .ff) (.or (.eq [0, -1, 0, 1] (0)) (.and (.le [0, 1, 0, 0] (-1)) .ff))), (.and (.and (.le [-1, 0, 0, 0] (0)) (.eq [0, -1, 1, 0] (0))) (.or (.eq [0, -1, 0, 1] (0)) (.and (.le [0, 1, 0, 0] (-1)) .ff)))]
def lk : Link := ⟨29, look 0xe6e0fe6e0f7c37c7c37cdedefdedef7bf7b7bf7be6e0fd658b7c37c5b33adedefce56b7bf7b5af3983f1783f177c2f87c2f87bef77bef77bef77bef783f1762ed57c2f85b2b67bef75aeb57bef75aeb57bdef7bdefa5294a529483e0f83e0fa4e93a4e937bdef5ad6ba529494a5283e0f62d8ba4e939465183e0f83e0f7c1f07c1f07bdef7bdef7bdef7bdefe6f17e6f177c1ae7c1aedeef7deef77bdad7bdad83e0f62d8b7c1f05b16c7bdef5ad6b7bdef5ad6be6f17d66d57c1ae5b12adeef7ce6b57bdad5ad297bf7b7bf7b422944229483f9b83f9b41e9341e937bef77bef7a50c6a50c683f1783f17a4cc5a4cc57bf7b5af39422942125283f9b62f5941e9320e517bef75aeb5a50c69484283f1762ed5a4cc59444183dcd62d4941cc520c41 5 16, fun i => lkF.getD (look 0x1c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000 16 1 i 0) .ff, fun i => look 0x70003000400030003000300030003000300030003000300030003000700030003000300040003000300060003000500030002000300010000 16 1 i 0⟩
def t1 : T := (.n (.n (.n (.n .l 0 0 .l) 2 0 (.n .l 260 0 .l)) 262 0 (.n (.n .l 512 0 .l) 772 0 .l)) 1025 0 (.n (.n (.n .l 1027 0 .l) 1285 0 .l) 1287 0 (.n (.n .l 1537 0 .l) 1797 0 .l)))
def t2 : T := (.n (.n (.n (.n (.n (.n .l 0 0 .l) 257 0 (.n .l 512 0 .l)) 514 0 (.n (.n .l 769 0 .l) 771 0 .l)) 66560 0 (.n (.n (.n .l 66817 0 .l) 67072 0 .l) 67074 0 (.n (.n .l 67329 0 .l) 67331 0 .l))) 131072 0 (.n (.n (.n (.n .l 131074 0 .l) 131329 0 .l) 131331 0 (.n (.n .l 131586 0 .l) 131843 0 .l)) 197632 0 (.n (.n (.n .l 197634 0 .l) 197889 0 .l) 197891 0 (.n (.n .l 198146 0 .l) 198403 0 .l)))) 262148 0 (.n (.n (.n (.n (.n .l 262405 0 .l) 262660 0 .l) 262662 0 (.n (.n .l 262917 0 .l) 262919 0 .l)) 328708 0 (.n (.n (.n .l 328965 0 .l) 329220 0 .l) 329222 0 (.n (.n .l 329477 0 .l) 329479 0 .l))) 393220 0 (.n (.n (.n (.n .l 393222 0 .l) 393477 0 .l) 393479 0 (.n (.n .l 393734 0 .l) 393991 0 .l)) 459780 0 (.n (.n (.n .l 459782 0 .l) 460037 0 .l) 460039 0 (.n (.n .l 460294 0 .l) 460551 0 .l)))))
def t3 : T := (.n (.n (.n (.n .l 0 0 .l) 256 0 (.n .l 512 0 .l)) 768 0 (.n (.n .l 769 0 .l) 770 0 (.n .l 771 0 .l))) 772 0 (.n (.n (.n .l 773 0 .l) 774 0 (.n .l 775 0 .l)) 1027 0 (.n (.n .l 1284 0 .l) 1540 0 (.n .l 1799 0 .l))))
def t4 : T := (.n (.n (.n (.n (.n (.n .l 0 0 .l) 2 0 .l) 260 0 (.n .l 262 0 .l)) 512 0 (.n (.n .l 772 0 .l) 1024 1 (.n .l 1026 1 .l))) 1284 0 (.n (.n (.n .l 1286 0 .l) 1536 2 (.n .l 1796 2 .l)) 2048 3 (.n (.n .l 2050 3 .l) 2052 3 (.n .l 2054 3 .l)))) 327681 0 (.n (.n (.n (.n .l 327683 0 .l) 327941 0 (.n .l 327943 0 .l)) 328193 0 (.n (.n .l 328453 0 .l) 328705 1 (.n .l 328707 1 .l))) 328965 0 (.n (.n (.n .l 328967 0 .l) 329217 1 (.n .l 329477 1 .l)) 329729 2 (.n (.n .l 329731 2 .l) 329733 2 (.n .l 329735 2 .l)))))
def sets : List (List ℕ) := [[0], [256, 512], [1280, 1536], [1025], [1793], [516], [1540], [1029], [1797], [258, 512], [1282, 1536], [1027], [1795], [1031], [1799]]
def labs : List ℕ := [0, 0, 4, 2, 6, 1, 5, 3, 7, 0, 4, 0, 4, 1, 5]
def S : Sub := ⟨15, look SD 4 16, fun i => labs.getD i 0, fun i => sets.getD i [], 0⟩

theorem c1 : L.ok (2 ^ 2 * 2 ^ 2) = true := by decide +kernel
theorem c2 : A.ok (2 ^ 2 * 2 ^ 2) = true := by decide +kernel
theorem c3 : ckLink 2 A phi lk = true := by decide +kernel
theorem c4 : ckTotal (2 ^ 2) L t1 = true := by decide +kernel
theorem c5 : ckTrans (2 ^ 2) L t2 = true := by decide +kernel
theorem c6 : ckDown (2 ^ 2) L A t3 = true := by decide +kernel
theorem c7 : ckAll (2 ^ 2) L A S = true := by decide +kernel
theorem c8 : ckWf (2 ^ 2) L (look WD 4 4) t4 = true := by decide +kernel

/-- x steps to y -/
theorem step_iff (x y : Fin 2 → ℕ) : Step phi y x ↔ ((1 ≤ x 0 ∧ y 0 = x 1) ∧ (y 1 + 1 = x 1 ∨ (x 1 ≤ 0 ∧ y 1 = 0))) := by
  simp [Step, phi, Fm.eval, dot, jn]; omega

theorem main : ∃ _ : IsWellFounded (Fin 2 → ℕ) (Step phi), ∀ x y : Fin 2 → ℕ, RankLe L x y ↔ IsWellFounded.rank (Step phi) x ≤ IsWellFounded.rank (Step phi) y :=
  cert c1 c2 c3 c4 c5 c6 c7 c8

#print axioms main
end LogicUnity.CrossRepo.Loop_ChenFlurMukhopadhyay12_Ex2_16

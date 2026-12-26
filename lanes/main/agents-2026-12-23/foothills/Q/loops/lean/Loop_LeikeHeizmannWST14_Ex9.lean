import LogicUnity.CrossRepo.RoadFootCert
/-!
# The order of the ranks for `Loop_LeikeHeizmannWST14_Ex9.py`

Written by `foothills/Q/proveorder.py --lean`. Elements: 1 natural number(s). `step_iff` says what the steps are, `main` that all runs end and that
the automaton `L` (2 states) reads "rank x ≤ rank y".
The data below need not be trusted or read: `RoadFootCert.cert` turns finite checks, evaluated by the kernel, into the proof.
-/
namespace LogicUnity.CrossRepo.Loop_LeikeHeizmannWST14_Ex9
open Ordinal LogicUnity.CrossRepo.RoadFootCert
set_option maxRecDepth 100000

def phi : Fm := (.and (.and (.le [-1, 0] (-1)) (.le [-1, 2] (0))) (.le [1, -2] (1)))
def LD : ℕ := 0x54
def RD : ℕ := 0x9249134e49114d1
def SD : ℕ := 0x9148d39128d18d1
def WD : ℕ := 0xa10
def L : Aut := ⟨2, look LD 1 4, Nat.testBit 0x1⟩
def A : Aut := ⟨5, look RD 3 4, Nat.testBit 8⟩
def lkF : List Fm := [(.and (.and (.le [-1, 0] (-1)) (.le [-1, 2] (0))) (.le [1, -2] (1))), (.and (.and (.le [-1, 0] (-1)) (.le [-1, 2] (0))) (.le [1, -2] (0))), (.and (.and (.le [-1, 0] (-1)) (.le [-1, 2] (-1))) (.le [1, -2] (1))), (.and (.and (.le [-1, 0] (0)) (.le [-1, 2] (0))) (.le [1, -2] (0))), (.and (.and (.le [-1, 0] (0)) (.le [-1, 2] (-1))) (.le [1, -2] (1))), (.and (.and (.le [-1, 0] (0)) (.le [-1, 2] (0))) (.le [1, -2] (-1))), (.and (.and (.le [-1, 0] (0)) (.le [-1, 2] (-1))) (.le [1, -2] (0))), (.and (.and (.le [-1, 0] (-1)) (.le [-1, 2] (-1))) (.le [1, -2] (0))), (.and (.and (.le [-1, 0] (-1)) (.le [-1, 2] (-2))) (.le [1, -2] (1))), (.and (.and (.le [-1, 0] (0)) (.le [-1, 2] (-2))) (.le [1, -2] (1)))]
def lk : Link := ⟨10, look 0x9696968765876596656543966543438765214321 4 4, fun i => lkF.getD (look 0x9000800070006000500040003000200010000 16 1 i 0) .ff, fun i => look 0x4000400040004000400020003000200010000 16 1 i 0⟩
def t1 : T := (.n (.n .l 0 0 .l) 1 0 (.n .l 256 0 .l))
def t2 : T := (.n (.n (.n .l 0 0 .l) 256 0 (.n .l 257 0 .l)) 65536 0 (.n (.n .l 65537 0 .l) 65793 0 .l))
def t3 : T := (.n (.n (.n .l 0 0 .l) 256 0 (.n .l 512 0 .l)) 769 0 (.n (.n .l 1024 0 .l) 1025 0 .l))
def t4 : T := (.n (.n (.n .l 0 0 .l) 1 0 .l) 256 1 (.n (.n .l 512 2 .l) 513 2 .l))
def sets : List (List ℕ) := [[0], [256, 512], [512, 768], [257, 512], [512, 769]]
def labs : List ℕ := [0, 0, 1, 0, 0]
def S : Sub := ⟨5, look SD 3 4, fun i => labs.getD i 0, fun i => sets.getD i [], 0⟩

theorem c1 : L.ok (2 ^ 1 * 2 ^ 1) = true := by decide +kernel
theorem c2 : A.ok (2 ^ 1 * 2 ^ 1) = true := by decide +kernel
theorem c3 : ckLink 1 A phi lk = true := by decide +kernel
theorem c4 : ckTotal (2 ^ 1) L t1 = true := by decide +kernel
theorem c5 : ckTrans (2 ^ 1) L t2 = true := by decide +kernel
theorem c6 : ckDown (2 ^ 1) L A t3 = true := by decide +kernel
theorem c7 : ckAll (2 ^ 1) L A S = true := by decide +kernel
theorem c8 : ckWf (2 ^ 1) L (look WD 2 2) t4 = true := by decide +kernel

/-- x steps to y -/
theorem step_iff (x y : Fin 1 → ℕ) : Step phi y x ↔ ((1 ≤ x 0 ∧ 2 * y 0 ≤ x 0) ∧ x 0 ≤ 2 * y 0 + 1) := by
  simp [Step, phi, Fm.eval, dot, jn]; omega

theorem main : ∃ _ : IsWellFounded (Fin 1 → ℕ) (Step phi), ∀ x y : Fin 1 → ℕ, RankLe L x y ↔ IsWellFounded.rank (Step phi) x ≤ IsWellFounded.rank (Step phi) y :=
  cert c1 c2 c3 c4 c5 c6 c7 c8

#print axioms main
end LogicUnity.CrossRepo.Loop_LeikeHeizmannWST14_Ex9

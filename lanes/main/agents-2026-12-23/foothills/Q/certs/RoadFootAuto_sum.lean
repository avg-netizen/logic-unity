import LogicUnity.CrossRepo.RoadFootCert
/-!
# The order of the ranks for `sum.py`

Written by `foothills/Q/proveorder.py --lean`. Elements: 2 natural number(s). `step_iff` says what the steps are, `main` that all runs end and that
the automaton `L` (4 states) reads "rank x ≤ rank y".
The data below need not be trusted or read: `RoadFootCert.cert` turns finite checks, evaluated by the kernel, into the proof.
-/
namespace LogicUnity.CrossRepo.RoadFootAuto_sum
open Ordinal LogicUnity.CrossRepo.RoadFootCert
set_option maxRecDepth 100000

def phi : Fm := (.le [-1, -1, 1, 1] (-1))
def LD : ℕ := 0xbfabab2aab2a2a02024040542a020240
def RD : ℕ := 0xbfabab2aab2a2a02024040542a020240
def SD : ℕ := 0x9222002002482486496496d9892002002200200248248649002200200248
def WD : ℕ := 0x924092002248200
def L : Aut := ⟨4, look LD 2 16, Nat.testBit 0x3⟩
def A : Aut := ⟨4, look RD 2 16, Nat.testBit 12⟩
def lkF : List Fm := [(.le [-1, -1, 1, 1] (-1)), (.le [-1, -1, 1, 1] (-2)), (.le [-1, -1, 1, 1] (0)), (.le [-1, -1, 1, 1] (1))]
def lk : Link := ⟨4, look 0xbfabab2aab2a2a02024040542a020240 2 16, fun i => lkF.getD (look 0x3000200010000 16 1 i 0) .ff, fun i => look 0x3000200010000 16 1 i 0⟩
def t1 : T := (.n (.n (.n .l 0 0 .l) 2 0 (.n .l 258 0 .l)) 259 0 (.n (.n .l 512 0 .l) 513 0 (.n .l 769 0 .l)))
def t2 : T := (.n (.n (.n (.n (.n .l 0 0 .l) 1 0 (.n .l 257 0 .l)) 512 0 (.n (.n .l 514 0 .l) 770 0 .l)) 771 0 (.n (.n (.n .l 65537 0 .l) 66048 0 .l) 66049 0 (.n (.n .l 66304 0 .l) 66306 0 .l))) 131072 0 (.n (.n (.n (.n .l 131074 0 .l) 131328 0 .l) 131329 0 (.n (.n .l 131586 0 .l) 131587 0 .l)) 131843 0 (.n (.n (.n .l 196610 0 .l) 196611 0 .l) 196864 0 (.n (.n .l 196866 0 .l) 197123 0 .l))))
def t3 : T := (.n (.n (.n .l 0 0 .l) 257 0 .l) 514 0 (.n .l 771 0 .l))
def t4 : T := (.n (.n (.n (.n .l 0 0 .l) 1 0 (.n .l 2 0 .l)) 3 0 (.n (.n .l 256 0 .l) 258 0 (.n .l 259 0 .l))) 512 1 (.n (.n (.n .l 513 1 .l) 514 2 (.n .l 768 2 .l)) 1024 3 (.n (.n .l 1025 3 .l) 1026 3 (.n .l 1027 3 .l))))
def sets : List (List ℕ) := [[0], [512], [2], [513], [514]]
def labs : List ℕ := [0, 2, 1, 3, 0]
def S : Sub := ⟨5, look SD 3 16, fun i => labs.getD i 0, fun i => sets.getD i [], 0⟩

theorem c1 : L.ok (2 ^ 2 * 2 ^ 2) = true := by decide +kernel
theorem c2 : A.ok (2 ^ 2 * 2 ^ 2) = true := by decide +kernel
theorem c3 : ckLink 2 A phi lk = true := by decide +kernel
theorem c4 : ckTotal (2 ^ 2) L t1 = true := by decide +kernel
theorem c5 : ckTrans (2 ^ 2) L t2 = true := by decide +kernel
theorem c6 : ckDown (2 ^ 2) L A t3 = true := by decide +kernel
theorem c7 : ckAll (2 ^ 2) L A S = true := by decide +kernel
theorem c8 : ckWf (2 ^ 2) L (look WD 3 4) t4 = true := by decide +kernel

/-- x steps to y -/
theorem step_iff (x y : Fin 2 → ℕ) : Step phi y x ↔ y 0 + y 1 + 1 ≤ x 0 + x 1 := by
  simp [Step, phi, Fm.eval, dot, jn]; omega

theorem main : ∃ _ : IsWellFounded (Fin 2 → ℕ) (Step phi), ∀ x y : Fin 2 → ℕ, RankLe L x y ↔ IsWellFounded.rank (Step phi) x ≤ IsWellFounded.rank (Step phi) y :=
  cert c1 c2 c3 c4 c5 c6 c7 c8

#print axioms main
end LogicUnity.CrossRepo.RoadFootAuto_sum

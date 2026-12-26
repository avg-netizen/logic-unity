import LogicUnity.CrossRepo.RoadFootCert
/-!
# The order of the ranks for `evens.py`

Written by `foothills/Q/proveorder.py --lean`. Elements: 2 natural number(s). `step_iff` says what the steps are, `main` that all runs end and that
the automaton `L` (4 states) reads "rank x ≤ rank y".
The data below need not be trusted or read: `RoadFootCert.cert` turns finite checks, evaluated by the kernel, into the proof.
-/
namespace LogicUnity.CrossRepo.RoadFootAuto_evens
open Ordinal LogicUnity.CrossRepo.RoadFootCert
set_option maxRecDepth 100000

def phi : Fm := (.or (.and (.eq [-1, 0, 1, 0] (0)) (.eq [0, -1, 0, 1] (-1))) (.and (.eq [-1, 0, 1, 0] (-1)) (.md [0, 0, 0, 1] 2 (0))))
def LD : ℕ := 0xff77ff77bb663b46775577553b463344
def RD : ℕ := 0xa6934da6934d84930926124c34d65934d65926124c44928924924924924926525c44d299
def SD : ℕ := 0xdddd4d4ddddd4d4dccccacacccccacaccbcbababcbcbababacacaaaaacacaaaac9c97b7bc5c52b2b8d8d48483d8d43487c7ca7a72c2ca2a28d6c48a63d6c43a6c5c52b2bc5c52b2b4d4d44444d4d44443d8d43483d3d43432c2ca2a22c2ca2a28b6b48a13b6b43a18969487135654321
def WD : ℕ := 0x9242cb20a249208
def L : Aut := ⟨4, look LD 2 16, Nat.testBit 0x3⟩
def A : Aut := ⟨6, look RD 3 16, Nat.testBit 48⟩
def lkF : List Fm := [(.or (.and (.eq [-1, 0, 1, 0] (0)) (.eq [0, -1, 0, 1] (-1))) (.and (.eq [-1, 0, 1, 0] (-1)) (.md [0, 0, 0, 1] 2 (0)))), (.or (.and (.eq [-1, 0, 1, 0] (0)) .ff) (.and .ff (.md [0, 0, 0, 0] 2 (0)))), (.or (.and .ff .ff) (.and (.eq [-1, 0, 1, 0] (-1)) (.md [0, 0, 0, 0] 2 (0)))), (.or (.and (.eq [-1, 0, 1, 0] (0)) (.eq [0, -1, 0, 1] (-1))) (.and .ff (.md [0, 0, 0, 0] 2 (1)))), (.or (.and .ff (.eq [0, -1, 0, 1] (-1))) (.and (.eq [-1, 0, 1, 0] (-1)) (.md [0, 0, 0, 0] 2 (1)))), (.or (.and .ff .ff) (.and (.eq [-1, 0, 1, 0] (0)) (.md [0, 0, 0, 0] 2 (0)))), (.or (.and .ff (.eq [0, -1, 0, 1] (-1))) (.and (.eq [-1, 0, 1, 0] (0)) (.md [0, 0, 0, 0] 2 (1)))), (.or (.and (.eq [-1, 0, 1, 0] (0)) (.eq [0, -1, 0, 1] (0))) (.and .ff (.md [0, 0, 0, 0] 2 (0)))), (.or (.and .ff (.eq [0, -1, 0, 1] (0))) (.and (.eq [-1, 0, 1, 0] (-1)) (.md [0, 0, 0, 0] 2 (0)))), (.or (.and (.eq [-1, 0, 1, 0] (0)) .ff) (.and .ff (.md [0, 0, 0, 0] 2 (1)))), (.or (.and .ff .ff) (.and (.eq [-1, 0, 1, 0] (-1)) (.md [0, 0, 0, 0] 2 (1)))), (.or (.and .ff (.eq [0, -1, 0, 1] (0))) (.and (.eq [-1, 0, 1, 0] (0)) (.md [0, 0, 0, 0] 2 (0)))), (.or (.and .ff .ff) (.and (.eq [-1, 0, 1, 0] (0)) (.md [0, 0, 0, 0] 2 (1)))), (.or (.and .ff .ff) (.and .ff (.md [0, 0, 0, 0] 2 (0)))), (.or (.and .ff .ff) (.and .ff (.md [0, 0, 0, 0] 2 (1)))), (.or (.and .ff (.eq [0, -1, 0, 1] (-1))) (.and .ff (.md [0, 0, 0, 0] 2 (1)))), (.or (.and (.eq [-1, 0, 1, 0] (0)) (.eq [0, -1, 0, 1] (0))) (.and .ff (.md [0, 0, 0, 0] 2 (1)))), (.or (.and .ff (.eq [0, -1, 0, 1] (0))) (.and .ff (.md [0, 0, 0, 0] 2 (1)))), (.or (.and .ff (.eq [0, -1, 0, 1] (0))) (.and (.eq [-1, 0, 1, 0] (-1)) (.md [0, 0, 0, 0] 2 (1)))), (.or (.and .ff (.eq [0, -1, 0, 1] (0))) (.and (.eq [-1, 0, 1, 0] (0)) (.md [0, 0, 0, 0] 2 (1)))), (.or (.and .ff (.eq [0, -1, 0, 1] (0))) (.and .ff (.md [0, 0, 0, 0] 2 (0))))]
def lk : Link := ⟨21, look 0xa51ada51ad6b6946b6949c58e8cdcc63a71732338cdcc9454e7323353a518c5ce8c5ce73a3173a318452e8c1c94ba117263073a3173a317bdce7bdce739ce739ce739ce739ce6b5ad6b5ad6b5ad6b5ad6398e731cc6398e731cc5d0ada2da52b5746968b731cc5394e731cc5394e4b92e725c94b92e725c9a2da54504d6968b135143d02da1da10b4f46868763a717323333d8e799cc2b4ad695a52b4ad695a57323353a51799cc23d4e4ba11726301bd2e78dc9695a51344d695a51344d0b42d685a10b42d685a14b0eb525071982520c41 5 16, fun i => lkF.getD (look 0x140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000 16 1 i 0) .ff, fun i => look 0x100010001000100040001000100010001000500010001000300040001000500010002000300010000 16 1 i 0⟩
def t1 : T := (.n (.n (.n .l 0 0 .l) 2 0 .l) 259 0 (.n (.n .l 512 0 .l) 769 0 .l))
def t2 : T := (.n (.n (.n (.n (.n .l 0 0 .l) 257 0 (.n .l 512 0 .l)) 514 0 (.n (.n .l 771 0 .l) 65537 0 .l)) 65793 0 (.n (.n (.n .l 66049 0 .l) 66304 0 .l) 66305 0 (.n (.n .l 66306 0 .l) 66307 0 .l))) 131072 0 (.n (.n (.n (.n .l 131074 0 .l) 131329 0 .l) 131586 0 (.n (.n .l 131843 0 .l) 196611 0 .l)) 196864 0 (.n (.n (.n .l 196865 0 .l) 196866 0 .l) 196867 0 (.n (.n .l 197123 0 .l) 197379 0 .l))))
def t3 : T := (.n (.n (.n (.n .l 0 0 .l) 256 0 .l) 257 0 (.n .l 258 0 .l)) 259 0 (.n (.n (.n .l 512 0 .l) 769 0 .l) 1026 0 (.n .l 1283 0 .l)))
def t4 : T := (.n (.n (.n (.n (.n .l 0 0 .l) 1 0 .l) 2 0 (.n .l 256 0 .l)) 257 0 (.n (.n .l 258 0 .l) 259 0 (.n .l 512 1 .l))) 513 1 (.n (.n (.n .l 768 2 .l) 769 1 (.n .l 770 2 .l)) 1024 3 (.n (.n .l 1025 3 .l) 1026 3 (.n .l 1027 3 .l))))
def sets : List (List ℕ) := [[0], [512, 769], [1280], [1024], [1025], [768], [512, 1283], [1282], [1026], [770], [1281], [769], [1283], [1027]]
def labs : List ℕ := [0, 0, 3, 2, 3, 1, 0, 3, 0, 1, 3, 1, 1, 1]
def S : Sub := ⟨14, look SD 4 16, fun i => labs.getD i 0, fun i => sets.getD i [], 1⟩

theorem c1 : L.ok (2 ^ 2 * 2 ^ 2) = true := by decide +kernel
theorem c2 : A.ok (2 ^ 2 * 2 ^ 2) = true := by decide +kernel
theorem c3 : ckLink 2 A phi lk = true := by decide +kernel
theorem c4 : ckTotal (2 ^ 2) L t1 = true := by decide +kernel
theorem c5 : ckTrans (2 ^ 2) L t2 = true := by decide +kernel
theorem c6 : ckDown (2 ^ 2) L A t3 = true := by decide +kernel
theorem c7 : ckAll (2 ^ 2) L A S = true := by decide +kernel
theorem c8 : ckWf (2 ^ 2) L (look WD 3 4) t4 = true := by decide +kernel

/-- x steps to y -/
theorem step_iff (x y : Fin 2 → ℕ) : Step phi y x ↔ ((y 0 = x 0 ∧ y 1 + 1 = x 1) ∨ (y 0 + 1 = x 0 ∧ (y 1) % 2 = 0)) := by
  simp [Step, phi, Fm.eval, dot, jn]; omega

theorem main : ∃ _ : IsWellFounded (Fin 2 → ℕ) (Step phi), ∀ x y : Fin 2 → ℕ, RankLe L x y ↔ IsWellFounded.rank (Step phi) x ≤ IsWellFounded.rank (Step phi) y :=
  cert c1 c2 c3 c4 c5 c6 c7 c8

#print axioms main
end LogicUnity.CrossRepo.RoadFootAuto_evens

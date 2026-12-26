import LogicUnity.CrossRepo.RoadFootCert
/-!
# The order of the ranks for `balls.py`

Written by `foothills/Q/proveorder.py --lean`. Elements: 2 natural number(s). `step_iff` says what the steps are, `main` that all runs end and that
the automaton `L` (4 states) reads "rank x ≤ rank y".
The data below need not be trusted or read: `RoadFootCert.cert` turns finite checks, evaluated by the kernel, into the proof.
-/
namespace LogicUnity.CrossRepo.RoadFootAuto_balls
open Ordinal LogicUnity.CrossRepo.RoadFootCert
set_option maxRecDepth 100000

def phi : Fm := (.or (.and (.eq [-1, 0, 1, 0] (0)) (.eq [0, -1, 0, 1] (-1))) (.and (.eq [-1, 0, 1, 0] (-1)) (.le [0, 1, 0, -1] (0))))
def LD : ℕ := 0xff77ff77bb663b46775577553b463344
def RD : ℕ := 0xe793cfc7938fc7938fc7138e3cfa6938f66984930926124c38f66938e65926124c4492892492492492493a766c58e699
def SD : ℕ := 0xbbbb4b4bbbbb4b4baaaa8a8aaaaa8a8aa9a98989a9a989898a8a88888a8a88887b7b47473b7b43477b6a47863b6a4386a5a52929a5a529294b4b44444b4b44443b7b43473b3b43432a2a82822a2a828279694781396943817565472135654321
def WD : ℕ := 0x9242cb20a249208
def L : Aut := ⟨4, look LD 2 16, Nat.testBit 0x3⟩
def A : Aut := ⟨8, look RD 3 16, Nat.testBit 80⟩
def lkF : List Fm := [(.or (.and (.eq [-1, 0, 1, 0] (0)) (.eq [0, -1, 0, 1] (-1))) (.and (.eq [-1, 0, 1, 0] (-1)) (.le [0, 1, 0, -1] (0)))), (.or (.and (.eq [-1, 0, 1, 0] (0)) .ff) (.and .ff (.le [0, 1, 0, -1] (0)))), (.or (.and .ff .ff) (.and (.eq [-1, 0, 1, 0] (-1)) (.le [0, 1, 0, -1] (0)))), (.or (.and (.eq [-1, 0, 1, 0] (0)) (.eq [0, -1, 0, 1] (-1))) (.and .ff (.le [0, 1, 0, -1] (0)))), (.or (.and .ff (.eq [0, -1, 0, 1] (-1))) (.and (.eq [-1, 0, 1, 0] (-1)) (.le [0, 1, 0, -1] (0)))), (.or (.and .ff .ff) (.and (.eq [-1, 0, 1, 0] (0)) (.le [0, 1, 0, -1] (0)))), (.or (.and .ff (.eq [0, -1, 0, 1] (-1))) (.and (.eq [-1, 0, 1, 0] (0)) (.le [0, 1, 0, -1] (0)))), (.or (.and (.eq [-1, 0, 1, 0] (0)) (.eq [0, -1, 0, 1] (0))) (.and .ff (.le [0, 1, 0, -1] (-1)))), (.or (.and .ff (.eq [0, -1, 0, 1] (0))) (.and (.eq [-1, 0, 1, 0] (-1)) (.le [0, 1, 0, -1] (-1)))), (.or (.and .ff (.eq [0, -1, 0, 1] (0))) (.and (.eq [-1, 0, 1, 0] (0)) (.le [0, 1, 0, -1] (-1)))), (.or (.and .ff .ff) (.and .ff (.le [0, 1, 0, -1] (0)))), (.or (.and (.eq [-1, 0, 1, 0] (0)) .ff) (.and .ff (.le [0, 1, 0, -1] (-1)))), (.or (.and .ff .ff) (.and .ff (.le [0, 1, 0, -1] (-1)))), (.or (.and .ff .ff) (.and (.eq [-1, 0, 1, 0] (-1)) (.le [0, 1, 0, -1] (-1)))), (.or (.and .ff .ff) (.and (.eq [-1, 0, 1, 0] (0)) (.le [0, 1, 0, -1] (-1)))), (.or (.and .ff (.eq [0, -1, 0, 1] (-1))) (.and .ff (.le [0, 1, 0, -1] (0)))), (.or (.and .ff (.eq [0, -1, 0, 1] (0))) (.and .ff (.le [0, 1, 0, -1] (-1))))]
def lk : Link := ⟨17, look 0x8418c8418c52a1052a1052a1052a107bd4a7bd4a731cc6398e2a9cc5158e6398e6b1ac5158e129ac6318c6318c5298c5298c5b16c62d8b0a96c5058b5298c5298c5294a5294a4c1cc8258e2a930516098258e441ac51609129103c16c81d8b0a8f0506072a9305160933caa799452a9cc5158e2a8aa5154551609129107994523c4a0a8f0506071bc2a78d415158e129ac515451284a0a96c5058b0a82a50541094e9105071982520c41 5 16, fun i => lkF.getD (look 0x10000f000e000d000c000b000a0009000800070006000500040003000200010000 16 1 i 0) .ff, fun i => look 0x10001000700050001000100010007000500040006000600030002000300010000 16 1 i 0⟩
def t1 : T := (.n (.n (.n .l 0 0 .l) 2 0 .l) 259 0 (.n (.n .l 512 0 .l) 769 0 .l))
def t2 : T := (.n (.n (.n (.n (.n .l 0 0 .l) 257 0 (.n .l 512 0 .l)) 514 0 (.n (.n .l 771 0 .l) 65537 0 .l)) 65793 0 (.n (.n (.n .l 66049 0 .l) 66304 0 .l) 66305 0 (.n (.n .l 66306 0 .l) 66307 0 .l))) 131072 0 (.n (.n (.n (.n .l 131074 0 .l) 131329 0 .l) 131586 0 (.n (.n .l 131843 0 .l) 196611 0 .l)) 196864 0 (.n (.n (.n .l 196865 0 .l) 196866 0 .l) 196867 0 (.n (.n .l 197123 0 .l) 197379 0 .l))))
def t3 : T := (.n (.n (.n (.n .l 0 0 .l) 256 0 .l) 257 0 (.n (.n .l 258 0 .l) 259 0 .l)) 512 0 (.n (.n (.n .l 769 0 .l) 1026 0 .l) 1281 0 (.n (.n .l 1539 0 .l) 1795 0 .l)))
def t4 : T := (.n (.n (.n (.n (.n .l 0 0 .l) 1 0 .l) 2 0 (.n .l 256 0 .l)) 257 0 (.n (.n .l 258 0 .l) 259 0 (.n .l 512 1 .l))) 513 1 (.n (.n (.n .l 768 2 .l) 769 1 (.n .l 770 2 .l)) 1024 3 (.n (.n .l 1025 3 .l) 1026 3 (.n .l 1027 3 .l))))
def sets : List (List ℕ) := [[0], [512, 769], [1536], [1024], [1025], [768], [512, 1539], [1026], [1537], [769], [1539], [1027]]
def labs : List ℕ := [0, 0, 3, 2, 3, 1, 0, 0, 3, 1, 1, 1]
def S : Sub := ⟨12, look SD 4 16, fun i => labs.getD i 0, fun i => sets.getD i [], 0⟩

theorem c1 : L.ok (2 ^ 2 * 2 ^ 2) = true := by decide +kernel
theorem c2 : A.ok (2 ^ 2 * 2 ^ 2) = true := by decide +kernel
theorem c3 : ckLink 2 A phi lk = true := by decide +kernel
theorem c4 : ckTotal (2 ^ 2) L t1 = true := by decide +kernel
theorem c5 : ckTrans (2 ^ 2) L t2 = true := by decide +kernel
theorem c6 : ckDown (2 ^ 2) L A t3 = true := by decide +kernel
theorem c7 : ckAll (2 ^ 2) L A S = true := by decide +kernel
theorem c8 : ckWf (2 ^ 2) L (look WD 3 4) t4 = true := by decide +kernel

/-- x steps to y -/
theorem step_iff (x y : Fin 2 → ℕ) : Step phi y x ↔ ((y 0 = x 0 ∧ y 1 + 1 = x 1) ∨ (y 0 + 1 = x 0 ∧ x 1 ≤ y 1)) := by
  simp [Step, phi, Fm.eval, dot, jn]; omega

theorem main : ∃ _ : IsWellFounded (Fin 2 → ℕ) (Step phi), ∀ x y : Fin 2 → ℕ, RankLe L x y ↔ IsWellFounded.rank (Step phi) x ≤ IsWellFounded.rank (Step phi) y :=
  cert c1 c2 c3 c4 c5 c6 c7 c8

#print axioms main
end LogicUnity.CrossRepo.RoadFootAuto_balls

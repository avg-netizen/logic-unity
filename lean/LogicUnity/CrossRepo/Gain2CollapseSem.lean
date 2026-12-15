import LogicUnity.CrossRepo.Gain2CollapseSys
import LogicUnity.CrossRepo.DeepRequestsSyntax

/-! The collapse reading of the request grammar (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-COLLAPSE-draft.md`, §2).

Frames are read as **uncountable symbols**, not as points. The environment `E : List ℕ`
gives every frame its symbol index; frame `c` reads `Ω_(E c)`. Everything except a unit is
plain ordinal arithmetic over these symbols:

* Items: `node i k ↦ i + ω^k`, `req c i k ↦ i + ω^(Ω_c + k)`.
* Forests (own frame `Ω`, the innermost symbol): `node l k ↦ l + ω^(Ω + k)`,
  `req c l k ↦ l + ω^(Ω + Ω_c + k)`, `mark l b ↦ l + b`, `nil ↦ 0`.
* Bodies: `nil ↦ ω^(Ω·2)`, `node b k ↦ b · ω^(ω^k)`, `req c b k ↦ b · ω^(ω^(Ω_c + k))`,
  `copy b k ↦ b · ω^(ω^(Ω + k))`.
* A unit `unit i l` with prefix value `I` collapses its forest at the level
  `μ = max (owner cap) (lev I)`: its own frame gets the symbol `Ω_(μ+1)`, and the value is
  `ψ_μ(⟦l⟧, I)`. The level depends only on the prefix and the owner form, which no move
  changes, so the environment is constant along every move below a frame.
* `om` denotes its move result; `kf` the bound of its move result with the material
  replaced by the frame symbol.

Here the collapse argument is the forest value alone ("naive" bookkeeping, §4 of the
draft). -/
namespace LogicUnity.CrossRepo.Gain2Collapse
open Ordinal
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.Lanes.AstraA3 (Zone)

variable (S : CollapseSys)

/-- Symbol of frame `c`. -/
def sym (E : List ℕ) (c : ℕ) : O := S.Om (E.getD c 0)

/-- Symbol of the innermost frame. -/
def top (E : List ℕ) : O := sym S E (E.length - 1)

/-- Symbol index of the owner cap. -/
def cap (E : List ℕ) : Form → ℕ
  | none => 0
  | some c => E.getD c 0

/-- The collapse level of a unit with prefix value `I`. -/
noncomputable def lvl (E : List ℕ) (own : Form) (I : O) : ℕ := max (cap E own) (S.lev I)

/-- The value of `om`'s copy list `X own nil i↑`, given the value `I` of `i`. -/
noncomputable def omK (E : List ℕ) (own : Form) (I : O) : O :=
  match own with
  | none => 0 + ω ^ I
  | some c => 0 + ω ^ (sym S E c + I)

/-- **The collapse reading.** -/
noncomputable def val : {z : Zone} → Term z → List ℕ → Form → O
  | .roots, .nil, _, _ => 0
  | .kids, .nil, _, _ => 0
  | .items, .nil, _, _ => 0
  | .forest, .nil, _, _ => 0
  | .body, .nil, E, _ => ω ^ (top S E * 2)
  | .roots, .node i k, E, own => val i E own + ω ^ (val k E none)
  | .kids, .node i k, E, own => val i E own + ω ^ (val k E none)
  | .items, .node i k, E, own => val i E own + ω ^ (val k E none)
  | .forest, .node l k, E, own => val l E own + ω ^ (top S E + val k E none)
  | .body, .node b k, E, own => val b E own * ω ^ (ω ^ (val k E none))
  | .roots, .req c i k, E, own => val i E own + ω ^ (sym S E c + val k E (some c))
  | .kids, .req c i k, E, own => val i E own + ω ^ (sym S E c + val k E (some c))
  | .items, .req c i k, E, own => val i E own + ω ^ (sym S E c + val k E (some c))
  | .forest, .req c l k, E, own =>
      val l E own + ω ^ (top S E + sym S E c + val k E (some c))
  | .body, .req c b k, E, own => val b E own * ω ^ (ω ^ (sym S E c + val k E (some c)))
  | .items, .unit i l, E, own =>
      S.psi (lvl S E own (val i E own))
        (val l (E ++ [lvl S E own (val i E own) + 1]) own) (val i E own)
  | .items, .om i, E, own =>
      S.psi (lvl S E own (val i E own))
        (0 + ω ^ (S.Om (lvl S E own (val i E own) + 1) * 2) *
          ω ^ (ω ^ (S.Om (lvl S E own (val i E own) + 1) + omK S E own (val i E own))))
        (val i E own)
  | .forest, .mark l b, E, own => val l E own + val b E own
  | .body, .copy b k, E, own =>
      val b E own * ω ^ (ω ^ (top S E + val k E (some (E.length - 1))))
  | .forest, .kf, E, _ => 0 + ω ^ (top S E * 2) * ω ^ (ω ^ (top S E + top S E))

theorem mul_two' (a : O) : a * 2 = a + a := by
  rw [show (2 : O) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]

theorem lt_Om_lvl {E : List ℕ} {own : Form} {I : O} (h : ∃ v, I < S.Om (v+1)) :
    I < S.Om (lvl S E own I + 1) :=
  lt_of_lt_of_le (S.lt_Om_lev h) (S.Om_mono (Nat.succ_le_succ (le_max_right _ _)))

/-- The root value. -/
noncomputable def V (t : Roots) : O := val S t [] none

theorem V_nil : V S .nil = 0 := rfl

theorem V_leaf (i : Roots) : V S (.node i .nil) = V S i + 1 := by
  change val S i [] none + ω ^ (0 : O) = _
  rw [opow_zero]; rfl

end LogicUnity.CrossRepo.Gain2Collapse

import LogicUnity.CrossRepo.Gain2PNUniform
import LogicUnity.CrossRepo.Gain2UpperMove

/-! The tower of bases with deferred frame reads, and why a reader that reads only the
`X_(c+1)` bottom is blind to outer frames
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-TOWER-draft.md`, §3).

The tower is Astra's `Tower O r` (`X_0 = O`, `X_(r+1) = PN X_r`). Each level has a
canonical zero and successor, and the **count** `μ r : X_r → O` evaluates an element down
the tower against them (`μ 0 = id`, `μ (r+1) N = μ r (N 0 S Z)`).

The design left open in `I1-GAIN2-NATURAL-draft.md` §5 reads frame `c` at deeper bases
through `μ` of the `X_(c+1)` bottom (the forest's input). Frame 0 is read by the diagonal
atom `DAt` at `X_1`: it iterates `ω^(μ 1 y)` times, `y` the `X_1` bottom of its own
application (`dg`).

For the list `j = req 0 nil nil` (A-R1036's frame list), with numeral family `Nj ∈ X_2`:

* `literal_count`: `μ 2 Nj = 1`. Evaluating `Nj` against the canonical zero reads frame 0
  as `0`, so the frame-1 reader sees `ω^0`, whatever the actual frame 0 is.
* `relative_count`: evaluated on an actual `X_1` bottom `y`, `Nj` advances the count by
  exactly `ω^(μ 1 y)`, which is `ev j [μ 1 y]` (`ev_j`), the actual frame-1 value.
* `literal_not_scons`: once frame 0 is at least 1, the literal frame-1 value is not
  super-consistent in A-R1020's sense (`Gain2Upper.SCons`), the hypothesis under which
  `Move.ev_le` makes moves non-increasing and without which `offpoint_needed` gives an
  increasing move.

So the reader for frame `c` must evaluate its input relative to the actual bottoms of
the outer frames it reads, not against the canonical zero. -/
namespace LogicUnity.CrossRepo.Gain2TowerBlind
open Ordinal Order LogicUnity.CrossRepo.Gain2Body
open LogicUnity.CrossRepo.Gain2BodyForest LogicUnity.CrossRepo.Gain2PNUniform

/-- The tower `X_r`. -/
abbrev T (r : ℕ) : Type 1 := Tower O r

/-- Its supremum data. -/
noncomputable abbrev B (r : ℕ) : SupBase (T r) := towerBase ordinalBase r

/-- Canonical zero. -/
noncomputable def Z : (r : ℕ) → T r
  | 0 => (0 : O)
  | _+1 => fun _ _ x => x

/-- Canonical successor. -/
noncomputable def Sc : (r : ℕ) → T r → T r
  | 0 => show O → O from fun a => Order.succ a
  | _+1 => fun N e G x => G (N e G x)

/-- The count: evaluate down the tower against the canonical zero and successor. -/
noncomputable def μ : (r : ℕ) → T r → O
  | 0 => fun a => a
  | r+1 => fun N => μ r (N 0 (Sc r) (Z r))

/-- A diagonal read: the object reads the `X_r` bottom of its own full application. -/
def dg {r : ℕ} : (e : ℕ) → (T r → Fn (T r) (e+1)) → Fn (T r) (e+1)
  | 0, h => fun x => h x x
  | e+1, h => fun a => dg e (fun y => h y a)

/-- The frame-0 atom at `X_1`: `G ↦ G^(ω^(μ 1 y))` at the bottom `y` of each application. -/
noncomputable def DAt : Atoms (T 1) := fun _ e G => dg e (fun y => itT (B 1) e G (ω ^ μ 1 y))

/-- The numeral family of `j = req 0 nil nil` over `X_1`: an element of `X_2`. -/
noncomputable def Nj : T 2 := fun e => Num (B 1).base DAt (.req 0 .nil .nil) e

theorem μ_zero1 : μ 1 (Z 1) = 0 := rfl

theorem μ_succ1 (N : T 1) : μ 1 (Sc 1 N) = μ 1 N + 1 := by
  change Order.succ (μ 1 N) = _
  exact Order.succ_eq_add_one _

theorem μ_ordSup1 (l : O) (a : Set.Iio l → T 1) :
    μ 1 ((B 1).ordSup l a) = ⨆ j, μ 1 (a j) := rfl

/-- On `X_1`, transfinite iteration of the successor adds its count. -/
theorem μ_itT (β : O) (y : T 1) : μ 1 (itT (B 1) 0 (Sc 1) β y) = μ 1 y + β := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [itT_zero, add_zero]
  | add_one a ih => rw [itT_succ, μ_succ1, ih, add_assoc]
  | limit l hl ih =>
    rw [itT_limit _ hl]
    change μ 1 ((B 1).ordSup l _) = _
    rw [μ_ordSup1]
    have e : (fun j : Set.Iio l => μ 1 (itT (B 1) 0 (Sc 1) j.1 y)) = fun j => μ 1 y + j.1 :=
      funext fun j => ih j.1 j.2
    change (⨆ j : Set.Iio l, μ 1 (itT (B 1) 0 (Sc 1) j.1 y)) = _
    rw [e]
    apply le_antisymm
    · exact Ordinal.iSup_le fun j => (add_lt_add_iff_left _).2 j.2 |>.le
    · refine (Ordinal.add_le_iff_of_isSuccLimit hl).2 fun b hb => ?_
      exact Ordinal.le_iSup (fun i : Set.Iio l => μ 1 y + i.1) ⟨b, hb⟩

theorem Nj_zero (G : Fn (T 1) 1) (x : T 1) :
    Nj 0 G x = itT (B 1) 0 G (ω ^ μ 1 x) x := rfl

/-- **The literal reader is frame-blind**: the count of `j`'s numeral family is `1`. -/
theorem literal_count : μ 2 Nj = 1 := by
  change μ 1 (Nj 0 (Sc 1) (Z 1)) = 1
  rw [Nj_zero, μ_zero1, opow_zero, μ_itT, μ_zero1, zero_add]

/-- **Relative to an actual bottom** `y`, `j` advances the count by `ω^(μ 1 y)`. -/
theorem relative_count (y : T 1) : μ 1 (Nj 0 (Sc 1) y) = μ 1 y + ω ^ μ 1 y := by
  rw [Nj_zero, μ_itT]

open LogicUnity.CrossRepo.DeepRequestsValue LogicUnity.CrossRepo.DeepRequests in
/-- The actual (A-R994) value of `j` at frame `s`, base `0`, is `ω^s`. -/
theorem ev_j (s : O) :
    (ev (Term.req 0 .nil .nil : Items) [s]).val 0 = ω ^ s := by
  simp [ev, DeepRequestsValue.look]

/-- The relative count is the actual value; the literal count is the actual value with
frame 0 forced to `0`. -/
theorem counts_vs_ev (y : T 1) :
    μ 1 (Nj 0 (Sc 1) y) = μ 1 y +
        (DeepRequestsValue.ev (DeepRequests.Term.req 0 .nil .nil : DeepRequests.Items)
          [μ 1 y]).val 0 ∧
      μ 2 Nj = (DeepRequestsValue.ev (DeepRequests.Term.req 0 .nil .nil : DeepRequests.Items)
          [0]).val 0 := by
  rw [ev_j, ev_j, relative_count, literal_count, opow_zero]
  exact ⟨rfl, rfl⟩

open LogicUnity.CrossRepo.DeepRequests in
/-- The two frames of A-R1036's counterexample: frame 0 with list `nil`, frame 1 with list
`j` (both ordinary owners). -/
def fs : List Cap := [⟨none, .nil⟩, ⟨none, .req 0 .nil .nil⟩]

/-- **The literal frame-1 value is not super-consistent** once frame 0 is at least 1:
`j`'s actual value `ω^s` exceeds the literal reader's `1`. -/
theorem literal_not_scons {s : O} (hs : 1 ≤ s) : ¬ Gain2Upper.SCons fs [s, μ 2 Nj] := by
  intro h
  have v := h.val 1 (by simp [fs])
  simp only [fs, List.getElem_cons_succ, List.getElem_cons_zero, List.take,
    DeepRequestsBound.fbase] at v
  rw [ev_j] at v
  rw [literal_count] at v
  have : (ω : O) ≤ ω ^ s := by simpa using opow_le_opow_right omega0_pos hs
  have h1 : (1 : O) < ω := one_lt_omega0
  exact absurd (lt_of_lt_of_le h1 (this.trans v)) (by simp [DeepRequestsValue.look])

end LogicUnity.CrossRepo.Gain2TowerBlind

#print axioms LogicUnity.CrossRepo.Gain2TowerBlind.literal_count
#print axioms LogicUnity.CrossRepo.Gain2TowerBlind.relative_count
#print axioms LogicUnity.CrossRepo.Gain2TowerBlind.counts_vs_ev
#print axioms LogicUnity.CrossRepo.Gain2TowerBlind.literal_not_scons

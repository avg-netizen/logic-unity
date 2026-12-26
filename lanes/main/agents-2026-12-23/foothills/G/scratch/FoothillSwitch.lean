import LogicUnity.CrossRepo.RoadCrossRootFoothillStack

/-!
# Two stacks read in turns: the ranks come from the number of turns

`FoothillTwoStacks` has no bound for the ranks, and there the two stacks are read in turns. Here is
the other side.

* `rank_le`: call some steps of a terminating relation *staying*, the others *switches*. If all ranks of staying are below `Θ`, then the rank of `c` is below `Θ * (J + 1)`,
  where `J` is the rank of `c` for the relation "a run with one switch, at its end".
* `rank_lt`: two stacks with `q` states and `k` letters, one of them active; a step reads the top
  of the active stack only, and may write on both. If at most `c` switches are left, all ranks are
  below `ω ^ (q * k) * (c + 1)`.

So for each fixed number of turns there is a bound, and all that lies above it is the rank of the
turns.
-/

namespace LogicUnity.FoothillSwitch

open Ordinal

section General

variable {C : Type*} (step stay : C → C → Prop)

/-- From `c` one stays for a while and then switches to `d`. -/
def Turn (d c : C) : Prop :=
  ∃ a, Relation.ReflTransGen (fun c d => stay d c) c a ∧ step d a ∧ ¬ stay d a

theorem measure_le [IsWellFounded C step] [IsWellFounded C stay] (J : C → Ordinal) (Θ : Ordinal)
    (hΘ : ∀ c, IsWellFounded.rank stay c < Θ)
    (h : ∀ d c, step d c → (stay d c ∧ J d ≤ J c) ∨ J d < J c) (c : C) :
    IsWellFounded.rank step c ≤ Θ * J c + IsWellFounded.rank stay c := by
  induction c using (IsWellFounded.wf (r := step)).induction with
  | _ c ih =>
    rw [IsWellFounded.rank_eq]
    refine Ordinal.iSup_le fun d => Order.succ_le_of_lt ((ih d.1 d.2).trans_lt ?_)
    rcases h d.1 c d.2 with ⟨h1, h2⟩ | h1
    · calc Θ * J d.1 + IsWellFounded.rank stay d.1 ≤ Θ * J c + IsWellFounded.rank stay d.1 := by
            gcongr
        _ < _ := by gcongr; exact IsWellFounded.rank_lt_of_rel h1
    · calc Θ * J d.1 + IsWellFounded.rank stay d.1 < Θ * J d.1 + Θ := by gcongr; exact hΘ _
        _ = Θ * (J d.1 + 1) := (mul_add_one _ _).symm
        _ ≤ Θ * J c := by gcongr; exact Order.add_one_le_of_lt h1
        _ ≤ _ := le_add_right le_rfl

variable {step stay}

theorem turn_wf (hs : WellFounded step) (h : ∀ d c, stay d c → step d c) :
    WellFounded (Turn step stay) := by
  refine Subrelation.wf (r := Relation.TransGen step) ?_ hs.transGen
  rintro d c ⟨a, h1, h2, -⟩
  refine Relation.TransGen.head' h2 ?_
  clear h2
  induction h1 with
  | refl => exact .refl
  | tail _ h3 ih => exact .head (h _ _ h3) ih

/-- **The rank is the rank of the turns, up to the bound for what happens between them.** -/
theorem rank_le [IsWellFounded C step] [IsWellFounded C stay] [IsWellFounded C (Turn step stay)]
    (Θ : Ordinal) (hΘ : ∀ c, IsWellFounded.rank stay c < Θ) (c : C) :
    IsWellFounded.rank step c < Θ * (IsWellFounded.rank (Turn step stay) c + 1) := by
  have h1 := measure_le step stay (IsWellFounded.rank (Turn step stay)) Θ hΘ (fun d c hd => by
    by_cases hs : stay d c
    · refine .inl ⟨hs, ?_⟩
      rw [IsWellFounded.rank_eq (r := Turn step stay)]
      refine Ordinal.iSup_le fun e => Order.succ_le_of_lt (IsWellFounded.rank_lt_of_rel ?_)
      obtain ⟨a, h1, h2⟩ := e.2
      exact ⟨a, .head hs h1, h2⟩
    · exact .inr (IsWellFounded.rank_lt_of_rel ⟨c, .refl, hd, hs⟩)) c
  refine h1.trans_lt ?_
  rw [mul_add_one]
  gcongr
  exact hΘ c

end General

/-! ### Two stacks -/

variable {Q A : Type*}

/-- Number of switches left, active stack, state, the two stacks. -/
abbrev Conf (Q A : Type*) : Type _ := ℕ × Bool × Q × (Bool → List A)

/-- A step reads the top letter `a` of the active stack `i`, writes `w` there and `v` on the other
one. -/
def Stay (R : Bool → Q → A → Q → List A → List A → Prop) (d c : Conf Q A) : Prop :=
  ∃ a u r w v, c.2.2.2 c.2.1 = a :: u ∧ R c.2.1 c.2.2.1 a r w v ∧ d.1 = c.1 ∧ d.2.1 = c.2.1 ∧
    d.2.2.1 = r ∧ d.2.2.2 c.2.1 = w ++ u ∧ d.2.2.2 (!c.2.1) = v ++ c.2.2.2 (!c.2.1)

/-- A step that stays, or a switch to the other stack, which costs one. -/
def Step (R : Bool → Q → A → Q → List A → List A → Prop) (Sw : Bool → Q → Q → Prop)
    (d c : Conf Q A) : Prop :=
  Stay R d c ∨ (c.1 = d.1 + 1 ∧ d.2.1 = (!c.2.1) ∧ Sw c.2.1 c.2.2.1 d.2.2.1 ∧ d.2.2.2 = c.2.2.2)

/-- What one stack sees while it is active. -/
def one (R : Bool → Q → A → Q → List A → List A → Prop) (i : Bool) (p : Q) (a : A) (r : Q)
    (w : List A) : Prop := ∃ v, R i p a r w v

variable {R : Bool → Q → A → Q → List A → List A → Prop} {Sw : Bool → Q → Q → Prop}

theorem one_wf (h : WellFounded (Stay R)) (i : Bool) :
    WellFounded (FoothillStack.Step (one R i)) := by
  have key : ∀ c : Conf Q A, c.2.1 = i →
      Acc (FoothillStack.Step (one R i)) (c.2.2.1, c.2.2.2 i) := by
    intro c
    induction c using h.induction with
    | _ c ih =>
      intro hc
      refine ⟨_, ?_⟩
      rintro d ⟨a, u, r, w, h1, ⟨v, h2⟩, rfl⟩
      subst hc
      let W : Bool → List A := fun j => if j = c.2.1 then w ++ u else v ++ c.2.2.2 (!c.2.1)
      have := ih (c.1, c.2.1, r, W) ⟨a, u, r, w, v, h1, h2, rfl, rfl, rfl, by simp [W], by simp [W]⟩
        rfl
      simpa [W] using this
  exact ⟨fun ⟨p, w⟩ => key (0, i, p, fun _ => w) rfl⟩

/-- **Two stacks and at most `c.1` switches: all ranks are below `ω ^ (q * k) * (c.1 + 1)`.** -/
theorem rank_lt [Finite Q] [Finite A] [hwf : IsWellFounded (Conf Q A) (Step R Sw)]
    (c : Conf Q A) : IsWellFounded.rank (Step R Sw) c <
      ω ^ ((Nat.card Q * Nat.card A : ℕ) : Ordinal) * ((c.1 : Ordinal) + 1) := by
  have hstay : WellFounded (Stay R) := Subrelation.wf (fun h => Or.inl h) hwf.wf
  haveI : IsWellFounded _ (Stay R) := ⟨hstay⟩
  haveI hone : ∀ i, IsWellFounded _ (FoothillStack.Step (one R i)) := fun i => ⟨one_wf hstay i⟩
  have h1 : ∀ c : Conf Q A, IsWellFounded.rank (Stay R) c ≤
      IsWellFounded.rank (FoothillStack.Step (one R c.2.1)) (c.2.2.1, c.2.2.2 c.2.1) := by
    intro c
    induction c using hstay.induction with
    | _ c ih =>
      rw [IsWellFounded.rank_eq]
      refine Ordinal.iSup_le fun d => Order.succ_le_of_lt ((ih d.1 d.2).trans_lt ?_)
      obtain ⟨⟨j, i, r', W⟩, a, u, r, w, v, h1, h2, h3, h4, h5, h6, h7⟩ := d
      dsimp only at h3 h4 h5 h6 h7 ⊢
      subst h4 h5
      exact IsWellFounded.rank_lt_of_rel ⟨a, u, r', w, h1, ⟨v, h2⟩, by rw [h6]⟩
  have h2 := measure_le (Step R Sw) (Stay R) (fun c => (c.1 : Ordinal))
    (ω ^ ((Nat.card Q * Nat.card A : ℕ) : Ordinal))
    (fun c => (h1 c).trans_lt (FoothillStack.rank_lt _)) (by
      rintro d c (h | ⟨h, -⟩)
      · obtain ⟨_, _, _, _, _, _, _, h3, -⟩ := id h
        exact .inl ⟨h, by rw [h3]⟩
      · exact .inr (by rw [h]; exact_mod_cast Nat.lt_succ_self _)) c
  refine h2.trans_lt ?_
  rw [mul_add_one]
  gcongr
  exact (h1 c).trans_lt (FoothillStack.rank_lt _)

end LogicUnity.FoothillSwitch


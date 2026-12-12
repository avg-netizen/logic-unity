import LogicUnity.CrossRepo.WindowMachine

/-! An exact raw-pattern target for a proposed literal I-1 translation.
Remove only finitely witnessed rank-neutral steps. Then prove
accessibility of the remaining successor and E calls, and compute rank
from their local ordinal equations. -/
namespace LogicUnity.CrossRepo.Window.Literal
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
private abbrev O := Ordinal.{0}

/-- Finite rank-neutral normalization, without assuming that all raw
patterns terminate under these steps. -/
inductive Silent : Pat → Pat → Prop
  | refl (p : Pat) : Silent p p
  | del {p q : Pat} : Raw.case p = .del → Silent p.dropLast q → Silent p q
  | transient {p q r : Pat} :
      Raw.case p = .M → M p = some q → Silent q r → Silent p r

theorem Silent.rank_iff {p q : Pat} (h : Silent p q) (a : O) :
    HasRankRaw p a ↔ HasRankRaw q a := by
  induction h with
  | refl => exact Iff.rfl
  | del hc _ ih =>
    constructor
    · intro e
      cases e
      case del h r => exact ih.mp r
      all_goals simp_all
    · exact fun r => .del hc (ih.mpr r)
  | transient hc hm _ ih =>
    constructor
    · intro e
      cases e
      case trans h em r =>
        exact ih.mp ((Option.some.inj (em.symm.trans hm)) ▸ r)
      all_goals simp_all
    · exact fun r => .trans hc hm (ih.mpr r)

theorem Silent.calls {p q : Pat} (h : Silent p q) (D : Machine) :
    Relation.ReflTransGen D.Step (.raw q) (.raw p) := by
  induction h with
  | refl => exact .refl
  | @del p q hc _ ih => exact ih.tail (.del (s:=.raw p) hc)
  | @transient p q r hc hm _ ih =>
    exact ih.tail (.trans (s:=.raw p) (q:=.raw q) hc (by simp [Machine.M,hm]))

def Terminal (p : Pat) : Prop :=
  Raw.case p = .zero ∨ Raw.case p = .successor ∨ Raw.case p = .limit

theorem ranked_normalizes {p : Pat} {a : O} (h : HasRankRaw p a) :
    ∃ q, Silent p q ∧ Terminal q := by
  induction h with
  | zero c => exact ⟨_,.refl _,.inl c⟩
  | succ c => exact ⟨_,.refl _,.inr (.inl c)⟩
  | lim _ _ c => exact ⟨_,.refl _,.inr (.inr c)⟩
  | del c _ ih =>
    obtain ⟨q,h,t⟩ := ih
    exact ⟨q,.del c h,t⟩
  | trans c e _ ih =>
    obtain ⟨q,h,t⟩ := ih
    exact ⟨q,.transient c e h,t⟩

/-- The certified stop is independent of the normalization witness. -/
theorem Silent.normal_unique {p q r : Pat} (h : Silent p q) (h' : Silent p r)
    (tq : Terminal q) (tr : Terminal r) : q = r := by
  induction h generalizing r with
  | refl p =>
    cases h'
    case refl => rfl
    all_goals simp_all [Terminal]
  | del c _ ih =>
    cases h'
    case del _ e => exact ih e tq tr
    all_goals simp_all [Terminal]
  | transient c e _ ih =>
    cases h'
    case transient _ u p =>
      have eq := Option.some.inj (u.symm.trans e)
      exact ih (eq ▸ p) tq tr
    all_goals simp_all [Terminal]

/-- Calls that remain after the finite rank-neutral normalization.
No premise claims that an E child's ordinal rank is strictly smaller. -/
inductive CoreCall : Pat → Pat → Prop
  | successor {p : Pat} : Raw.case p = .successor → CoreCall p.dropLast p
  | branch {p q : Pat} (m : ℕ) :
      Raw.case p = .limit → E p (m+1) = some q → CoreCall q p

theorem CoreCall.raw_step {p q : Pat} (h : CoreCall q p) (D : Machine) :
    D.Step (.raw q) (.raw p) := by
  cases h with
  | successor hc => exact .succ (s:=.raw p) hc
  | branch m hc e => exact .lim m hc (by simp [Machine.E,e])

/-- A literal translation may choose a restricted grammar I.
Its normalization paths must be actual raw operations, and every
positive fundamental branch at a normalized limit must exist. -/
structure Normalizer (I : Pat → Prop) where
  normal : Subtype I → Pat
  reduces : ∀ p, Silent p.1 (normal p)
  terminal : ∀ p, Terminal (normal p)
  ready : ∀ p, Raw.case (normal p) = .limit → ∀ m, ∃ q, E (normal p) (m+1) = some q
  closed : ∀ p q, CoreCall q (normal p) → I q

namespace Normalizer
variable {I : Pat → Prop} (N : Normalizer I)

def Calls (q p : Subtype I) : Prop := CoreCall q.1 (N.normal p)

theorem calls_raw {q p : Subtype I} (s : N.Calls q p) (D : Machine) :
    Relation.TransGen D.Step (.raw q.1) (.raw p.1) := by
  exact Relation.TransGen.head' (CoreCall.raw_step s D) ((N.reduces p).calls D)

private theorem acc_trans {α : Type*} {R : α → α → Prop} {x : α}
    (h : Acc R x) : Acc (Relation.TransGen R) x := by
  induction h with
  | intro x _ ih =>
    refine .intro _ ?_
    intro y h
    obtain ⟨z,path,edge⟩ := Relation.TransGen.tail'_iff.mp h
    have ac := ih z edge
    cases path with
    | refl => exact ac
    | tail p e => exact ac.inv (Relation.TransGen.tail' p e)

private theorem acc_of_map {α β : Type*} {R : β → β → Prop} {S : α → α → Prop}
    (f : α → β) (map : ∀ {p q}, S q p → R (f q) (f p))
    {p : α} (a : Acc R (f p)) : Acc S p := by
  suffices ∀ x, Acc R x → ∀ p, f p = x → Acc S p from this _ a _ rfl
  intro x h
  induction h with
  | intro x _ ih =>
    rintro p rfl
    exact .intro p (fun q step => ih _ (map step) _ rfl)

theorem rank_calls_acc {p : Subtype I} {a : O} (h : HasRankRaw p.1 a) : Acc N.Calls p := by
  let D : Machine := ⟨fun _ i _ => i⟩
  exact acc_of_map (fun q : Subtype I => State.raw q.1) (fun e => N.calls_raw e D)
    (acc_trans (Machine.rank_acc (D.rank_of_raw h)))

theorem rank_of_calls_acc {p : Subtype I} (h : Acc N.Calls p) :
    ∃ a, HasRankRaw p.1 a := by
  classical
  induction h with
  | intro p _ ih =>
    have castBack {a : O} (h : HasRankRaw (N.normal p) a) : HasRankRaw p.1 a :=
      ((N.reduces p).rank_iff _).2 h
    rcases N.terminal p with z | succ | lim
    · exact ⟨0,castBack (.zero z)⟩
    · let q : Subtype I := ⟨_,N.closed p _ (.successor succ)⟩
      obtain ⟨a,h⟩ := ih q (.successor succ)
      exact ⟨a+1,castBack (.succ succ h)⟩
    · have child (m : ℕ) : ∃ q a, E (N.normal p) (m+1) = some q ∧ HasRankRaw q a := by
        obtain ⟨q,eq⟩ := N.ready p lim m
        let y : Subtype I := ⟨q,N.closed p q (.branch m lim eq)⟩
        obtain ⟨a,h⟩ := ih y (.branch m lim eq)
        exact ⟨q,a,eq,h⟩
      choose q f hf using child
      exact ⟨_,castBack (.lim f q lim (fun m => (hf m).1) (fun m => (hf m).2))⟩

/-- For normalized literal syntax, structural accessibility is exactly
rank existence, including the possibility of nondecreasing ordinal
values across some limit calls. -/
theorem rank_iff_calls_acc (p : Subtype I) : (∃ a, HasRankRaw p.1 a) ↔ Acc N.Calls p :=
  ⟨fun ⟨_,h⟩ => N.rank_calls_acc h,N.rank_of_calls_acc⟩

/-- A sound syntactic measure certifies all literal ranks in the grammar. -/
theorem ranks_of_measure {β : Type*} {r : β → β → Prop} (wf : WellFounded r)
    (value : Subtype I → β) (decrease : ∀ {p q}, N.Calls q p → r (value q) (value p)) :
    ∀ p : Subtype I, ∃ a, HasRankRaw p.1 a :=
  fun p => N.rank_of_calls_acc (((InvImage.wf value wf).mono (fun _ _ h => decrease h)).apply p)

/-- Comparison with ordinal codes after finite normalization. At a
limit only a pointwise bound and cofinality of child labels are needed;
the expansion indices need not match an external enumeration. -/
structure Values (v : Subtype I → O) : Prop where
  zero : ∀ p, Raw.case (N.normal p) = .zero → v p = 0
  successor : ∀ p (h : Raw.case (N.normal p) = .successor),
    v p = v ⟨(N.normal p).dropLast,N.closed p _ (.successor h)⟩ + 1
  upper : ∀ p (h : Raw.case (N.normal p) = .limit) m q
    (eq : E (N.normal p) (m+1) = some q),
    v ⟨q,N.closed p _ (.branch m h eq)⟩ ≤ v p
  cofinal : ∀ p (h : Raw.case (N.normal p) = .limit) b, b < v p →
    ∃ (m : ℕ) (q : Pat) (eq : E (N.normal p) (m+1) = some q),
      b < v ⟨q,N.closed p _ (.branch m h eq)⟩

private theorem limit_data {p : Pat} {a : O} (c : Raw.case p = .limit)
    (h : HasRankRaw p a) :
    ∃ (f : ℕ → O) (q : ℕ → Pat), a = (⨆ m, f m) ∧
      (∀ m, E p (m+1) = some (q m)) ∧ ∀ m, HasRankRaw (q m) (f m) := by
  cases h
  case lim => exact ⟨_,_,rfl,by assumption,by assumption⟩
  all_goals simp_all

theorem values_of_ranks {v : Subtype I → O}
    (rank : ∀ p, HasRankRaw p.1 (v p)) : N.Values v := by
  have norm (p : Subtype I) : HasRankRaw (N.normal p) (v p) :=
    ((N.reduces p).rank_iff _).1 (rank p)
  refine ⟨?_,?_,?_,?_⟩
  · intro p h
    exact hasRankRaw_unique (norm p) (.zero h)
  · intro p h
    exact hasRankRaw_unique (norm p)
      (.succ h (rank ⟨_,N.closed p _ (.successor h)⟩))
  · intro p h m t eq
    obtain ⟨f,q,vp,ex,hr⟩ := limit_data h (norm p)
    have e := Option.some.inj ((ex m).symm.trans eq)
    subst t
    have vq : v ⟨q m,N.closed p _ (.branch m h eq)⟩ = f m :=
      hasRankRaw_unique (rank ⟨_,N.closed p _ (.branch m h eq)⟩) (hr m)
    rw [vq,vp]
    exact Ordinal.le_iSup f m
  · intro p h b lt
    obtain ⟨f,q,vp,e,hr⟩ := limit_data h (norm p)
    by_contra! no
    apply lt.not_ge
    rw [vp]
    apply Ordinal.iSup_le
    intro m
    have eq : f m = v ⟨q m,N.closed p _ (.branch m h (e m))⟩ :=
      hasRankRaw_unique (hr m) (rank ⟨_,N.closed p _ (.branch m h (e m))⟩)
    rw [eq]
    exact no m _ (e m)

theorem exact_rank {v : Subtype I → O} (laws : N.Values v)
    {p : Subtype I} (h : Acc N.Calls p) : HasRankRaw p.1 (v p) := by
  classical
  induction h with
  | intro p _ ih =>
    apply ((N.reduces p).rank_iff (v p)).2
    rcases N.terminal p with z | succ | lim
    · rw [laws.zero _ z]
      exact .zero z
    · rw [laws.successor _ succ]
      exact .succ succ (ih ⟨_,N.closed p _ (.successor succ)⟩ (.successor succ))
    · choose q eq using N.ready p lim
      let out (m : ℕ) : Subtype I := ⟨q m,N.closed p _ (.branch m lim (eq m))⟩
      let f (m : ℕ) := v (out m)
      have value_eq : (⨆ m, f m) = v p := by
        apply le_antisymm
        · exact Ordinal.iSup_le (fun m => laws.upper p lim m _ (eq m))
        · by_contra! lt
          obtain ⟨m,t,e,hit⟩ := laws.cofinal p lim _ lt
          have ht := Option.some.inj ((eq m).symm.trans e)
          subst t
          exact (not_lt_of_ge (Ordinal.le_iSup f m)) hit
      rw [←value_eq]
      exact .lim f q lim eq (fun m => ih (out m) (.branch m lim (eq m)))

end Normalizer
end LogicUnity.CrossRepo.Window.Literal

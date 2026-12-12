import LogicUnity.Lanes.AstraA6.BOBackDescent

/-! A release adds blank copies after a complete marked tape. Removing
the blanks at the external owner exposes the tape of that same exit,
translated with its caller. A gap switch replaces both witnesses. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}

namespace EscapeSite
variable {s t u v : EscapeSite d n} {five mode : Bool}

theorem fourCap_pre_inj (e : (s.fourCap five).pre = (t.fourCap mode).pre) :
    five = mode ∧ s = t := by
  have same : five = mode := by
    rw [fourCap_pre,fourCap_pre] at e
    have tags := congrArg (fun p : Pat => (p.reverse.take 2).map Prod.snd) e
    cases five <;> cases mode <;>
      simp [fourRows,shiftedFiveSpine,pureAnchorSpine,escapeRollFive,escapeAnchor] at tags ⊢
  subst mode
  refine ⟨rfl,fourCap_injective five (ext_pre_h e ?_)⟩
  rw [fourCap_h,fourCap_h]
  have h := congrArg List.length e
  have vs : (s.fourCap five).v = s.v+4 := by cases five <;> rfl
  have vt : (t.fourCap five).v = t.v+4 := by cases five <;> rfl
  have := (s.fourCap five).size
  have := (t.fourCap five).size
  omega

theorem backed_inj (e : s.backed five = t.backed mode) : five = mode ∧ s = t := by
  have p := congrArg EscapeSite.pre e
  rw [backed_pre,backed_pre] at p
  exact fourCap_pre_inj p

theorem unit_not_backed (u : EscapeSite d n) (five mode : Bool) :
    ¬ Backing mode ((fourFrame five).archivePacket u ⟨[],1⟩) := by
  rintro ⟨a,_,e⟩
  have p := congrArg EscapeSite.pre e
  change ((u.fourCap five).walkPairWord []).olderStems 1 = _ at p
  rw [walkPairWord_nil,olderStems,fixedStemRows,backed_pre,fourCap_pre a] at p
  have tags := congrArg (fun p : Pat => (p.reverse.take 1).map Prod.snd) p
  cases mode <;> simp [fourRows,shiftedFiveSpine,pureAnchorSpine,escapeAnchor] at tags

/-- At the last release, the predecessor of the bare exit itself was
copied. All copy invariants of that predecessor still hold. -/
def ExitCopy (five : Bool) (t : EscapeSite d n) : Prop :=
  ∃ s a : EscapeSite d n, EntriesBounded s.pre ∧
    (s.fourCap five).BareExit (a.fourCap five) ∧ EntriesBounded a.pre ∧ a.Kept t

theorem Kept.trans (h : s.Kept t) (k : t.Kept u) : s.Kept u :=
  k.2.2 _ s.kept_copy h

theorem ExitCopy.transport (h : ExitCopy five t) (k : t.Kept u) : ExitCopy five u := by
  obtain ⟨s,a,b,e,ba,q⟩ := h
  exact ⟨s,a,b,e,ba,q.trans k⟩

theorem ExitCopy.unit_history (h : ExitCopy five t) :
    ∃ (u : EscapeSite d n) (xs : List ArchiveMark),
      EntriesBounded u.pre ∧ (∀ m ∈ xs ++ [⟨[],1⟩], m.Proper) ∧
      (∃ (w : List ℕ) (k : ℕ) (before after : List ArchiveMark),
        w ≠ [] ∧ 0 < k ∧ xs = (⟨w,k⟩ :: before) ++ ⟨[0],0⟩ :: after ∧
        (∀ m ∈ after, m.word = [] ∧ 0 < m.stems)) ∧
      t = (fourFrame five).archiveTape u (xs ++ [⟨[],1⟩]) := by
  obtain ⟨s,a,b,e,_,q⟩ := h
  obtain ⟨xs,proper,marks,eq⟩ := (fourFrame five).bareExit_unit_history s b e
  obtain ⟨u,bu,_,et⟩ := q.2.2 _ ((fourFrame five).tape_copy (xs ++ [ArchiveMark.mk [] 1]) s.kept_copy)
    ⟨s,b,.refl _,fourCap_injective five eq⟩
  exact ⟨u,xs,bu,proper,marks,et⟩

theorem ExitCopy.unit (h : ExitCopy five t) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧
      t = (fourFrame five).archivePacket u ⟨[],1⟩ := by
  obtain ⟨u,xs,b,_,_,e⟩ := h.unit_history
  rw [ArchiveFrame.archiveTape_snoc] at e
  exact ⟨_,(fourFrame five).archiveTape_bound _ _ b,e⟩

/-- Every remaining blank is a complete four-row packet. -/
inductive BackHistory (five : Bool) : EscapeSite d n → Prop
  | marked {t : EscapeSite d n} (h : ExitCopy five t) : BackHistory five t
  | blank {t : EscapeSite d n} (b : EntriesBounded t.pre) (h : BackHistory five t) :
      BackHistory five (t.backed five)

theorem BackHistory.transport (h : BackHistory five s) (k : s.Kept t) :
    BackHistory five t := by
  induction h generalizing t with
  | marked h => exact .marked (h.transport k)
  | @blank a b _ ih =>
    obtain ⟨x,bx,q,rfl⟩ := k.2.2 _ ((fourFrame five).tape_copy [⟨[],0⟩] a.kept_copy)
      ⟨a,b,.refl _,rfl⟩
    exact .blank bx (ih q)

theorem Release.history (r : s.Release five v) (b : EntriesBounded s.pre) :
    BackHistory five v := by
  obtain ⟨z,j,ex,_,_,_,_,_,cp,_⟩ := r
  let F := fourFrame five
  obtain ⟨xs,_,_,rfl⟩ := F.bareExit_unit_history s b ex
  let a := F.archiveTape s (xs ++ [⟨[],1⟩])
  have ba : EntriesBounded a.pre := F.archiveTape_bound _ _ b
  have start : ExitCopy five a := ⟨s,a,b,ex,ba,.refl _⟩
  have copy := F.archiveTape_exact_copy a ba [] 0 j
  simp only [walkPairWord_nil,olderStems,fixedStemRows,List.append_nil] at copy
  let x := F.archiveTape a (List.replicate (2^(j+1)-1) ⟨[],0⟩)
  have p : (v.fourCap five).pre = (x.fourCap five).pre := Option.some.inj (cp.symm.trans copy)
  rw [(fourCap_pre_inj p).2]
  suffices ∀ i : ℕ, BackHistory five (F.archiveTape a (List.replicate i ⟨[],0⟩)) from this _
  intro i
  induction i with
  | zero => exact .marked start
  | succ i ih =>
    rw [List.replicate_succ',F.archiveTape_snoc]
    exact .blank (F.archiveTape_bound _ _ ba) ih

theorem Stage.history (h : u.Stage five false t) (b : u.FourBound) :
    BackHistory five t := by
  cases h with
  | through e r out =>
    obtain ⟨s,bs,_,_,_,eq⟩ := e.four b
    obtain rfl := fourCap_injective five eq
    exact (r.history bs).transport (out.leaf r.bound (kept_copy _) (.refl _)).2

theorem BackHistory.pop (h : BackHistory five (s.backed five)) (eb : EntriesBounded s.pre) :
    BackHistory five s := by
  generalize eq : s.backed five = t at h
  cases h with
  | marked h =>
    obtain ⟨u,_,e⟩ := h.unit
    exact (unit_not_backed u five five ⟨s,eb,(eq.trans e).symm⟩).elim
  | blank _ h => exact (backed_inj eq).2.symm ▸ h

theorem BackStep.history {x y : Bool × EscapeSite d n} (h : BackStep y x)
    (p : BackHistory x.1 x.2) : BackHistory y.1 y.2 := by
  cases h with
  | @direct five s v t q e =>
    cases e with
    | returned out =>
      have kt : v.Kept t := (out.leaf q.bound v.kept_copy (.refl _)).2
      obtain ⟨u,_,_,b,rfl,_,_,kv,_⟩ := q
      exact (p.pop b).transport (kv.trans kt)
  | switch q e _ tail =>
    exact tail.history (fourBound_of_bound (beforeLastThree_bounded _ (e.side_case q.bound).2 _))

/-- Closing a path at the first unavailable blank leaves the translated
predecessor of a genuine four-cap bare exit, including after a switch. -/
theorem BackLeaf.exitCopy {y : Bool × EscapeSite d n} (h : BackLeaf y) :
    ExitCopy y.1 y.2 := by
  obtain ⟨stop,x,⟨u,five,q,e⟩,start,path⟩ := h
  obtain ⟨_,_,_,b,_,stage⟩ := e.source q.bound.1
  have first : BackHistory x.1 x.2 := by
    obtain ⟨a,_,ea⟩ := start
    obtain ⟨c,_,ec⟩ := stage.backing b
    rw [(backed_inj (ea.symm.trans ec)).1]
    exact stage.history b
  have last : BackHistory y.1 y.2 := by
    clear start e stage
    induction path with
    | refl => exact first
    | tail _ step ih => exact ih (step.history first)
  generalize eq : y.2 = t at last
  cases last with
  | marked m => exact eq.symm ▸ m
  | blank b _ => exact (stop ⟨_,b,eq⟩).elim

theorem BackLeaf.unit {y : Bool × EscapeSite d n} (h : BackLeaf y) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧
      y.2 = (fourFrame y.1).archivePacket u ⟨[],1⟩ :=
  h.exitCopy.unit

/-- The original positive run and its outer replacements are preserved
on a translated bounded caller, down to the exact copy multiplicities. -/
theorem BackLeaf.history {y : Bool × EscapeSite d n} (h : BackLeaf y) :
    ∃ (s u : EscapeSite d n) (w : List ℕ) (k : ℕ) (ss ts : List ArchiveMark),
      EntriesBounded s.pre ∧ EntriesBounded u.pre ∧ s.Kept u ∧
      w ≠ [] ∧ 0 < k ∧ ArchiveStemRun w k ss ∧ ArchiveOuterRun w ts ∧
      (s.fourCap y.1).BareExit (((fourFrame y.1).archiveTape s (ss++ts)).fourCap y.1) ∧
      y.2 = (fourFrame y.1).archiveTape u (ss++ts) := by
  obtain ⟨s,a,b,e,_,q⟩ := h.exitCopy
  obtain ⟨w,k,ss,ts,ne,pos,stems,outer,eq⟩ := (fourFrame y.1).bareExit_history s b e
  obtain ⟨u,bu,ku,et⟩ := q.2.2 _ ((fourFrame y.1).tape_copy (ss++ts) s.kept_copy)
    ⟨s,b,.refl _,fourCap_injective y.1 eq⟩
  exact ⟨s,u,w,k,ss,ts,b,bu,ku,ne,pos,stems,outer,by rw [eq] at e; exact e,et⟩

end EscapeSite
end LogicUnity.Lanes.AstraA6

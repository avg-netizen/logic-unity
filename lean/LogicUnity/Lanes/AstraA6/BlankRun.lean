import LogicUnity.Lanes.AstraA6.BOBackDescent

/-! A bare choice leaves a last four-row cap above a finite tape of
unmarked copies. Each complete return consumes one copy. The caller
can move at each return, preserving all its copy invariants. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}

namespace EscapeSite

def blanks (five : Bool) (s : EscapeSite d n) (k : ℕ) :=
  (fourFrame five).archiveTape s (List.replicate k ⟨[],0⟩)

/-- Start at a four-row cap over k further packets. At a full return
with storage left, take an actual bare exit and positive child, then
continue at the last copy over the translated remaining tape. -/
inductive BlankTail (five : Bool) (u : EscapeSite d n) :
    ℕ → EscapeSite d n → Bool → EscapeSite d n → Prop
  | gap {k : ℕ} {s t : EscapeSite d n}
      (e : AfterCap five (blanks five s k) true t) : BlankTail five u k s true t
  | done {s t : EscapeSite d n} (e : AfterCap five s false t) :
      BlankTail five u 0 s false t
  | pop {k : ℕ} {s v z w t : EscapeSite d n} {side : Bool}
      (e : AfterCap five (blanks five s (k+1)) false v)
      (ex : v.BareExit z) (j : ℕ)
      (cp : E (z.olderStemCut 0) (j+1) = some ((blanks five w k).fourCap five).pre)
      (b : EntriesBounded w.pre) (a : u.Kept w) (tail : BlankTail five u k w side t) :
      BlankTail five u (k+1) s side t

def BlankRun (five : Bool) (u : EscapeSite d n) (side : Bool) (v : EscapeSite d n) : Prop :=
  ∃ j : ℕ, BlankTail five u (2^(j+1)-1) u side v

variable {five side : Bool} {u s t v : EscapeSite d n} {k : ℕ}

private theorem blank_succ (five : Bool) (s : EscapeSite d n) (k : ℕ) :
    blanks five s (k+1) = (blanks five s k).backed five := by
  unfold blanks
  rw [List.replicate_succ',ArchiveFrame.archiveTape_snoc]
  rfl

private theorem blank_bound (five : Bool) (k : ℕ) (b : EntriesBounded s.pre) :
    EntriesBounded (blanks five s k).pre :=
  (fourFrame five).archiveTape_bound s _ b

private theorem blank_prefix (five : Bool) (s : EscapeSite d n) (k : ℕ) :
    s.pre <+: (blanks five s k).pre := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    rw [blank_succ,backed_pre,fourCap_pre]
    exact ih.trans (List.prefix_append ..)

private theorem cap_returned (e : AfterCap five s false t) (b : EntriesBounded s.pre) :
    EntriesBounded t.pre ∧ s.Kept t := by
  cases e with
  | returned out => exact out.leaf b s.kept_copy (.refl _)

private theorem cap_gap_prefix (e : AfterCap five s true t) (b : EntriesBounded s.pre) :
    s.pre <+: t.pre := by
  cases e with
  | gap =>
    rw [cap_pre]
    exact List.prefix_append ..
  | returned out =>
    obtain ⟨_,_,_,_,path⟩ := out
    exact path.carries b (Kept.refl _) (fun _ p => p.2.1)

private theorem blank_leaf (h : BlankTail five u k s side v)
    (b : EntriesBounded s.pre) (a : u.Kept s) :
    EntriesBounded v.pre ∧ u.pre <+: v.pre ∧ (if side then five = true else u.Kept v) := by
  induction h with
  | @gap k s t e =>
    have B := blank_bound five k b
    obtain ⟨mode,bt⟩ := e.side_case B
    exact ⟨bt,a.2.1.trans ((blank_prefix five s k).trans (cap_gap_prefix e B)),mode⟩
  | done e =>
    obtain ⟨bt,keep⟩ := cap_returned e b
    exact ⟨bt,a.2.1.trans keep.2.1,keep.2.2 _ u.kept_copy a⟩
  | pop _ _ _ _ bw aw _ ih => exact ih bw aw

theorem BlankRun.leaf (h : BlankRun five u side v) (b : EntriesBounded u.pre) :
    EntriesBounded v.pre ∧ (if side then five = true else u.Kept v) := by
  obtain ⟨_,p⟩ := h
  obtain ⟨bv,_,a⟩ := blank_leaf p b (.refl _)
  exact ⟨bv,a⟩

theorem BlankRun.carries (h : BlankRun five u side v) (b : EntriesBounded u.pre) :
    u.pre <+: v.pre := by
  obtain ⟨_,p⟩ := h
  exact (blank_leaf p b (.refl _)).2.1

private theorem blank_cap_iff (five : Bool) (b : EntriesBounded s.pre) :
    (∃ a, HasRankRaw (s.fourCap five).pre a) ↔
      ∀ side t, AfterCap five s side t → LeafRank side t := by
  apply Iff.trans _ (afterCap_iff five b)
  cases five
  · exact exists_congr fun _ => moves_rank_iff s.four_pure_normalizes
  · exact exists_congr fun _ => moves_rank_iff s.four_shifted_five_normalizes

private theorem blank_pop (e : AfterCap five (blanks five s (k+1)) false v)
    (b : EntriesBounded s.pre) (a : u.Kept s) {z : EscapeSite d n}
    (ex : v.BareExit z) (j : ℕ) :
    ∃ w : EscapeSite d n, EntriesBounded w.pre ∧ u.Kept w ∧
      E (z.olderStemCut 0) (j+1) = some ((blanks five w k).fourCap five).pre := by
  let F := fourFrame five
  let xs := List.replicate k (ArchiveMark.mk [] 0)
  have C := F.tape_copy xs u.kept_copy
  have keep := (cap_returned e (blank_bound _ _ b)).2
  rw [blank_succ] at keep
  obtain ⟨_,bp,ip,rfl⟩ := keep.2.2 _ (F.tape_copy [⟨[],0⟩] C)
    ⟨_,blank_bound five k b,⟨s,b,a,rfl⟩,rfl⟩
  obtain ⟨_,_,⟨w,bw,aw,rfl⟩,cp⟩ := F.archivePacket_return _ ⟨[],0⟩ C bp ip ex j
  change E _ _ = some ((blanks five w k).backed five).pre at cp
  rw [backed_pre] at cp
  exact ⟨w,bw,aw,cp⟩

private theorem blank_tail_iff (five : Bool) (k : ℕ)
    (b : EntriesBounded s.pre) (a : u.Kept s) :
    (∃ r, HasRankRaw ((blanks five s k).fourCap five).pre r) ↔
      ∀ side v, BlankTail five u k s side v → LeafRank side v := by
  classical
  induction k generalizing s with
  | zero =>
    rw [blank_cap_iff five (blank_bound five 0 b)]
    constructor
    · intro all side v h
      cases h with
      | gap e => exact all _ _ e
      | done e => exact all _ _ e
    · rintro all (_|_) t e
      · exact all _ _ (.done e)
      · exact all _ _ (.gap e)
  | succ k ih =>
    have B := blank_bound five (k+1) b
    rw [blank_cap_iff five B]
    constructor
    · intro all side v h
      cases h with
      | gap e => exact all _ _ e
      | pop e ex j cp bw aw tail =>
        have bv := (cap_returned e B).1
        obtain ⟨_,r⟩ := (anchor_continuation_rank_iff_bareExit _ bv).mp (all _ _ e) _ ex
        obtain ⟨r',_,child⟩ := below_E j (olderStemCut_case _ 0) cp r
        exact (ih bw aw).mp ⟨r',child⟩ _ _ tail
    · rintro all (_|_) v e
      · apply (anchor_continuation_rank_iff_bareExit _ (cap_returned e B).1).mpr
        intro z ex
        have children (j : ℕ) :
            ∃ q r, E (z.olderStemCut 0) (j+1) = some q ∧ HasRankRaw q r := by
          obtain ⟨w,bw,aw,cp⟩ := blank_pop e b a ex j
          obtain ⟨r,h⟩ := (ih bw aw).mpr fun _ _ tail => all _ _ (.pop e ex j cp bw aw tail)
          exact ⟨_,r,cp,h⟩
        choose q f H using children
        exact ⟨_,HasRankRaw.lim f q (z.olderStemCut_case 0) (fun j => (H j).1) (fun j => (H j).2)⟩
      · exact all _ _ (.gap e)

/-- A bare limit choice creates precisely the unmarked copies indexed
by the run. No side obligation is omitted at an intermediate cap. -/
theorem blank_iff (five : Bool) (u : EscapeSite d n) (b : EntriesBounded u.pre) :
    (∃ a, HasRankRaw ((u.fourCap five).olderStemCut 0) a) ↔
      ∀ side v, BlankRun five u side v → LeafRank side v := by
  classical
  let q := fun j : ℕ => ((blanks five u (2^(j+1)-1)).fourCap five).pre
  have cp (j : ℕ) : E ((u.fourCap five).olderStemCut 0) (j+1) = some (q j) := by
    have e := (fourFrame five).archiveTape_exact_copy u b [] 0 j
    simp only [walkPairWord_nil,olderStems,fixedStemRows,List.append_nil] at e
    exact e
  constructor
  · rintro ⟨_,r⟩ side v ⟨j,h⟩
    obtain ⟨a,_,c⟩ := below_E j ((u.fourCap five).olderStemCut_case 0) (cp j) r
    exact (blank_tail_iff five _ b (.refl _)).mp ⟨a,c⟩ _ _ h
  · intro all
    have children (j : ℕ) : ∃ a, HasRankRaw (q j) a :=
      (blank_tail_iff five (2^(j+1)-1) b (.refl _)).mpr fun _ _ h => all _ _ ⟨j,h⟩
    choose f H using children
    exact ⟨_,HasRankRaw.lim f q ((u.fourCap five).olderStemCut_case 0) cp H⟩

end EscapeSite
end LogicUnity.Lanes.AstraA6

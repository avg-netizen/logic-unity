import LogicUnity.Lanes.AstraA9.Shape
import LogicUnity.Lanes.AstraA7.BO

/-! Split the one-row frontier. In fact the cap test follows from the
pair part of the other test, using the provenance of every cap. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawLiteralReach
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.floor_bo)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H B : Pat} {r : R} {x y z i j k : ℕ}

/-- The last row is a W4 entry or pair, a W5 root or a W6 node. -/
def SmallClosure : Prop :=
  ∀ (P : Pat) (r : R), Book P → Line P r → Under Floor.F (P++[r]) →
    Raw.case (P++[r])=.M → Ranked P → Ranked (P++[r])

/-- A terminal W7 in its unique position after a root and a node. -/
def CapClosure : Prop :=
  ∀ (P : Pat) (x y z i : ℕ), Book P → P.length+1=i → Live P (.level x y z) →
    let H := frame P x y z i
    let X := H++[w7 x y z i]
    Under Floor.F X → Raw.case X=.M → Ranked H → Ranked X

theorem ranked_pre (g : G P) (p : P <+: Q) (r : Ranked Q) : Ranked P := by
  obtain ⟨α,a⟩ := r
  obtain ⟨β,_,s⟩ := rank_prefix g.stable g.valid.base_len a p
  exact ⟨β,s⟩

theorem ranked_under (r : Ranked Floor.F) (h : Under Floor.F P) : Ranked P := by
  induction h with
  | self => exact r
  | pre h p b ih => exact ranked_pre ((under_floor _ h).pre p b) p ih
  | step _ s ih => exact ranked_on_call s ih

theorem floor_iff : Ranked Floor.F ↔ SmallClosure ∧ CapClosure := by
  constructor
  · intro r
    exact ⟨fun _ _ _ _ h _ _ => ranked_under r h,fun _ _ _ _ _ _ _ _ h _ _ => ranked_under r h⟩
  rintro ⟨small,cap⟩
  apply ranked_of_under floor_book.valid floor_book.stable
  intro X h _ _ c r
  cases under_floor X h with
  | plain b =>
    cases b with
    | base => simp [Raw.case,base] at c
    | snoc p l =>
      rw [List.dropLast_concat] at r
      exact small _ _ p l h c r
  | cap p e l =>
    rw [List.dropLast_concat] at r
    exact cap _ _ _ _ _ p e l h c r

/-- Any cap below the floor is the actual child of a pair below the floor. -/
theorem origin (h : Under Floor.F Q) :
    Book Q ∨ ∃ P, Under Floor.F P ∧ Result P Q := by
  induction h with
  | self => exact .inl floor_book
  | @pre Y Z h p b ih =>
    by_cases e : Z=Y
    · exact e.symm ▸ ih
    exact .inl ((under_floor _ h).strict p b e)
  | step h s _ => exact .inr ⟨_,h,(under_floor _ h).result s⟩

theorem pair_case (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    Raw.case (P++[w5 x y z i]++[w4 z i (i+1)])=.M := by
  have d := p.size
  have n : (P++[w5 x y z i]).length≠1 := by simp only [List.length_append,List.length_singleton]; omega
  have m : (P++[w5 x y z i]++[w4 z i (i+1)]).length≠2 := by
    simp only [List.length_append,List.length_singleton]; omega
  rw [Raw.case,if_neg m,pair_copy p l e,if_neg (by simp)]
  rw [w4,kind_concat n]
  simp

theorem cap_of_small (s : SmallClosure) : CapClosure := by
  intro P x y z i p e l H X h c r
  have no : ¬ Book X := by
    intro b
    have bad := (b.unsnoc (frame_book p l e).size).2
    cases bad
  obtain ⟨U,u,o⟩ := (origin h).resolve_left no
  generalize eq : X=Y at o
  cases o with
  | plain b => exact (no (eq.symm ▸ b)).elim
  | @formed V a b d n v f t =>
    have cp := pair_case v t f
    have w := v.snoc (.root f t)
    have old : Ranked (V++[w5 a b d n]) := by
      have he : H=frame V a b d n := (List.append_singleton_inj.mp eq).1
      exact ranked_pre (.plain w) (List.prefix_append ..) (he ▸ r)
    have pair := s _ _ w (.pair (by simp only [List.length_append,List.length_singleton,f])
      ⟨V,a,b,rfl⟩) u cp old
    apply ranked_on_call _ pair
    exact ⟨0,by rw [rawStep,cp]; exact M_pair v t f⟩

theorem floor_iff_small : Ranked Floor.F ↔ SmallClosure :=
  floor_iff.trans ⟨And.left,fun s => ⟨s,cap_of_small s⟩⟩

theorem bo_iff_small : Ranked Named.bo ↔ SmallClosure :=
  Iff.trans (show Ranked Named.bo ↔ Ranked Floor.F from
    exists_congr fun α => (Floor.floor_bo α).symm) floor_iff_small

end LogicUnity.Lanes.AstraA9

#print axioms LogicUnity.Lanes.AstraA9.closed
#print axioms LogicUnity.Lanes.AstraA9.under_floor
#print axioms LogicUnity.Lanes.AstraA9.floor_shape
#print axioms LogicUnity.Lanes.AstraA9.Triple.read
#print axioms LogicUnity.Lanes.AstraA9.width_bound
#print axioms LogicUnity.Lanes.AstraA9.M_entry
#print axioms LogicUnity.Lanes.AstraA9.M_pair
#print axioms LogicUnity.Lanes.AstraA9.M_w5
#print axioms LogicUnity.Lanes.AstraA9.M_w6
#print axioms LogicUnity.Lanes.AstraA9.M_w7
#print axioms LogicUnity.Lanes.AstraA9.floor_iff
#print axioms LogicUnity.Lanes.AstraA9.cap_of_small
#print axioms LogicUnity.Lanes.AstraA9.floor_iff_small
#print axioms LogicUnity.Lanes.AstraA9.bo_iff_small

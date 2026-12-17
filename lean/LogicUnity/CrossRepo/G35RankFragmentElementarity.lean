import LogicUnity.CrossRepo.ReflectionOverlapConstructionBarrier
namespace LogicUnity.CrossRepo.G35RankFragmentElementarity
open ReflectionCertificates
open DiagramRecursion (Point Data Map)
open DiagramGame DiagramElementaryGame
open Ordinal Order

theorem virtual_test_of_map {X : Type*} [LinearOrder X] [WellFoundedLT X]
    {R : Data X} {a e c : X} {xs : List X} {l : ℕ} {high : Bool}
    (f : Map R e c high) (pins : ∀ x, DiagramVirtual.allowed a xs l x (Map.fn f x)) :
    DiagramVirtual.Test (DiagramRecursion.view R e high) (DiagramRecursion.view R c high) a xs l := by
  unfold DiagramVirtual.Test DiagramVirtual.request
  letI := DiagramLanguage.structureOf (DiagramRecursion.view R e high)
  letI := DiagramLanguage.structureOf (DiagramRecursion.view R c high)
  exact (not_losing_iff_supported ..).2 ⟨_,support_of_map f pins,by simp⟩

theorem virtual_five_of_rank_map {a e c : Ordinal.{0}}
    (ae : a+1 < e) (ec : e+1 < c)
    (f : Map DiagramVirtual.Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (Map.fn f x).val = x.val)
    (hit : (Map.fn f ⟨a,(lt_add_one a).le.trans ae.le⟩).val = e)
    (hitSucc : (Map.fn f ⟨a+1,ae.le⟩).val = e+1)
    (cap : (Map.fn f ⟨e,show e ≤ e from le_rfl⟩).val = c) :
    DiagramVirtual.Fact [a,a+1,e,e+1,c] 2 := by
  have aa := lt_add_one a
  have ee := lt_add_one e
  have sorted : ([a,a+1,e,e+1,c] : List Ordinal).Pairwise (· < ·) := by
    simp [List.pairwise_cons,aa,ee,ae,ec,aa.trans ae,ae.trans ee,ee.trans ec,
      aa.trans (ae.trans ee),ae.trans (ee.trans ec),aa.trans (ae.trans (ee.trans ec))]
  apply (DiagramVirtual.virtual_fact_iff_candidate
    (show ([a,a+1,e,e+1,c] : List Ordinal).getLast? = some c from rfl)).2
  change DiagramVirtual.Candidate DiagramVirtual.Fact c [a,a+1,e,e+1,c] 2 true
  refine ⟨⟨sorted,by decide,by simp⟩,by simp,a,e,rfl,rfl,ee.trans ec,?_⟩
  apply virtual_test_of_map f
  intro x
  refine ⟨fixed x,?_ ,?_⟩
  · intro i y sx sy
    have idx := (List.getElem?_eq_some_iff.mp sy).1
    have le : i < 3 := by simp only [List.length_cons,List.length_nil] at idx; omega
    interval_cases i
    · have xx : x = ⟨a, (lt_add_one a).le.trans ae.le⟩ := Subtype.ext (Option.some.inj sx.symm)
      exact (congrArg (fun p : Point e => (Map.fn f p).val) xx).trans (hit.trans (Option.some.inj sy))
    · have xx : x = ⟨a+1, ae.le⟩ := Subtype.ext (Option.some.inj sx.symm)
      exact (congrArg (fun p : Point e => (Map.fn f p).val) xx).trans (hitSucc.trans (Option.some.inj sy))
    · have xx : x = ⟨e, show e ≤ e from le_rfl⟩ := Subtype.ext (Option.some.inj sx.symm)
      exact (congrArg (fun p : Point e => (Map.fn f p).val) xx).trans (cap.trans (Option.some.inj sy))
  · intro ex
    exact (congrArg (fun p : Point e => (Map.fn f p).val) (Subtype.ext ex)).trans cap

theorem countable_five_of_rank_map {a e c : Ordinal.{0}}
    (ae : a+1 < e) (ec : e+1 < c)
    (f : Map DiagramVirtual.Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (Map.fn f x).val = x.val)
    (hit : (Map.fn f ⟨a,(lt_add_one a).le.trans ae.le⟩).val = e)
    (hitSucc : (Map.fn f ⟨a+1,ae.le⟩).val = e+1)
    (cap : (Map.fn f ⟨e,show e ≤ e from le_rfl⟩).val = c) :
    ∃ xs : List Ordinal.{0}, xs.length = 5 ∧ DiagramRecursion.Fact xs 2 ∧
      ∃ roof < DiagramRecursion.CountableNativeCuts.Ω, xs.getLast? = some roof := by
  apply (DiagramRecursion.OverlapConstructionBarrier.countable_native_iff_virtual 5 2 (by decide)).mp
  exact ⟨[a,a+1,e,e+1,c],rfl,virtual_five_of_rank_map ae ec f fixed hit hitSucc cap⟩

universe u
/-- Model-portable rejecting certificate: every quantifier after the witnesses
ranges over the actual arena sets. Well-foundedness is external ordinal <. -/
def HasOrdinalObstruction {S Q R : Type u} (G : Arena S Q R) (s : S) : Prop :=
  ∃ (W : Set S) (rank : S → Ordinal.{u}), s∈W ∧
    ∀ t∈W, G.legal t → ∃ q, ∀ r, G.legal (G.move t q r) →
      G.move t q r ∈ W ∧ rank (G.move t q r) < rank t

theorem losing_iff_ordinal_obstruction {S Q R : Type u} (G : Arena S Q R) (s : S) :
    Losing G s ↔ HasOrdinalObstruction G s := by
  constructor
  · intro hs
    classical
    let bound (t : S) : Ordinal.{u} :=
      if h : Losing G t then wellFounded_lt.min {a | ByRank G a t} (rank_of_losing h) else 0
    have min_has (t : S) (h : Losing G t) : ByRank G (bound t) t := by
      unfold bound
      rw [dif_pos h]
      exact (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)).prop_min
        (rank_of_losing h)
    have min_le (t : S) (b : Ordinal.{u}) (h : ByRank G b t) : bound t ≤ b := by
      unfold bound
      rw [dif_pos (losing_of_rank h)]
      exact le_of_not_gt ((wellFounded_lt : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)).not_lt_min
        {a | ByRank G a t} h)
    refine ⟨{t | Losing G t},bound,hs,?_⟩
    intro t ht good
    rcases (byRank_iff G (bound t) t).1 (min_has t ht) with bad | ⟨q,ans⟩
    · exact (bad good).elim
    · refine ⟨q,fun r _ => ?_⟩
      obtain ⟨b,hb,h⟩ := ans r
      exact ⟨losing_of_rank h,(min_le _ _ h).trans_lt hb⟩
  · rintro ⟨W,f,hs,h⟩
    exact (Obstruction.losing
      { marked := W, below := fun x y => f x < f y,
        wf := InvImage.wf _ wellFounded_lt, trap := h }) _ hs

theorem exactly_one_portable_outcome {S Q R : Type u} (G : Arena S Q R) (s : S) :
    (∃ W, Supports G W ∧ s∈W) ↔ ¬ HasOrdinalObstruction G s := by
  rw [← not_losing_iff_supported, losing_iff_ordinal_obstruction]

end LogicUnity.CrossRepo.G35RankFragmentElementarity

#print axioms LogicUnity.CrossRepo.G35RankFragmentElementarity.virtual_test_of_map
#print axioms LogicUnity.CrossRepo.G35RankFragmentElementarity.virtual_five_of_rank_map
#print axioms LogicUnity.CrossRepo.G35RankFragmentElementarity.countable_five_of_rank_map
#print axioms LogicUnity.CrossRepo.G35RankFragmentElementarity.losing_iff_ordinal_obstruction
#print axioms LogicUnity.CrossRepo.G35RankFragmentElementarity.exactly_one_portable_outcome

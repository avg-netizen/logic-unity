import LogicUnity.CrossRepo.ReflectionSuccessorMasks

/-! The first native moving roof is definable as the first
four-pin step-two roof. Both masks preserve its entire prefix. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FourPinLandmark

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary MultipleHeadLandmark CountableNativeMotion SuccessorMasks
abbrev O := Ordinal.{0}

def FourRoof (c : O) : Prop := ∃ a x b, Fact [a,x,b,c] 2
def fourRoof : Unary :=
  (BoundedFormula.rel (Symbol.row 4 2)
    ![.var (.inr 1),.var (.inr 2),.var (.inr 3),.var (.inr 0)] :
      language.BoundedFormula Empty 4).ex.ex.ex

def firstFour : Unary := fourRoof ⊓ (earlier fourRoof).not

theorem four_realize {c : O} {high : Bool} (z : Point c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) fourRoof Empty.elim z ↔
      ∃ a x b : Point c, view Fact c high [a,x,b,z] 2 := by
  letI := structureOf (view Fact c high)
  unfold fourRoof Holds
  simp only [BoundedFormula.realize_ex]
  constructor
  · rintro ⟨a,x,b,h⟩; exact ⟨a,x,b,h⟩
  · rintro ⟨a,x,b,h⟩; exact ⟨a,x,b,h⟩

theorem roof_view4 {c : O} (high : Bool) (z : Point c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) fourRoof Empty.elim z ↔
      z.val<c ∧ FourRoof z.val := by
  rw [four_realize]
  constructor
  · rintro ⟨a,x,b,p,m⟩
    have zc : z.val<c := by rcases m with h|h; exact h _ (by simp); omega
    exact ⟨zc,a.val,x.val,b.val,p⟩
  · rintro ⟨zc,a,x,b,p⟩
    have inc := (fact_shape p).1.1
    have za := (List.pairwise_cons.mp inc).1 z.val (by simp)
    have zx := (List.pairwise_cons.mp inc.of_cons).1 z.val (by simp)
    have zb := (List.pairwise_cons.mp inc.of_cons.of_cons).1 z.val (by simp)
    refine ⟨⟨a,(za.trans zc).le⟩,⟨x,(zx.trans zc).le⟩,⟨b,(zb.trans zc).le⟩,p,Or.inl ?_⟩
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    exacts [za.trans zc,zx.trans zc,zb.trans zc,zc]

theorem first_view4 {c d : O} {high : Bool} (dc : d<c) (yes : FourRoof d)
    (no : ∀ z<d, ¬FourRoof z) (x : Point c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) firstFour Empty.elim x ↔ x.val=d := by
  letI := structureOf (view Fact c high)
  unfold firstFour Holds
  rw [BoundedFormula.realize_inf,BoundedFormula.realize_not]
  change (Holds fourRoof Empty.elim x ∧ ¬ Holds (earlier fourRoof) Empty.elim x) ↔ _
  rw [earlier_realize (view Fact c high),roof_view4]
  constructor
  · rintro ⟨⟨xc,p⟩,h⟩
    rcases lt_trichotomy x.val d with lt|eq|gt
    · exact (no _ lt p).elim
    · exact eq
    · exact (h ⟨⟨d,dc.le⟩,gt,(roof_view4 high _).mpr ⟨dc,yes⟩⟩).elim
  · intro eq
    refine ⟨⟨eq.trans_lt dc,eq.symm ▸ yes⟩,?_⟩
    rintro ⟨y,yx,p⟩
    exact no y.val ((show y.val<x.val from yx).trans_eq eq) ((roof_view4 high y).mp p).2

theorem sentence_view4 {c : O} (high : Bool) :
    @Sentence.Realize language (Point c) (structureOf (view Fact c high)) (fourRoof.ex) ↔
      ∃ z<c, FourRoof z := by
  letI : language.Structure (Point c) := structureOf (view Fact c high)
  unfold Sentence.Realize Formula.Realize
  rw [BoundedFormula.realize_ex]
  have h (z : Point c) : fourRoof.Realize default (Fin.snoc default z) ↔
      z.val<c ∧ FourRoof z.val := by
    have eq : Fin.snoc (default : Fin 0 → Point c) z=fun _ => z := by
      funext i
      exact Fin.lastCases (Fin.snoc_last _ _) (fun k => Fin.elim0 k) i
    rw [eq]
    exact roof_view4 high z
  constructor
  · rintro ⟨z,p⟩; exact ⟨z.val,(h z).mp p⟩
  · rintro ⟨z,zc,p⟩; exact ⟨⟨z,zc.le⟩,(h ⟨z,zc.le⟩).mpr ⟨zc,p⟩⟩

theorem source_after {e c d : O} {high : Bool} (dc : d<c) (yes : FourRoof d)
    (no : ∀ z<d, ¬FourRoof z) (g : Map Fact e c high) : d<e := by
  by_contra! le
  have transfer := @ElementaryEmbedding.map_sentence language (Point e) (Point c)
    (structureOf (view Fact e high)) (structureOf (view Fact c high)) g fourRoof.ex
  obtain ⟨z,ze,mz⟩ := (sentence_view4 high).mp
    (transfer.mpr ((sentence_view4 high).mpr ⟨d,dc,yes⟩))
  exact no z (ze.trans_le le) mz

theorem fixes_roof {e c d : O} {high : Bool} (dc : d<c) (yes : FourRoof d)
    (no : ∀ z<d, ¬FourRoof z) (g : Map Fact e c high) :
    (g.fn ⟨d,(source_after dc yes no g).le⟩).val=d := by
  have de := source_after dc yes no g
  exact fixed_of_unique_test g de.le firstFour ((first_view4 de yes no _).mpr rfl)
    (fun x p => (first_view4 dc yes no x).mp p)

theorem fixes_to_successor {e c b : O} {high : Bool} (dc : b+1<c) (yes : FourRoof (b+1))
    (no : ∀ z<b+1, ¬FourRoof z) (g : Map Fact e c high) :
    ∀ x : Point e, x.val≤b+1 → (g.fn x).val=x.val := by
  have de := source_after dc yes no g
  let D : Point e := ⟨b+1,de.le⟩
  let B : Point e := ⟨b,(lt_add_one b).le.trans de.le⟩
  have fd : (g.fn D).val=b+1 := fixes_roof dc yes no g
  have fb : (g.fn B).val=b := by
    have h := CriticalClip.successor_map g (show B.val+1=D.val from rfl)
    rw [fd] at h
    rw [←succ_eq_add_one,←succ_eq_add_one] at h
    exact le_antisymm (succ_le_succ_iff.mp h.le) (succ_le_succ_iff.mp h.ge)
  intro x xd
  by_contra! moved
  obtain ⟨a,⟨ae,m⟩,least⟩ := (wellFounded_lt (α:=O)).has_min
    {a | ∃ ae : a<e, (g.fn ⟨a,ae.le⟩).val≠a} ⟨x.val,xd.trans_lt de,moved⟩
  have le : a≤x.val := le_of_not_gt (fun lt => least x.val ⟨xd.trans_lt de,moved⟩ lt)
  have ab : a<b := by
    rcases lt_or_eq_of_le (le.trans xd) with h|h
    · have lb := lt_add_one_iff.mp h
      refine lt_of_le_of_ne lb ?_
      intro q; subst a
      exact m fb
    · subst a; exact (m fd).elim
  have fix (y : Point e) (ya : y.val<a) : (g.fn y).val=y.val := by
    by_contra! h
    exact least y.val ⟨ya.trans ae,h⟩ ya
  have move := lt_of_le_of_ne (LimitSource.point_le_image g ⟨a,ae.le⟩) (Ne.symm m)
  have clip := balanced_clip_either ae g fix move
  have upper : (g.fn ⟨a,ae.le⟩).val<b := by
    rw [←fb]
    exact (Clipping.map_lt g _ _).mpr ab
  exact no _ ((add_one_le_iff.mpr upper).trans_lt (lt_add_one _)) ⟨a,a+1,_,clip⟩

theorem first_moving_is_first_four :
    ∃ b : O, b+1<CountableNativeCuts.Ω ∧ MovingRoof (b+1) ∧ FourRoof (b+1) ∧
      (∀ z<b+1, ¬MovingRoof z) ∧ (∀ z<b+1, ¬FourRoof z) ∧
      ∀ {e c : O} {high : Bool}, b+1<c → ∀ g : Map Fact e c high,
        b+1<e ∧ ∀ x : Point e, x.val≤b+1 → (g.fn x).val=x.val := by
  obtain ⟨d,dΩ,md,no,_⟩ := first_countable_moving_roof
  obtain ⟨xs,l,last,f,wide⟩ := md
  obtain ⟨a,head⟩ : ∃ a, xs.head?=some a := by
    cases xs with
    | nil => simp at wide
    | cons a rest => exact ⟨a,rfl⟩
  obtain ⟨_,_,b,_,eq,br⟩ := FirstMovingShape.first_shape no f head last wide
  subst d
  have no4 (z : O) (lt : z<b+1) : ¬FourRoof z := by
    rintro ⟨a,x,b,p⟩
    exact no z lt ⟨[a,x,b,z],2,rfl,p,by change 3<4; decide⟩
  have yes : FourRoof (b+1) := ⟨a,a+1,b,br⟩
  exact ⟨b,dΩ,⟨xs,l,last,f,wide⟩,yes,no,no4,
    fun dc g => ⟨source_after dc yes no4 g,fixes_to_successor dc yes no4 g⟩⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FourPinLandmark

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FourPinLandmark.first_moving_is_first_four

import LogicUnity.CrossRepo.ReflectionAdjoinTripleCap

/-! The first repeated-head roof is a canonical elementary landmark. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RepeatedRoofLandmark

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary TripleLimitSource
abbrev O := Ordinal.{0}

def repeatedRoof : Unary :=
  (BoundedFormula.rel (Symbol.row 3 2) ![.var (.inr 1),.var (.inr 2),.var (.inr 3)] ⊓
      BoundedFormula.rel (Symbol.row 3 2) ![.var (.inr 1),.var (.inr 2),.var (.inr 0)] ⊓
      BoundedFormula.rel Symbol.lt ![.var (.inr 3),.var (.inr 0)] :
        language.BoundedFormula Empty 4).ex.ex.ex

def earlierRoof : Unary :=
  (BoundedFormula.rel (Symbol.row 3 2) ![.var (.inr 1),.var (.inr 2),.var (.inr 3)] ⊓
      BoundedFormula.rel (Symbol.row 3 2) ![.var (.inr 1),.var (.inr 2),.var (.inr 4)] ⊓
      BoundedFormula.rel Symbol.lt ![.var (.inr 3),.var (.inr 4)] ⊓
      BoundedFormula.rel Symbol.lt ![.var (.inr 4),.var (.inr 0)] :
        language.BoundedFormula Empty 5).ex.ex.ex.ex

def firstRoof : Unary := repeatedRoof ⊓ earlierRoof.not

theorem repeated_realize {c : O} {high : Bool} (z : Point c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) repeatedRoof Empty.elim z ↔
      ∃ a x y : Point c, (view Fact c high [a,x,y] 2 ∧ view Fact c high [a,x,z] 2) ∧ y<z := by
  letI := structureOf (view Fact c high)
  unfold repeatedRoof Holds
  simp only [BoundedFormula.realize_ex,BoundedFormula.realize_inf]
  constructor
  · rintro ⟨a,x,y,h⟩; exact ⟨a,x,y,h⟩
  · rintro ⟨a,x,y,h⟩; exact ⟨a,x,y,h⟩

theorem earlier_realize {c : O} {high : Bool} (z : Point c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) earlierRoof Empty.elim z ↔
      ∃ a x y w : Point c, ((view Fact c high [a,x,y] 2 ∧ view Fact c high [a,x,w] 2) ∧ y<w) ∧ w<z := by
  letI := structureOf (view Fact c high)
  unfold earlierRoof Holds
  simp only [BoundedFormula.realize_ex,BoundedFormula.realize_inf]
  constructor
  · rintro ⟨a,x,y,w,h⟩; exact ⟨a,x,y,w,h⟩
  · rintro ⟨a,x,y,w,h⟩; exact ⟨a,x,y,w,h⟩

theorem first_view {c : O} {high : Bool} (tc : triple<c) (z : Point c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) firstRoof Empty.elim z ↔
    z.val=triple := by
  letI := structureOf (view Fact c high)
  change _ ↔ _
  unfold firstRoof Holds
  rw [BoundedFormula.realize_inf,BoundedFormula.realize_not]
  change (Holds repeatedRoof Empty.elim z ∧ ¬ Holds earlierRoof Empty.elim z) ↔ _
  rw [repeated_realize,earlier_realize]
  have exists3 :
      ∃ a x y : Point c,
        (view Fact c high [a,x,y] 2 ∧ view Fact c high [a,x,⟨triple,tc.le⟩] 2) ∧
          y < (⟨triple,tc.le⟩ : Point c) := by
    -- Use the literal witnesses, so the last coordinate is the named roof.
    let a : Point c := ⟨AllFiniteScales.limit,limit_lt_triple.le.trans tc.le⟩
    have xu := FivePieceBraces.infinite_uv
    let x : Point c := ⟨AllFiniteScales.limit+1,xu.le.trans (target_lt_triple.le.trans tc.le)⟩
    let y : Point c := ⟨FirstDoubleLimit.target,target_lt_triple.le.trans tc.le⟩
    refine ⟨a,x,y,⟨⟨AdjoinNativeCap.first_infinite_wave,Or.inl ?_⟩,
      ⟨AdjoinTripleCap.first_repeated_head,Or.inl ?_⟩⟩,target_lt_triple⟩
    · intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl
      exacts [limit_lt_triple.trans tc,xu.trans (target_lt_triple.trans tc),target_lt_triple.trans tc]
    · intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl
      exacts [limit_lt_triple.trans tc,xu.trans (target_lt_triple.trans tc),tc]
  constructor
  · rintro ⟨⟨a,x,y,⟨p,q⟩,lt⟩,none⟩
    rcases lt_trichotomy z.val triple with lo|eq|hi
    · exact ((ne_of_lt (show y.val<z.val from lt))
        (no_shared_head_below ((show y.val<z.val from lt).trans lo) lo p.1 q.1)).elim
    · exact eq
    · obtain ⟨b,t,w,h⟩ := exists3
      exact (none ⟨b,t,w,⟨triple,tc.le⟩,h,hi⟩).elim
  · intro eq
    have z' : z=(⟨triple,tc.le⟩ : Point c) := Subtype.ext eq
    subst z
    refine ⟨exists3,?_⟩
    rintro ⟨a,x,y,w,⟨⟨p,q⟩,lt⟩,wt⟩
    exact (ne_of_lt (show y.val<w.val from lt))
      (no_shared_head_below ((show y.val<w.val from lt).trans wt) wt p.1 q.1)

theorem fixes_triple {e c : O} {high : Bool} (tc : triple<c) (g : Map Fact e c high) :
    (g.fn ⟨triple,(AdjoinTripleCap.no_old_source_past_repetition tc g).le⟩).val=triple := by
  have te := AdjoinTripleCap.no_old_source_past_repetition tc g
  exact fixed_of_unique_test g te.le firstRoof
    ((first_view te _).mpr rfl) (fun x h => (first_view tc x).mp h)

theorem transported_ternary {e c a x b : O} {high : Bool}
    (g : Map Fact e c high) (ax : a<x) (xb : x<b) (be : b<e)
    (row : Fact [a,x,b] 2) :
    Fact [(g.fn ⟨a,(ax.trans xb).le.trans be.le⟩).val,
      (g.fn ⟨x,xb.le.trans be.le⟩).val,(g.fn ⟨b,be.le⟩).val] 2 := by
  let A : Point e := ⟨a,(ax.trans xb).le.trans be.le⟩
  let X : Point e := ⟨x,xb.le.trans be.le⟩
  let B : Point e := ⟨b,be.le⟩
  have vis : view Fact e high [A,X,B] 2 := by
    refine ⟨row,Or.inl ?_⟩
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    exacts [ax.trans (xb.trans be),xb.trans be,be]
  exact ((map_row_iff (view Fact e high) (view Fact c high) g [A,X,B] 2).mpr vis).1

/-- Beyond the first repeated head, the common head and both roofs
are fixed even by maps that are not assumed terminal. -/
theorem fixes_three {e c : O} {high : Bool} (tc : triple<c) (g : Map Fact e c high) :
    ∃ te : triple<e,
      (g.fn ⟨AllFiniteScales.limit,limit_lt_triple.le.trans te.le⟩).val=AllFiniteScales.limit ∧
      (g.fn ⟨FirstDoubleLimit.target,target_lt_triple.le.trans te.le⟩).val=FirstDoubleLimit.target ∧
      (g.fn ⟨triple,te.le⟩).val=triple := by
  have te := AdjoinTripleCap.no_old_source_past_repetition tc g
  have tfix := fixes_triple tc g
  let x : O := AllFiniteScales.limit+1
  have ax : AllFiniteScales.limit<x := lt_add_one _
  have xb : x<FirstDoubleLimit.target := FivePieceBraces.infinite_uv
  have h := transported_ternary g ax (xb.trans target_lt_triple) te AdjoinTripleCap.first_repeated_head
  let a : Point e := ⟨AllFiniteScales.limit,limit_lt_triple.le.trans te.le⟩
  let p : Point e := ⟨x,xb.le.trans (target_lt_triple.le.trans te.le)⟩
  let b : Point e := ⟨FirstDoubleLimit.target,target_lt_triple.le.trans te.le⟩
  have h' : Fact [(g.fn a).val,(g.fn p).val,triple] 2 := by
    have r := h
    rw [tfix] at r
    exact r
  have afix : (g.fn a).val=AllFiniteScales.limit :=
    Option.some.inj ((AdjoinTripleCap.exact_first_triple_limit rfl).mp h').2.2.2
  have bv : (g.fn b).val<triple := by
    have rel := (Clipping.map_lt g b ⟨triple,te.le⟩).2 (show b.val<triple from target_lt_triple)
    change (g.fn b).val < (g.fn ⟨triple,te.le⟩).val at rel
    rwa [tfix] at rel
  have w := transported_ternary g ax xb (target_lt_triple.trans te) AdjoinNativeCap.first_infinite_wave
  have w' : Fact [AllFiniteScales.limit,(g.fn p).val,(g.fn b).val] 2 := by
    change Fact [(g.fn a).val,(g.fn p).val,(g.fn b).val] 2 at w
    rwa [afix] at w
  have body := (PostInfiniteUniform.exact_below_triple bv _ _ rfl).mp w'
  obtain ⟨_,_,_,q,hq,pair⟩ := body
  have eq : AllFiniteScales.limit=q := Option.some.inj hq
  subst q
  rcases pair with ⟨k,i,lq,_⟩|⟨_,bf⟩
  · exact (AfterInfiniteWave.limit_not_finite_head k i lq).elim
  · exact ⟨te,afix,bf,tfix⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RepeatedRoofLandmark

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RepeatedRoofLandmark.fixes_triple
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RepeatedRoofLandmark.fixes_three

import LogicUnity.CrossRepo.ImageCoreCofinalLiftWideWindows

/-!
# A lower bound on every signed obstruction without terminal contact

A first missing diagram and a loss with parameters both have to
extend strictly beyond a complete infinite gap above the least
positive core. The entire segment through the first such gap
admits signed copies passing any prescribed finite set of low tests.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


open ImageCoreEscapeBandAndSignedLimit
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "C" => leastCoreI reg
local notation "O" => botI reg

theorem first_wide_roof :
    ∃ x y, D ≤ x ∧ Wide reg x y ∧ BeforeWideRoof reg D (crest reg y) := by
  let S := {p | ∃ x y, D ≤ x ∧ Wide reg x y ∧ crest reg y = p}
  obtain ⟨a,b,da,_,_,u⟩ := wide_pair reg (Iio_leastPosCoreI_countable reg)
  have n : S.Nonempty := ⟨_,a,b,da.le,u,rfl⟩
  obtain ⟨x,y,l,k,m⟩ := wellFounded_lt.min_mem S n
  refine ⟨x,y,l,k,fun a b t z => m.trans_le ?_⟩
  exact wellFounded_lt.min_le (s:=S) ⟨a,b,t,z,rfl⟩

theorem clear_through_wide (k : ¬Contact D) (h : BeforeWideRoof reg D p) (dp : D ≤ p)
    (lim : ∀ x ∈ G, D ≤ x ∧ x ≤ p) : ClearLift D G := by
  have high (x) (i : x ∈ G) := (lim _ i).1
  apply (clearLift_iff_of_no_mark reg (mt (mark_two_iff_contact reg).mp k) high).mpr
  intro F low b bd
  obtain ⟨a,l,e,s⟩ := ((least_blocks reg).stopped reg).screen bd low
  obtain ⟨f,_,c,v⟩ := signed_through_wide reg k h dp lim (fun _ i => (s _ i).1) l
  have m := posCopy_splice_of_screen reg s l high c (fun _ i => ⟨(v _ i).1,(v _ i).2.1⟩)
    (fun _ i => (v _ i).2.2)
  refine ⟨_,m.1,(no_add_iff
    (posCopy_mono_subset m.1 (Finset.subset_union_right (s₁:=F) (s₂:=G)))).mp m.2.2,?_⟩
  intro x i
  rw [if_neg (high _ i).not_gt]
  exact ⟨e.trans_lt (v _ i).1,(v _ i).2.1⟩

theorem loss_after_wide (k : ¬Contact D) (t : HighLoss D F G)
    (dp : D ≤ p) (m : ∀ x ∈ G, x ≤ p) :
    ∃ x y, D ≤ x ∧ Wide reg x y ∧ crest reg y < p := by
  by_contra! h
  have u := clear_through_wide reg k h dp (fun _ i => ⟨t.2.1 _ i,m _ i⟩)
  exact u.lift.no_loss ((botI_lt_posStageOneI reg).trans_le
    (posStageOneI_le_leastPosCoreI reg)) t

theorem Gap.after_wide (k : ¬Contact D) (bd : b < D) (t : Gap D O (Set.Ioo b D) p) :
    ∃ x y, D ≤ x ∧ Wide reg x y ∧ crest reg y < p := by
  have dp := t.ge
  obtain ⟨G,lim,no⟩ := t
  by_contra! h
  obtain ⟨f,_,c,v⟩ := signed_through_wide reg k h dp lim (F:=∅) (by simp) bd
  exact no _ c (fun _ i => ⟨(v _ i).1,(v _ i).2.1⟩)

theorem cofinal_after_wide (k : ¬Contact D) (v : ¬ CofinalSignedCopy reg D) :
    ∃ b < D, ∃ p, p < C ∧ FirstGap D O (Set.Ioo b D) p ∧
      ∃ x y, D ≤ x ∧ Wide reg x y ∧ crest reg y < p := by
  obtain ⟨b,l,p,_,t,h⟩ := (cofinal_gap reg).mp v
  exact ⟨b,l,p,t,h,h.1.after_wide reg k l⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_wide_roof
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.clear_through_wide
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.loss_after_wide
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.after_wide
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cofinal_after_wide

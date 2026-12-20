import LogicUnity.CrossRepo.ImageCoreCofinalLiftDepthSupply

/-!
# One signed interval extending beyond all the finite-chain bounds

The first all-width pair with every finite depth at its head
has a completed roof strictly above every first finite-chain
roof. Without contact at the positive core, this whole larger
interval admits signed copies cofinally below the core.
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
local notation "O" => botI reg
local notation "C" => leastCoreI reg

def BeforeDepthRoof (p : Ω) :=
  ∀ x y, leastPosCoreI reg ≤ x → Wide reg x y → AllDepths reg x → p ≤ crest reg y

theorem first_depth_roof :
    ∃ x y, D ≤ x ∧ Wide reg x y ∧ AllDepths reg x ∧ BeforeDepthRoof reg (crest reg y) := by
  let S := {p | ∃ x y, D ≤ x ∧ Wide reg x y ∧ AllDepths reg x ∧ crest reg y = p}
  obtain ⟨a,b,da,t⟩ := dense_roof reg (Iio_leastPosCoreI_countable reg)
  have w := t.depths reg
  have e : S.Nonempty := ⟨_,a,b,da.le,w.1,w.2,rfl⟩
  obtain ⟨x,y,l,k,v,m⟩ := wellFounded_lt.min_mem S e
  exact ⟨x,y,l,k,v,fun a b t z j => m.trans_le (wellFounded_lt.min_le (s:=S) ⟨a,b,t,z,j,rfl⟩)⟩

theorem BeforeChainRoof.before_depth (h : BeforeChainRoof reg n p) (dx : D ≤ x)
    (k : Wide reg x y) (v : AllDepths reg x) : p < crest reg y := by
  have u := dx.lt_of_ne (fun e => k.not_sparse (e ▸
    sparse_of_stopped ((least_blocks reg).stopped reg)))
  obtain ⟨t,l,w⟩ := (v (n+1)).chain u
  exact ((h _ _ l.le w).trans k.le).trans_lt (lt_crest reg y)

theorem depth_window (k : ¬Contact D) (h : BeforeDepthRoof reg p) (dp : D ≤ p)
    (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ r q f g, b < r ∧ q < D ∧ ¬Contact r ∧ Tests F D r ∧ Window D p r q f g := by
  obtain ⟨r,x,y,l,s,o,j,u,w,t,v,a⟩ := no_contact_depths reg low bd
  have reach : Reach D p := ⟨dp,Local.of_covers (leastPosCoreI_posCoreI reg)⟩
  rcases compare ((least_blocks reg).stopped reg) s reach v with c|c
  · obtain ⟨q,m,f,g,z⟩ := c
    exact ⟨r,q,f,g,l,m.trans_lt a,o,j,z⟩
  obtain ⟨z,m,f,g,c⟩ := c
  obtain ⟨i,d⟩ := c.wide (traceLe_of_no_contact o) (traceLe_of_no_contact k) u.le w le_rfl
  have xp := w.pin.lt.trans (lt_crest reg y)
  have b := c.depths (traceLe_of_no_contact o) (traceLe_of_no_contact k) u t
    (w.le.trans (lt_crest reg _).le)
  exact (m.not_ge ((h _ _ (c.out _ u.le xp.le).1 i b).trans d)).elim

theorem signed_through_depth (k : ¬Contact D) (h : BeforeDepthRoof reg p) (dp : D ≤ p)
    (v : ∀ x ∈ G, D ≤ x ∧ x ≤ p) (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ f, Copy O G f ∧ ∀ x ∈ G, Inside F b D (f x) := by
  obtain ⟨r,q,f,g,l,m,o,j,w⟩ := depth_window reg k h dp low bd
  refine ⟨f,w.copy reg (traceLe_of_no_contact k) (traceLe_of_no_contact o) v,?_⟩
  intro x i
  have t := w.out _ (v _ i).1 (v _ i).2
  refine ⟨l.trans_le t.1,t.2.trans_lt m,?_⟩
  intro xs n u
  rw [low_type w.right (fun _ i => (low _ i).trans_lt l) w.toQ t.1 t.2]
  exact j _ _ u

theorem clear_through_depth (k : ¬Contact D) (h : BeforeDepthRoof reg p) (dp : D ≤ p)
    (lim : ∀ x ∈ G, D ≤ x ∧ x ≤ p) : ClearLift D G := by
  have high (x) (i : x ∈ G) := (lim _ i).1
  apply (clearLift_iff_of_no_mark reg (mt (mark_two_iff_contact reg).mp k) high).mpr
  intro F low b bd
  obtain ⟨a,l,e,s⟩ := ((least_blocks reg).stopped reg).screen bd low
  obtain ⟨f,c,v⟩ := signed_through_depth reg k h dp lim (fun _ i => (s _ i).1) l
  have m := posCopy_splice_of_screen reg s l high c (fun _ i => ⟨(v _ i).1,(v _ i).2.1⟩)
    (fun _ i => (v _ i).2.2)
  refine ⟨_,m.1,(no_add_iff
    (posCopy_mono_subset m.1 (Finset.subset_union_right (s₁:=F) (s₂:=G)))).mp m.2.2,?_⟩
  intro x i
  rw [if_neg (high _ i).not_gt]
  exact ⟨e.trans_lt (v _ i).1,(v _ i).2.1⟩

theorem loss_after_depth (k : ¬Contact D) (t : HighLoss D F G)
    (dp : D ≤ p) (m : ∀ x ∈ G, x ≤ p) :
    ∃ x y, D ≤ x ∧ Wide reg x y ∧ AllDepths reg x ∧ crest reg y < p := by
  by_contra! h
  have u := clear_through_depth reg k h dp (fun _ i => ⟨t.2.1 _ i,m _ i⟩)
  exact u.lift.no_loss ((botI_lt_posStageOneI reg).trans_le
    (posStageOneI_le_leastPosCoreI reg)) t

theorem Gap.after_depth (k : ¬Contact D) (bd : b < D)
    (t : Gap D O (Set.Ioo b D) p) :
    ∃ x y, D ≤ x ∧ Wide reg x y ∧ AllDepths reg x ∧ crest reg y < p := by
  have dp := t.ge
  obtain ⟨G,lim,no⟩ := t
  by_contra! h
  obtain ⟨f,c,v⟩ := signed_through_depth reg k h dp lim (F:=∅) (by simp) bd
  exact no _ c (fun _ i => ⟨(v _ i).1,(v _ i).2.1⟩)

theorem cofinal_after_depth (k : ¬Contact D) (v : ¬ CofinalSignedCopy reg D) :
    ∃ b < D, ∃ p, p < C ∧ FirstGap D O (Set.Ioo b D) p ∧
      ∃ x y, D ≤ x ∧ Wide reg x y ∧ AllDepths reg x ∧ crest reg y < p := by
  obtain ⟨b,l,p,_,t,h⟩ := (cofinal_gap reg).mp v
  exact ⟨b,l,p,t,h,h.1.after_depth reg k l⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_depth_roof
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.BeforeChainRoof.before_depth
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.depth_window
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.signed_through_depth
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.clear_through_depth
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.loss_after_depth
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.after_depth
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cofinal_after_depth


import LogicUnity.CrossRepo.ImageCoreCofinalLiftChainSupply

/-!
# Signed initial intervals through finite chains of arbitrary length

Any high signed failure without contact at D must extend beyond
completed chains of every finite length. This covers full intervals,
including all tests involving labels outside the chains.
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

def BeforeChainRoof (n : ℕ) (p : Ω) :=
  ∀ x y, leastPosCoreI reg ≤ x → WideChain reg n x y → p ≤ crest reg y

theorem first_chain_roof (n : ℕ) :
    ∃ x y, D ≤ x ∧ WideChain reg n x y ∧ BeforeChainRoof reg n (crest reg y) := by
  let S := {p | ∃ x y, D ≤ x ∧ WideChain reg n x y ∧ crest reg y = p}
  obtain ⟨a,b,da,t⟩ := active_chain reg (Iio_leastPosCoreI_countable reg) n
  obtain ⟨F,_,_,_,u⟩ := t.test reg (d:=O)
  have w : WideChain reg n a b := u id (posCopy_of_copy (copy_id O F))
  have e : S.Nonempty := ⟨_,a,b,da.le,w,rfl⟩
  obtain ⟨x,y,l,k,m⟩ := wellFounded_lt.min_mem S e
  exact ⟨x,y,l,k,fun a b t z => m.trans_le (wellFounded_lt.min_le (s:=S) ⟨a,b,t,z,rfl⟩)⟩

theorem chain_window (k : ¬Contact D) (h : BeforeChainRoof reg n p) (dp : D ≤ p)
    (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ r q f g, b < r ∧ q < D ∧ ¬Contact r ∧ Tests F D r ∧ Window D p r q f g := by
  obtain ⟨r,x,y,l,s,o,j,u,w,v,a⟩ := no_contact_chain reg n low bd
  have reach : Reach D p := ⟨dp,Local.of_covers (leastPosCoreI_posCoreI reg)⟩
  rcases compare ((least_blocks reg).stopped reg) s reach v with t|t
  · obtain ⟨q,m,f,g,t⟩ := t
    exact ⟨r,q,f,g,l,m.trans_lt a,o,j,t⟩
  obtain ⟨z,m,f,g,t⟩ := t
  obtain ⟨c,d⟩ := t.chain (traceLe_of_no_contact o) (traceLe_of_no_contact k) u.le w le_rfl
  have xp := w.ends.pin.lt.trans (lt_crest reg y)
  exact (m.not_ge ((h _ _ (t.out _ u.le xp.le).1 c).trans d)).elim

theorem signed_through_chain (k : ¬Contact D) (h : BeforeChainRoof reg n p) (dp : D ≤ p)
    (v : ∀ x ∈ G, D ≤ x ∧ x ≤ p) (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ f, Copy O G f ∧ ∀ x ∈ G, Inside F b D (f x) := by
  obtain ⟨r,q,f,g,l,m,o,j,w⟩ := chain_window reg k h dp low bd
  refine ⟨f,w.copy reg (traceLe_of_no_contact k) (traceLe_of_no_contact o) v,?_⟩
  intro x i
  have t := w.out _ (v _ i).1 (v _ i).2
  refine ⟨l.trans_le t.1,t.2.trans_lt m,?_⟩
  intro xs n u
  rw [low_type w.right (fun _ i => (low _ i).trans_lt l) w.toQ t.1 t.2]
  exact j _ _ u

theorem clear_through_chain (k : ¬Contact D) (h : BeforeChainRoof reg n p) (dp : D ≤ p)
    (lim : ∀ x ∈ G, D ≤ x ∧ x ≤ p) : ClearLift D G := by
  have high (x) (i : x ∈ G) := (lim _ i).1
  apply (clearLift_iff_of_no_mark reg (mt (mark_two_iff_contact reg).mp k) high).mpr
  intro F low b bd
  obtain ⟨a,l,e,s⟩ := ((least_blocks reg).stopped reg).screen bd low
  obtain ⟨f,c,v⟩ := signed_through_chain reg k h dp lim (fun _ i => (s _ i).1) l
  have m := posCopy_splice_of_screen reg s l high c (fun _ i => ⟨(v _ i).1,(v _ i).2.1⟩)
    (fun _ i => (v _ i).2.2)
  refine ⟨_,m.1,(no_add_iff
    (posCopy_mono_subset m.1 (Finset.subset_union_right (s₁:=F) (s₂:=G)))).mp m.2.2,?_⟩
  intro x i
  rw [if_neg (high _ i).not_gt]
  exact ⟨e.trans_lt (v _ i).1,(v _ i).2.1⟩

theorem loss_after_chain (k : ¬Contact D) (t : HighLoss D F G)
    (dp : D ≤ p) (m : ∀ x ∈ G, x ≤ p) (n : ℕ) :
    ∃ x y, D ≤ x ∧ WideChain reg n x y ∧ crest reg y < p := by
  by_contra! h
  have u := clear_through_chain reg k (n:=n) h dp (fun _ i => ⟨t.2.1 _ i,m _ i⟩)
  exact u.lift.no_loss ((botI_lt_posStageOneI reg).trans_le
    (posStageOneI_le_leastPosCoreI reg)) t

theorem Gap.after_chain (k : ¬Contact D) (bd : b < D)
    (t : Gap D O (Set.Ioo b D) p) (n : ℕ) :
    ∃ x y, D ≤ x ∧ WideChain reg n x y ∧ crest reg y < p := by
  have dp := t.ge
  obtain ⟨G,lim,no⟩ := t
  by_contra! h
  obtain ⟨f,c,v⟩ := signed_through_chain reg k (n:=n) h dp lim (F:=∅) (by simp) bd
  exact no _ c (fun _ i => ⟨(v _ i).1,(v _ i).2.1⟩)

theorem cofinal_after_chain (k : ¬Contact D) (v : ¬ CofinalSignedCopy reg D) :
    ∃ b < D, ∃ p, p < C ∧ FirstGap D O (Set.Ioo b D) p ∧
      ∀ n, ∃ x y, D ≤ x ∧ WideChain reg n x y ∧ crest reg y < p := by
  obtain ⟨b,l,p,_,t,h⟩ := (cofinal_gap reg).mp v
  exact ⟨b,l,p,t,h,h.1.after_chain reg k l⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_chain_roof
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.chain_window
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.signed_through_chain
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.clear_through_chain
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.loss_after_chain
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.after_chain
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cofinal_after_chain


import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstFreeWidth

/-!
# Cofinal stopped components without contact

Let P be any property held by the head of every all-width pair.
Beyond any lower test, take the first occurrence of P past a stopped
successor. The stopped root of this occurrence cannot have contact.
Otherwise contact would give a still earlier all-width pair passing
the same tests. This applies in particular to all-width pairs
themselves.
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


theorem Contact.no_prev (k : Contact d) (x : Ω) : ¬x ⋖ d := by
  intro e
  obtain ⟨a,_,h,w,_⟩ := k {x} (by simpa using e.1)
  exact e.2 (w _ (Finset.mem_singleton_self _)) ((triple_shape h).1.trans (triple_shape h).2)

theorem Contact.wide (reg : Reg Ω) (k : Contact d) (s : ∀ x ∈ F, x < d) :
    ∃ x y, Fact [x,y,d] 1 ∧ Wide reg x y ∧ (∀ z ∈ F, z < x) ∧ Tests F d x := by
  obtain ⟨x,y,t,m,h⟩ := k _ s
  have w := Wide.some reg t (crest_le (run_below reg (triple_shape t).2 k.no_prev))
  exact ⟨x,y,t,w,m,fun _ _ v => (h _ _ v).1⟩

open ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem stopped_successor (bd : b < D) :
    ∃ p < D, b < p ∧ Stopped p ∧ ∃ a, a ⋖ p := by
  obtain ⟨x,v,l,s⟩ := exists_stopped_between reg bd
  exact ⟨_,reachBound_lt_D reg v,l.trans (lt_reachBound reg v),
    stopped_reachBound_of_stopped reg v s,_,reachMax_covBy_reachBound reg v⟩

theorem first_in_component (P : Ω → Prop) (broad : ∀ x y, Wide reg x y → P x)
    (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ r x, b < r ∧ Stopped r ∧ ¬Contact r ∧ Tests F D r ∧
      Reach r x ∧ x < D ∧ P x ∧ ∀ z, r ≤ z → z < x → ¬P z := by
  obtain ⟨p,u,l,v,z,j⟩ := stopped_successor reg bd
  let A := {x | p ≤ x ∧ Tests F D x ∧ P x}
  have small (y) (m : y ∈ F) := (low _ m).trans_lt l
  obtain ⟨a,c,_,_,_,m,_,_,_,_,w,_⟩ := active_roof_below reg
    (fun _ i => (small _ i).trans u) u
  have ia : a ∈ A := ⟨m.1.le,m.2.2,broad _ _ w⟩
  let x := wellFounded_lt.min A ⟨a,ia⟩
  have ix : x ∈ A := wellFounded_lt.min_mem A _
  have xd : x < D := (wellFounded_lt.min_le ia).trans_lt m.2.1
  let r := reachRoot reg x
  have s : Stopped r := stopped_reachRoot reg _
  have reach : Reach r x := reach_reachRoot reg _
  have pr : p ≤ r := le_of_not_gt fun h => v _ h (reach.trim h.le ix.1)
  have below (t) (i : t ∈ F) := (small _ i).trans_le pr
  have test : Tests F D r := by
    intro xs n h
    rw [← low_type s below reach reach.1 le_rfl]
    exact ix.2.1 _ _ h
  refine ⟨r,x,l.trans_le pr,s,?_,test,reach,xd,ix.2.2,?_⟩
  · intro k
    have lt := pr.lt_of_ne (fun e => k.no_prev _ (e ▸ j))
    obtain ⟨y,q,h,t,g,i⟩ := k.wide reg (F:=insert p F) (fun _ o =>
      (Finset.mem_insert.mp o).elim (fun e => e.trans_lt lt) (below _))
    have yx := ((triple_shape h).1.trans (triple_shape h).2).trans_le reach.1
    have fy : Tests F D y := fun xs n j =>
      i.subset (Finset.subset_insert _ _) _ _ (test xs n j)
    exact wellFounded_lt.not_lt_min A
      ⟨(g _ (Finset.mem_insert_self _ _)).le,fy,broad _ _ t⟩ yx
  intro y e h k
  have fy : Tests F D y := by
    intro xs n j
    rw [low_type s below reach e h.le]
    exact test _ _ j
  exact wellFounded_lt.not_lt_min A ⟨pr.trans e,fy,k⟩ h

theorem no_contact_wide (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ r x y, b < r ∧ Stopped r ∧ ¬ Contact r ∧ Tests F D r ∧
      r < x ∧ Wide reg x y ∧ Reach r (crest reg y) ∧ crest reg y < D := by
  obtain ⟨r,x,l,s,k,j,m,u,⟨y,w⟩,_⟩ := first_in_component reg
    (fun x => ∃ y, Wide reg x y) (fun _ _ t => ⟨_,t⟩) low bd
  have v := m.1.lt_of_ne (fun e => w.not_sparse (e ▸ sparse_of_stopped s))
  exact ⟨r,x,y,l,s,k,j,v,w,m.trans w.reach,
    (reach_le_reachMax reg u w.reach).trans_lt (reachMax_lt_D reg u)⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Contact.wide
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_in_component
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.no_contact_wide


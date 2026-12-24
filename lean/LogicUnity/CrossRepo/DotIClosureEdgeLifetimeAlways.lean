
import LogicUnity.CrossRepo.DotIClosureEdgeLifetimeMinCap
import LogicUnity.CrossRepo.DotIClosureEdgeLifetimeNonlink
import LogicUnity.CrossRepo.ImageCoreCofinalLiftActiveRoofs

namespace LogicUnity.CrossRepo.DotIClosureEdgeLifetime
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a d h p c : Ω}
variable (reg : Reg Ω)
include reg

/-- A new active first root in the reached interval itself forces
a linked failure at a smaller head. Choose the first such root;
its missing incoming pin yields an internal terminal triple.
Its active roof forces a stretch. The triple's earliest pin
ancestor must then be the original cut, by minimality. -/
theorem active_first_linked (C : Cut a) (R : Reach a d)
    (H : ∃ r,a<r ∧ r≤d ∧ First r ∧ ∃ y,Pin r y) :
    ∃ b<d,Pin a b ∧ ∃ y z,Fact [b,y,z] 1 ∧ ¬Fact [a,y,z] 1 := by
  classical
  let X : Set Ω := {r|a<r ∧ r≤d ∧ First r ∧ ∃ y,Pin r y}
  have ne : X.Nonempty := H
  let r := wellFounded_lt.min X ne
  obtain ⟨ar,rd,F,y,Q⟩:=wellFounded_lt.min_mem X ne
  have fail : ¬Pin a r := F a
  have live : ∃ x p,a≤x ∧ Fact [x,p,r] 1 := by
    by_contra! N
    exact fail (Cut.pin_of_empty_top reg C ar (R.trim ar.le rd) N)
  obtain ⟨x,p,ax,T⟩:=live
  obtain ⟨xp,pr⟩:=triple_shape T
  have xr := xp.trans pr
  have neq : ¬p⋖r := Q.no_prev p
  have ax' : a<x := ax.lt_of_ne (fun e=>neq ((Cut.sparse C).triple_covBy (e.symm ▸ T)))
  have M : Pin x p := ⟨_,T⟩
  obtain ⟨u,ux,Fu,Up⟩:=M.first_below
  have au : a≤u := le_of_not_gt fun ua=>by
    obtain ⟨w,V⟩:=Up
    exact (ax.trans_lt xp).not_gt (C V (by simp) ⟨u,by simp,ua⟩ p (by simp))
  have eq : u=a := au.eq_of_not_lt (fun e=>wellFounded_lt.not_lt_min X
    ⟨e,ux.trans (xr.le.trans rd),Fu,p,Up⟩ (ux.trans_lt xr)) |>.symm
  have Pa : Pin a p := eq ▸ Up
  have Px := Pa.tree M ax'
  exact ⟨x,xr.trans_le rd,Px,p,r,T,fun V=>neq ((Cut.sparse C).triple_covBy V)⟩

/-- Any actual triple with an active roof in the reached part
already witnesses a linked failure, directly or via a new first
head. No failure of the signed closure is needed. -/
theorem active_diagonal_linked (C : Cut a) (R : Reach a d)
    (ah : a≤h) (cd : c≤d) (T : Fact [h,p,c] 1)
    (Q : ∃ y,Pin c y) :
    ∃ b<d,Pin a b ∧ ∃ y z,Fact [b,y,z] 1 ∧ ¬Fact [a,y,z] 1 := by
  obtain ⟨y,P⟩:=Q
  obtain ⟨hp,pc⟩:=triple_shape T
  have nc : ¬p⋖c := P.no_prev p
  have ah' : a<h := ah.lt_of_ne (fun eq=>nc ((Cut.sparse C).triple_covBy (eq.symm ▸ T)))
  have N : ¬Fact [a,p,c] 1 := fun V=>nc ((Cut.sparse C).triple_covBy V)
  by_cases L : Pin a h
  · exact ⟨h,(hp.trans pc).trans_le cd,L,p,c,T,N⟩
  obtain ⟨r,ar,rh,F,Q,_⟩:=nonlinked_first C ah' ⟨_,T⟩ L
  exact active_first_linked reg C R ⟨r,ar,rh.trans ((hp.trans pc).le.trans cd),F,p,Q⟩

/-- A last cut already supplies a linked failing triple somewhere
inside its stage, even without assuming any failure of the signed
parameter extension. The minimal-head residual alone is therefore
too weak to settle the last-cut problem. -/
theorem last_cut_linked_always (H : LastCut a (stageOneI reg)) :
    ∃ b<stageOneI reg,Pin a b ∧ EarlierTransfer a b ∧
      (∀ q,¬Width reg 2 b q) ∧
      ∃ y,Fact [b,y,run reg y 2] 1 ∧ ¬Fact [a,y,run reg y 2] 1 := by
  classical
  have ca : (Set.Iio a).Countable :=
    (next_spec reg (Iio_botI_countable reg)).2.2.1.mono (fun _ j=>j.trans H.lt)
  obtain ⟨r,s,x,y,z,ar,_,T,Rx,Ry,Rz⟩:=active_roof reg ca
  let G : Finset Ω := {r,s,x,y,z}
  have rs := (triple_shape Rx).1
  have sx := (triple_shape Rx).2
  have xy := (triple_shape T).1
  have yz := (triple_shape T).2
  have high (v) (hv : v∈G) : a≤v := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    exacts [ar.le,(ar.trans rs).le,(ar.trans (rs.trans sx)).le,
      (ar.trans (rs.trans (sx.trans xy))).le,(ar.trans (rs.trans (sx.trans (xy.trans yz)))).le]
  obtain ⟨f,C,V⟩:=(H.guard reg).upper reg high
  have rx : Fact [f r,f s,f x] 1 := C.2.2 [r,s,x] 1 (by simp [G]) |>.mp Rx
  have tv : Fact [f x,f y,f z] 1 := C.2.2 [x,y,z] 1 (by simp [G]) |>.mp T
  obtain ⟨b,bs,P,p,c,Q,N⟩:=active_diagonal_linked reg H.cut (H.reach reg)
    (V _ (by simp [G])).1 (V _ (by simp [G])).2.le rx ⟨_,_,tv⟩
  obtain ⟨m,mb,P,E,W,y,U,V⟩:=least_bad_head_exact reg H.cut P Q N
  exact ⟨m,mb.trans_lt bs,P,E,W,y,U,V⟩

#print axioms active_first_linked
#print axioms active_diagonal_linked
#print axioms last_cut_linked_always
end LogicUnity.CrossRepo.DotIClosureEdgeLifetime

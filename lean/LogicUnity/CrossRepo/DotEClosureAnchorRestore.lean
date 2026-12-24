import LogicUnity.CrossRepo.DotEClosureAnchorNative
import LogicUnity.CrossRepo.DotEClosurePinOriginLimit

namespace LogicUnity.CrossRepo.DotEClosureAnchorRestore
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsClosure JointPinsClosureStuckLimit JointPinsFiniteGapRigidity
open DotEClosureSubcapSweep DotEClosurePacketFrontier
open DotEClosureSubcapCover DotEClosurePacketGeometry DotEClosurePacketLayer
open DotEClosureAnchorConcentration DotEClosureAnchorFork DotEClosureAnchorNative
open SubtleOmega
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {q d t δ r l a w k c j u m p h b A x y : Ω}

variable (hreg:OmegaRegular Ω)
variable (U:QuietObstruction q d t δ)

include hreg U in
/-- A fixed point with an actual cofinal tail of row guards can
be promoted to the fixed prefix anchor. This is a real patching
theorem for arbitrary finite tests, not an inference from fixed
coordinate equality alone. -/
theorem guarded_fixed_anchor (Q:Motion b A x y) (Km:m⋖A) (ym:y<m)
    (mt:m≤t) (Av:A<δ) (db:d<b) (bu:b<u) (ux:u<x) (up:u<p)
    (D:GuardTail d u t δ) (R:Reach u m)
    (Fix:∀ F:Finset Ω,(∀ z∈F,z<A)→
      ∃ T f,F⊆T∧Response 2 (triple b x A) (triple b y A) E E T f∧
        f m=m∧f u=u∧f p=p)
    (pm:p≤m) :
    Motion u A x y ∧ (∀ F:Finset Ω,(∀ z∈F,z<A)→
      ∃ T f,F⊆T∧Response 2 (triple u x A) (triple u y A) E E T f∧
        f m=m∧f p=p) := by
  classical
  haveI : NoMaxOrder Ω:=hreg.noMaxOrder
  have Md:Marked (Response 2 (triple b x A) (triple b y A) E E) A d d:=by
    refine ⟨{d},?_,?_⟩
    · intro z hz
      obtain rfl:=Finset.mem_singleton.mp hz
      exact db.trans (Q.lo.trans (Q.1.trans Q.hi))
    intro F f P I
    exact (P.fix d (I (by simp)) db).ge
  have HR : ∀ F:Finset Ω,(∀ z∈F,z<A)→
      ∃ T f,F⊆T∧Response 2 (triple u x A) (triple u y A) E E T f∧
        f m=m∧f p=p := by
    intro F LF
    let T:=insert d (F.filter (·<u))
    have Tne:T.Nonempty:=⟨d,by simp [T]⟩
    let z:=T.max' Tne
    have zu:z<u:=by
      have mem:=T.max'_mem Tne
      simp only [T,Finset.mem_insert,Finset.mem_filter] at mem
      rcases mem with eq|⟨_,h⟩
      exacts [eq.trans_lt D.low,h]
    obtain ⟨s,zs,su,Rsu,Row⟩:=D.tail z zu
    have ds:d<s:=(T.le_max' d (by simp [T])).trans_lt zs
    have Rsm:=reach_trans Rsu R
    have Rsy:=Rsm.lower (su.le.trans (ux.le.trans Q.1.le)) ym.le
    have Ms:Marked (Response 2 (triple b x A) (triple b y A) E E) A s s:=
      (Row Q.2 Av (i:=1) (by decide)
        (su.le.trans (ux.le.trans Q.1.le)) (ym.le.trans mt) Rsy Md).1
    obtain ⟨J,Jl,W⟩:=Ms
    have kex:∃ k,(s=k∨s⋖k)∧k≤u∧¬AnyMotion (botElem hreg) d k:=by
      by_cases Act:AnyMotion (botElem hreg) d s
      · obtain ⟨k,K⟩:=exists_covBy_of_noMaxOrder s
        have ku:k≤u:=le_of_not_gt (K.2 su)
        exact ⟨k,.inr K,ku,QuietObstruction.safe_succ hreg U Act K (ku.trans ((reach_le R).trans mt))⟩
      exact ⟨s,.inl rfl,su.le,Act⟩
    obtain ⟨k,K,ku,Safe⟩:=kex
    have sk:s≤k:=K.elim le_of_eq CovBy.le
    have Dk:=Row.restrict ds.le Rsm (mt.trans_lt U.base.bound) mt K Safe
    let F0:= F ∪ J ∪ {botElem hreg,d,s,k,u,p,m}
    have L0:∀ z∈F0,z<A:=by
      intro z hz
      simp only [F0,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with (g|g)|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exacts [LF _ g,Jl _ g,(botElem_le hreg m).trans_lt Km.lt,
        db.trans (bu.trans (ux.trans (Q.1.trans Q.hi))),su.trans (ux.trans (Q.1.trans Q.hi)),
        ku.trans_lt (ux.trans (Q.1.trans Q.hi)),ux.trans (Q.1.trans Q.hi),
        pm.trans_lt Km.lt,Km.lt]
    obtain ⟨G,f,I,P,fm,fu,fp⟩:=Fix F0 L0
    have sub:F⊆F0:=Finset.subset_union_left.trans Finset.subset_union_left
    have fd:f d=d:=P.fix _ (I (by simp [F0])) db
    have fs:s≤f s:=W G f P (by intro z hz; apply I; simp [F0,hz])
    have PC:PosCopy A d F0 f:=⟨fun _ z _ q l=>P.mono _ (I z) _ (I q) l,
      fun _ z l=>P.fix _ (I z) (l.trans db),fun _ z=>P.bound _ (I z),
      fun n x y e onF=>P.keep n x y e (fun i hi=>⟨I (onF i hi).1,I (onF i hi).2⟩)⟩
    have F0m:∀ z∈F0,z≤m:=fun z hz=>Km.le_of_lt (L0 z hz)
    have fm0:∀ z∈F0,f z≤m:=fun z hz=>Km.le_of_lt (P.bound _ (I hz))
    have Rowd:RowGuard d (f d) m δ:=by
      rw [fd]
      exact (RowGuard.base U).lower mt
    have Reset:=Dk.reset hreg U mt PC (by simp [F0]) (by simp [F0]) (by simp [F0]) (by simp [F0]) fs
      Rowd F0m fm0
    let g:=restoreThrough k f
    have gu:g u=u:=by
      rcases ku.eq_or_lt with eq|lt
      · exact if_pos eq.symm.le
      exact (show g u=f u from if_neg lt.not_ge).trans fu
    have gp:g p=p:=(show g p=f p from if_neg (ku.trans_lt up).not_ge).trans fp
    have gm:g m=m:=(show g m=f m from if_neg (ku.trans_lt (ux.trans (Q.1.trans ym))).not_ge).trans fm
    refine ⟨F,g,(fun _ hz=>hz),?_,gm,gp⟩
    refine ⟨fun _ z _ q l=>Reset.mono _ (sub z) _ (sub q) l,?_,?_,
      fun _ z=>Reset.bound _ (sub z),
      fun n x y e onF=>Reset.keep n x y e (fun i hi=>⟨sub (onF i hi).1,sub (onF i hi).2⟩)⟩
    · intro z hz zl
      change z<u at zl
      have zM:z≤T.max' Tne:=T.le_max' _ (by simp [T,hz,zl])
      exact if_pos (zM.trans (zs.le.trans sk))
    · intro i hi hz
      interval_cases i
      · exact gu
      · exact (show g y=f y from if_neg (ku.trans_lt (ux.trans Q.1)).not_ge).trans
          (P.pin 1 (by decide) (I (sub hz)))
      · exact (lt_irrefl _ (LF _ hz)).elim
  refine ⟨⟨Q.1,unfold_E.mpr ⟨trip_shape ux Q.1.le Q.hi,?_⟩⟩,HR⟩
  intro F LF
  obtain ⟨T,f,I,P,_,_⟩:=HR F LF
  exact ⟨f,fun _ p _ q h=>P.mono _ (I p) _ (I q) h,fun _ p h=>P.fix _ (I p) h,
    fun i hi p=>P.pin i hi (I p),fun _ p=>P.bound _ (I p),
    fun n x y e onF=>P.keep n x y e (fun i hi=>⟨I (onF i hi).1,I (onF i hi).2⟩)⟩

#print axioms guarded_fixed_anchor
end LogicUnity.CrossRepo.DotEClosureAnchorRestore

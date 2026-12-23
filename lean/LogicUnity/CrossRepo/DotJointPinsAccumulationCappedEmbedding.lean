import LogicUnity.CrossRepo.DotJointPinsAccumulationLeastCappedHigh

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedEmbedding

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationFrameShield
open DotJointPinsAccumulationGlue DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationCappedAncestry
open DotJointPinsAccumulationCappedWindowBad

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r h c : Ω}

/-- Below the ambient top an ordinary bad shell is automatically bad
in the capped calculus. The cap may be the immediate successor of
its exact horizon; excluded outward rows are controlled by the
existing outside guard and the relative stops. -/
theorem ordinary_bad_shell_gives_capped (U : QuietObstruction q d t δ)
    (F : BadShell hreg q d t δ r h) (hc : h < c) (ct : c ≤ t) :
    BadCappedWindow hreg q d t δ r h c := by
  classical
  refine ⟨F.low,PlainAnchor.to_capped hreg F.plain,?_,F.shell,hc,ct,F.moves,?_,?_,?_,?_⟩
  · intro b db br R
    exact PlainAnchor.to_capped hreg (F.prior _ db br R)
  · intro n i x y e V si rx xh hy yc Md Fix
    exact F.outside e V si rx xh hy Md Fix
  · intro n i x y e V ry Md si dx xr yc
    exact F.before e V ry Md si dx xr
  · intro H
    apply F.shield_bad
    refine ⟨?_,H.stops⟩
    intro n i x y e V hy Md si rx xh
    rcases lt_or_ge (y i) c with Y | Y
    · exact H.fixed e V hy Md si rx xh Y
    exfalso
    have hz := hc.trans_le Y
    have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (F.low.le.trans rx)) (xh.trans F.shell.bound)
    have yY := e.shape.right _ _ si le_rfl
    have Fix : FixThrough d n x y := by
      by_contra N
      obtain ⟨A,AL,AT⟩ := H.stops (hc.trans_le ct) rx xh hz yY
      haveI : NoMaxOrder Ω := hreg.noMaxOrder
      obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder r
      have uh := le_of_not_gt (K.2 F.shell.longer)
      have Pin := QuietObstruction.direct hreg U (F.moves.choose_spec.trim K) (uh.trans F.shell.bound)
      let T := {d,r,u,y i} ∪ A
      obtain ⟨f,_,Q,df,_,R,Fy⟩ := rising_replies hreg U e V si
        (F.low.trans (F.shell.longer.trans hz)) yt Md N T (by
          intro z m
          simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
          rcases m with (rfl|rfl|rfl|rfl)|m
          exacts [F.low.trans (F.shell.longer.trans (hz.trans yY)),
            F.shell.longer.trans (hz.trans yY),uh.trans_lt (hz.trans yY),yY,AL _ m])
      have Fr := AT Finset.subset_union_right Q R
      have A' : PlainAnchor d (f d) t δ := by
        rcases Fr.eq_or_lt with E | L
        · exact E.symm ▸ F.plain
        exact F.prior _ df L (R.lower L.le rx)
      have Map := Pin.map Q (by simp [T]) (by simp [T]) (by simp [T])
      have Fd := Q.mono _ (by simp [T]) _ (by simp [T]) F.low
      have Fh := ((Q.mono _ (by simp [T]) _ (by simp [T]) (F.shell.longer.trans hz)).trans_eq Fy).trans_le xh
      exact plain_root_has_no_outpin hreg U df A' Fd (Fh.trans hz) yt Map.reach ⟨df,Fd,_,Map⟩
    exact F.outside e V si rx xh hz Md Fix
  · obtain ⟨s,P⟩ := F.seed
    refine ⟨s,⟨P.low,P.bound.trans hc.le,P.closed,P.level,P.stop,?_⟩,P.bound⟩
    intro n i x y e V sy Md si rx xs yc
    exact P.fixed e V sy Md si rx xs

#print axioms ordinary_bad_shell_gives_capped
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedEmbedding

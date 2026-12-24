import LogicUnity.CrossRepo.DotEClosurePacketSweep
import LogicUnity.CrossRepo.JointPinsClosureChildBounds

namespace LogicUnity.CrossRepo.DotEClosurePacketFrontier
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsClosure JointPinsClosureStuckLimit JointPinsFiniteGapRigidity
open JointPinsClosureTerminalPin (TerminalCofinalPin)
open DotEClosureSubcapSweep
open DotEClosureSubcapCover DotEClosurePacketGeometry DotEClosurePacketLayer
open DotEClosurePacketSweep
open DotEClosureTerminalSweep (GlobalGap NoStrictPin)
open SubtleOmega
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {q d t δ r l a w k c j v wv lv u m p h : Ω}

/-- Actual anchor-successor residual, retaining the strongest
context extracted by the native high-row proof. -/
def AnchorResidual (j u w h m δ:Ω) : Prop :=
  ∃ b a x y, j<b ∧ b<u ∧ m⋖a ∧ a<δ ∧ h<m ∧ w<x ∧ y<m ∧
    IsGreatest {z | Reach b z} m ∧ PrefixLevel b m ∧ Motion b a x y ∧
    Marked (Response 2 (triple b x a) (triple b y a) E E) a w w ∧
    (∀ x' y', b<x' → x'<w → y'<m → ¬Motion b a x' y')

/-- A failure of the strict-subcap native piece invariant is an
actual long native pin, not simply a high marked motion. -/
def StrictPinFailure (u m:Ω) : Prop :=
  ∃ s z k h,u≤s∧s<z∧z<k∧k<h∧h<m∧DirectPin s z h

/-- A maximum swept cut exists even when pieces have arbitrary
lengths and the cut is a limit of earlier cuts. -/
theorem maximal_native_cut {seed last:Ω} (sl:seed≤last)
    (Hseed:NativeAnchoredPrefix d t δ j seed) :
    ∃ u,seed≤u ∧ u≤last ∧ NativeAnchoredPrefix d t δ j u ∧
      ∀ v,v≤last→NativeAnchoredPrefix d t δ j v→v≤u := by
  classical
  let Cuts : Set Ω := {v| v≤last∧NativeAnchoredPrefix d t δ j v}
  let Upper : Set Ω := {v| ∀ c∈Cuts,c≤v}
  have lastU:last∈Upper:=fun _ C=>C.1
  obtain ⟨u,U,Min⟩:=wellFounded_lt.has_min Upper ⟨last,lastU⟩
  have su:seed≤u:=U seed ⟨sl,Hseed⟩
  have ul:u≤last:=le_of_not_gt (Min last lastU)
  have Hu:NativeAnchoredPrefix d t δ j u:=by
    by_contra N
    apply N
    apply DotEClosureSubcapSweep.native_union
    intro z zu
    have zN:z∉Upper:=fun W=>Min z W zu
    change ¬∀ c∈Cuts,c≤z at zN
    push Not at zN
    obtain ⟨v,V,zv⟩:=zN
    exact ⟨v,zv,(U v V).lt_of_ne (fun eq=>N (eq ▸ V.2)),V.2⟩
  exact ⟨u,su,ul,Hu,fun v vl Hv=>U v ⟨vl,Hv⟩⟩

variable (hreg:OmegaRegular Ω)
variable (B:PacketFarRoof hreg d r a w k c l t δ)
variable (U:QuietObstruction q d t δ)
variable (L:LayerEnd c j)
variable (Xmax:MaxPacketCover hreg d r t δ)

include hreg B U L Xmax in
/-- All the other fields of the next native piece are supplied
unconditionally. No further hidden absorption hypotheses. -/
theorem extend_piece_or_residual (ju:j<u) (ml:m≤l)
    (Fj:FixedBelow d j δ) (H:NativeAnchoredPrefix d t δ j u)
    (Top:IsGreatest {z|Reach u z} m) (up:u<p) (K:p⋖h) (hm:h≤m)
    (Q:DirectPin u p h) :
    SubcapNativePiece d t δ j u m ∨ StrictPinFailure u m ∨ AnchorResidual j u p h m δ := by
  classical
  by_cases Bad:StrictPinFailure u m
  · exact .inr (.inl Bad)
  by_cases A:AnchorResidual j u p h m δ
  · exact .inr (.inr A)
  left
  have du:d<u:=B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  have C:=Q.cofinal up
  have mt:=ml.trans B.top.bound
  refine ⟨du,mt,Top,?_,?_,C,?_⟩
  · intro s z h' us sz hc P
    by_contra Not
    have zh:=P.shape.right 0 1 (by decide) le_rfl
    apply Bad
    obtain ⟨k',zk,kh⟩ : ∃ k',z<k'∧k'<h' := by
      by_contra! N
      exact Not ⟨zh,fun _ g=>(N _ g).not_gt⟩
    exact ⟨s,z,k',h',us,sz,zk,kh,hc,P⟩
  · intro n i x y e V far Md s ju' xm
    by_contra ne
    have move: x i<y i := (e.shape.le _ s.le).lt_of_ne ne
    rcases lt_or_ge (x i) p with xp|px
    · rcases lt_or_ge (y i) p with yp|py
      · exact ne (DotEClosurePacketSweep.native_inside_pocket_high_fixed hreg B U L ju Fj H Top.1 ml up
          (K.le.trans hm) K Q e V s Md ju' yp ((K.le.trans hm).trans far.le))
      exact DotEClosurePacketSweep.native_no_high_pivot_cross hreg B U L Xmax ju ml Fj H Top up hm Q e V s Md ju' xp py far
    obtain ⟨b,a,jb,bu,Km,av,hh,pp,ym,TopB,Lev,M,Mark,N⟩:=
      DotEClosurePacketSweep.native_high_postpivot_reduces_to_anchor_succ hreg B U L Xmax ju ml Fj H Top up K hm Q e V s Md px xm move far
    exact A ⟨b,a,x i,y i,jb,bu,Km,av,hh,pp,ym,TopB,Lev,M,Mark,N⟩
  obtain ⟨b,jb,bu,TopB,Blk⟩:=DotEClosurePacketSweep.native_horizon_anchor hreg B U L ju mt H C Top
  exact ⟨b,jb.le,bu,TopB.1,Blk⟩

include hreg B U L Xmax in
/-- Starting from the checked first terminal seed, a genuine
failure of E must force one of these two concrete residuals at
the maximal swept cut. -/
theorem terminal_forces_real_residual (J:LeastObstructionBound δ)
    (T:TerminalCofinalPin d j l t δ v wv lv) :
    ∃ u m p h, j<u∧m≤l∧NativeAnchoredPrefix d t δ j u∧
      IsGreatest {z|Reach u z} m∧u<p∧p⋖h∧h≤m∧DirectPin u p h∧
      (StrictPinFailure u m∨AnchorResidual j u p h m δ) := by
  classical
  haveI : NoMaxOrder Ω:=hreg.noMaxOrder
  obtain ⟨seed,Ks⟩:=exists_covBy_of_noMaxOrder lv
  obtain ⟨last,Kl⟩:=exists_covBy_of_noMaxOrder l
  have sl:seed≤last:=le_of_not_gt (fun ls=>Ks.2 (T.le_l.trans_lt Kl.lt) ls)
  have Hseed:=DotEClosurePacketSweep.first_native_prefix hreg B U L Xmax T Ks
  obtain ⟨u,su,ul,H,Max⟩:=maximal_native_cut sl Hseed
  have Fj:FixedBelow d j δ:=T.fixed_below j le_rfl T.above_j.le
  have jl:j≤l:=T.above_j.le.trans ((T.lt_w.trans T.step.lt).le.trans T.le_l)
  have un:u<last:=ul.lt_of_ne (fun eq=>by
    obtain ⟨Cov,PT⟩:=DotEClosurePacketSweep.protectedThroughAct_outer_of_native_prefix
      hreg B U L J Fj jl Kl (eq ▸ H)
    exact (B.top.longer.trans Kl.lt).not_ge (Xmax.bounds last (PT.to_below Kl) Cov))
  have ju:j<u:=(T.above_j.trans (T.lt_w.trans (T.step.lt.trans Ks.lt))).trans_le su
  have ul':u≤l:=Kl.le_of_lt un
  have Pin:∃ p h,u<p∧DirectPin u p h:=by
    by_contra! N
    have NP:NoStrictPin u:=fun p h h' P=>N p h h' P
    have G:=DotEClosurePacketSweep.native_gap hreg B U L Xmax ju ul' Fj H NP
    obtain ⟨next,Kn⟩:=exists_covBy_of_noMaxOrder u
    have nl:next≤last:=le_of_not_gt (fun ln=>Kn.2 un ln)
    exact Kn.lt.not_ge (Max next nl (DotEClosureSubcapSweep.native_extend_gap H Kn G))
  obtain ⟨p,h,up,Q⟩:=Pin
  have ru:r<u:=B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju))
  have Rru:Reach r u:=(show Reach r l from B.top.top.1).lower ru.le ul'
  obtain ⟨m,Top⟩:=bounded_reach_top (j:=u) (l:=l)
    (fun z R=>B.top.top.2 (reach_trans Rru R))
  have ml:m≤l:=B.top.top.2 (reach_trans Rru Top.1)
  obtain ⟨h,K⟩:=exists_covBy_of_noMaxOrder p
  have Q':DirectPin u p h:=Q.pull (reach_refl _) up K
  have hm:h≤m:=Top.2 (DirectPin.reach_of_covBy Q' up K)
  rcases extend_piece_or_residual hreg B U L Xmax ju ml Fj H Top up K hm Q' with Piece|Bad
  · obtain ⟨next,Kn⟩:=exists_covBy_of_noMaxOrder m
    have nl:next≤last:=le_of_not_gt (fun ln=>Kn.2 (ml.trans_lt Kl.lt) ln)
    have un':u<next:=(reach_le Top.1).trans_lt Kn.lt
    exact (un'.not_ge (Max next nl (DotEClosureSubcapSweep.native_extend_piece H Kn Piece))).elim
  exact ⟨u,m,p,h,ju,ml,H,Top,up,K,hm,Q',Bad⟩

include hreg B U L in
/-- If the new subcap condition fails, every finite reflection
using its strict long-pin packet into the swept prefix must
land on the exact cap of an old component. This is sharper
than an arbitrary hypothesized cap failure. -/
theorem strict_failure_reflects_exact_cap (ju:j<u) (mt:m≤t)
    (H:NativeAnchoredPrefix d t δ j u) (R:Reach u m)
    (Bad:StrictPinFailure u m) :
    ∃ p c s z k,p≤s∧s<z∧z<k∧k<c∧c<u∧
      SubcapNativePiece d t δ j p c∧DirectPin s z c := by
  classical
  obtain ⟨s,z,k,h,us,sz,zk,kh,hm,Q⟩:=Bad
  let F:Finset Ω:={j,s,z,k,h}
  obtain ⟨f,P⟩:=R.respond F (by
    intro x hx
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    exacts [ju.trans (us.trans_lt (sz.trans (zk.trans (kh.trans hm)))),sz.trans (zk.trans (kh.trans hm)),
      zk.trans (kh.trans hm),kh.trans hm,hm])
  let PC:PosCopy u u F f:=⟨P.mono,P.fix,P.bound,P.keep⟩
  have fj:f j=j:=P.fix _ (by simp [F]) ju
  have js:j<f s:=fj.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) (ju.trans_le us))
  have su:f s<u:=P.bound _ (by simp [F])
  have sz':f s<f z:=P.mono _ (by simp [F]) _ (by simp [F]) sz
  have zk':f z<f k:=P.mono _ (by simp [F]) _ (by simp [F]) zk
  have kh':f k<f h:=P.mono _ (by simp [F]) _ (by simp [F]) kh
  have Q':DirectPin (f s) (f z) (f h):=Q.map PC (by simp [F]) (by simp [F]) (by simp [F])
  rcases H (f s) js.le su with ⟨p,c,ps,sc,cu,C⟩|⟨NP,_,_⟩
  · have hc:f h≤c:=by
      by_contra! ch
      have V:f h<δ:=((P.bound _ (by simp [F])).le.trans
        ((reach_le R).trans mt)).trans_lt U.base.bound
      have G:=Q'.motion (C.low.trans_le ps) sz'
      have Md:=QuietObstruction.anchored hreg U le_rfl G V
        ((P.bound _ (by simp [F])).le.trans ((reach_le R).trans mt))
      exact sz'.ne (C.fixedAbove G.2 V ch Md (i:=1) (by decide) ps sc)
    have eq:f h=c:=hc.antisymm (le_of_not_gt (fun hc'=>
      (C.nativeImmediate _ _ _ ps sz' hc' Q').2 zk' kh'))
    exact ⟨p,c,f s,f z,f k,ps,sz',zk',eq ▸ kh',cu,C,eq ▸ Q'⟩
  · exact (NP _ _ sz' Q').elim

#print axioms maximal_native_cut
#print axioms extend_piece_or_residual
#print axioms terminal_forces_real_residual
#print axioms strict_failure_reflects_exact_cap
end LogicUnity.CrossRepo.DotEClosurePacketFrontier

import LogicUnity.CrossRepo.DotEClosurePacketFrontier
import LogicUnity.CrossRepo.DotEClosureAnchorConcentration

namespace LogicUnity.CrossRepo.DotEClosureAnchorFork
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosure JointPinsClosureStuckLimit JointPinsFiniteGapRigidity
open DotEClosureSubcapSweep DotEClosurePacketFrontier
open DotEClosureSubcapCover DotEClosurePacketGeometry DotEClosurePacketLayer
open DotEClosureAnchorConcentration
open SubtleOmega
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {b w x y m a v ell : Ω}
local notation "G" => Response 2 (triple b x a) (triple b y a) E E

/-- The same strict concentration argument applies at every
tested point v in the moving interval x≤v<y. No assumption that
the named target x is itself a Reach-root. -/
theorem interval_unmarked_limit (Q:Motion b a x y) (bw:b<w) (wx:w<x)
    (ym:y<m) (M:Marked G a w w) (xv:x≤v) (vy:v<y)
    (Min:∀ z q,w≤z→z<x→q<m→¬Motion b a z q) :
    ∃ ell,w<ell∧ell≤x∧(∀ z<ell,Marked G a z v)∧
       ¬Marked G a ell v∧(∀ z<ell,∃ s,z<s∧s<ell) := by
  classical
  have nx:¬Marked G a x v:=by
    rintro ⟨A,Al,H⟩
    let F:=A∪{v,y}
    obtain ⟨f,P⟩:=Q.2.respond F (by
      intro z hz
      rcases Finset.mem_union.mp hz with h|h
      · exact Al _ h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      exacts [vy.trans Q.hi,Q.hi])
    have fy:f y=x:=P.pin 1 (by decide) (by simp [F,triple,cons])
    exact (H F f P Finset.subset_union_left).not_gt
      ((P.mono _ (by simp [F]) _ (by simp [F]) vy).trans_eq fy)
  let S:Set Ω:={p|¬Marked G a p v}
  obtain ⟨ell,N,least⟩:=wellFounded_lt.has_min S ⟨x,nx⟩
  have Mark:∀ z<ell,Marked G a z v:=by
    intro z zl
    by_contra K
    exact least z K zl
  have ex:ell≤x:=le_of_not_gt (least x nx)
  have we:w<ell:=by
    by_contra! ew
    obtain ⟨A,Al,H⟩:=M
    apply N
    refine ⟨A∪{w,v},?_,?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with h|h
      · exact Al _ h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      exacts [wx.trans (Q.1.trans Q.hi),vy.trans Q.hi]
    intro F f P I
    exact ew.trans ((H F f P (Finset.subset_union_left.trans I)).trans
      (P.mono _ (I (by simp)) _ (I (by simp)) (wx.trans_le xv)).le)
  refine ⟨ell,we,ex,Mark,N,?_⟩
  intro z zl
  by_contra! no
  have K:z⋖ell:=⟨zl,fun s zs sl=>(no s zs).not_gt sl⟩
  have wz:w≤z:=le_of_not_gt (fun zw=>K.2 zw we)
  have zx:z<x:=zl.trans_le ex
  obtain ⟨A,Al,H⟩:=Mark z zl
  have N':¬Marked G a ell v:=N
  unfold Marked at N'
  push Not at N'
  apply Min z v wz zx (vy.trans ym)
  refine ⟨zx.trans_le xv,unfold_E.mpr ⟨trip_shape (bw.trans_le wz)
    (zx.le.trans xv) (vy.trans Q.hi),?_⟩⟩
  intro F Fl
  let T:=F∪A∪{v}
  obtain ⟨B,f,P,I,U⟩:=N' T (by
    intro r hr
    simp only [T,Finset.mem_union,Finset.mem_singleton] at hr
    rcases hr with (h|h)|rfl
    exacts [Fl _ h,Al _ h,vy.trans Q.hi])
  have IF:F⊆B:=Finset.subset_union_left.trans (Finset.subset_union_left.trans I)
  have IA:A⊆B:=Finset.subset_union_right.trans (Finset.subset_union_left.trans I)
  have fv:f v=z:=(K.le_of_lt U).antisymm (H B f P IA)
  refine ⟨f,fun _ p _ q l=>P.mono _ (IF p) _ (IF q) l,
    fun _ p l=>P.fix _ (IF p) l,?_,fun _ p=>P.bound _ (IF p),
    fun n s t e onF=>P.keep n s t e (fun i hi=>⟨IF (onF i hi).1,IF (onF i hi).2⟩)⟩
  intro i hi pi
  interval_cases i
  · exact P.pin 0 (by decide) (IF pi)
  · exact fv
  · exact ((lt_irrefl a) (Fl a pi)).elim

/-- Cofinal common-cap roots follow from a concentration at any
root v in the moving interval. -/
theorem concentration_at_root (hreg:OmegaRegular Ω) (Q:Motion b a x y)
    (K:m⋖a) (ym:y<m) (L:PrefixLevel b m) (R:Reach v m) (vm:v<m)
    (wel:w<ell) (ex:ell≤x) (Marks:∀ z<ell,Marked G a z v)
    (N:¬Marked G a ell v) (Lim:∀ z<ell,∃ s,z<s∧s<ell) :
    ReachCofinal ell m ∧ Reach ell m := by
  classical
  obtain ⟨A,Al,H⟩:=L
  have Cof:ReachCofinal ell m:=by
    intro z zl
    obtain ⟨s,zs,sl⟩:=Lim z zl
    obtain ⟨B,Bl,H'⟩:=Marks s sl
    let F:=A∪B∪{v,m}
    have N':¬Marked G a ell v:=N
    unfold Marked at N'
    push Not at N'
    obtain ⟨T,f,P,I,fv⟩:=N' F (by
      intro r hr
      simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with (h|h)|rfl|rfl
      exacts [(Al _ h).trans_lt K.lt,Bl _ h,vm.trans K.lt,K.lt])
    have IA:A⊆T:=Finset.subset_union_left.trans (Finset.subset_union_left.trans I)
    have IB:B⊆T:=Finset.subset_union_right.trans (Finset.subset_union_left.trans I)
    have vmT:v∈T:=I (by simp [F])
    have mT:m∈T:=I (by simp [F])
    have PC:PosCopy a b T f:=⟨P.mono,P.fix,P.bound,P.keep⟩
    have fm':m≤f m:=H T IA a b f PC (by
      intro r hr rb
      rcases rb.eq_or_lt with rfl|rb
      · exact P.pin 0 (by decide) hr
      · exact P.fix _ hr rb)
    have fm:f m=m:=(K.le_of_lt (P.bound _ mT)).antisymm fm'
    have R':Reach (f v) (f m):=P.keep 0 _ _ R (fun _ _=>⟨vmT,mT⟩)
    exact ⟨f v,zs.trans_le (H' T f P IB),fv,fm ▸ R'⟩
  exact ⟨Cof,Cof.closed hreg wel (ex.trans (Q.1.trans ym).le)⟩

/-- A root-free interval is bounded by two consecutive common-cap
roots, the final one possibly the cap itself. Their gap is a true
ReachParent, not merely an order gap. -/
theorem adjacent_root_gap (hreg:OmegaRegular Ω) (bm:b<x) (xy:x<y) (ym:y<m)
    (R:Reach b m) (No:∀ v,x≤v→v≤y→¬Reach v m) :
    ∃ p q,b≤p∧p<x∧y<q∧q≤m∧Reach p m∧Reach q m∧ReachParent p q := by
  classical
  let S:Set Ω:={r| r≤x∧Reach r m}
  let Upper:Set Ω:={r|∀ s∈S,s≤r}
  have xu:x∈Upper:=fun _ H=>H.1
  obtain ⟨p,pu,Min⟩:=wellFounded_lt.has_min Upper ⟨x,xu⟩
  have bp:b≤p:=pu b ⟨bm.le,R⟩
  have px:p≤x:=le_of_not_gt (Min x xu)
  have Rp:Reach p m:=by
    by_contra Nr
    have bp':b<p:=bp.lt_of_ne (fun eq=>Nr (eq ▸ R))
    apply Nr
    refine ReachCofinal.closed hreg ?_ bp' (px.trans (xy.trans ym).le)
    intro z zp
    have zh:z∉Upper:=fun hh=>Min z hh zp
    change ¬∀ s∈S,s≤z at zh
    push Not at zh
    obtain ⟨s,hs,zs⟩:=zh
    exact ⟨s,zs,(pu s hs).lt_of_ne (fun eq=>Nr (eq ▸ hs.2)),hs.2⟩
  have px':p<x:=px.lt_of_ne (fun eq=>No x le_rfl xy.le (eq ▸ Rp))
  let Roots:Set Ω:={r|y<r∧Reach r m}
  obtain ⟨q,⟨yq,Rq⟩,MinQ⟩:=wellFounded_lt.has_min Roots ⟨m,ym,reach_refl m⟩
  have qm:q≤m:=reach_le Rq
  refine ⟨p,q,bp,px',yq,qm,Rp,Rq,⟨px'.trans (xy.trans yq),Rp.lower
    (px'.trans (xy.trans yq)).le qm,?_⟩⟩
  intro s ps sq Rs
  have Rsm:=reach_trans Rs Rq
  rcases le_or_gt s x with sx|xs
  · exact ps.not_ge (pu s ⟨sx,Rsm⟩)
  rcases le_or_gt s y with sy|ys
  · exact No s xs.le sy Rsm
  exact MinQ s ⟨ys,Rsm⟩ sq

/-- Exact fork for a minimal actual high motion with fixed cap.
Either there is a genuine cofinal common-cap root at/below the
target, or the whole moving band lies in a ReachParent gap. -/
theorem root_or_parent_gap (hreg:OmegaRegular Ω) (Q:Motion b a x y)
    (K:m⋖a) (ym:y<m) (L:PrefixLevel b m) (Top:IsGreatest {z|Reach b z} m)
    (bw:b<w) (wx:w<x) (M:Marked G a w w)
    (Min:∀ z q,w≤z→z<x→q<m→¬Motion b a z q) :
    (∃ ell,w<ell∧ell≤x∧ReachCofinal ell m∧Reach ell m) ∨
    ∃ p q,b≤p∧p<x∧y<q∧q≤m∧Reach p m∧Reach q m∧ReachParent p q∧
      (∀ v,x≤v→v≤y→∃ c,c<m∧IsGreatest {z|Reach v z} c) := by
  classical
  by_cases E:∃ v,x≤v∧v≤y∧Reach v m
  · left
    obtain ⟨v,xv,vy,R⟩:=E
    rcases vy.eq_or_lt with eq|vy
    · subst v
      obtain ⟨ell,wel,ex,Marks,N,Lim⟩:=least_unmarked_limit Q bw wx ym M Min
      have Rx:Reach x m:=by
        obtain ⟨F,f,Sub,hx,hm,P,_,fm⟩:=cap_response Q K ym L N {y} (by simpa using Q.hi)
        have fy:y∈F:=Sub (by simp)
        have Ry:Reach (f y) (f m):=P.keep 0 _ _ R (fun _ _=>⟨fy,hm⟩)
        have fy':f y=x:=P.pin 1 (by decide) fy
        exact fm ▸ fy' ▸ Ry
      obtain ⟨C,Rl⟩:=concentration_at_root hreg Q K ym L Rx (Q.1.trans ym) wel ex Marks N Lim
      exact ⟨ell,wel,ex,C,Rl⟩
    obtain ⟨ell,wel,ex,Marks,N,Lim⟩:=interval_unmarked_limit Q bw wx ym M xv vy Min
    obtain ⟨C,Rl⟩:=concentration_at_root hreg Q K ym L R (vy.trans ym) wel ex Marks N Lim
    exact ⟨ell,wel,ex,C,Rl⟩
  right
  push Not at E
  obtain ⟨p,q,bp,px,yq,qm,Rp,Rq,Par⟩:=adjacent_root_gap hreg (bw.trans wx) Q.1 ym Top.1 E
  refine ⟨p,q,bp,px,yq,qm,Rp,Rq,Par,?_⟩
  intro v xv vy
  have Rv:Reach b v:=(show Reach b m from Top.1).lower ((bw.trans wx).le.trans xv) (vy.trans ym.le)
  obtain ⟨c,T,cm⟩:=reach_subtop Top Rv
  exact ⟨c,cm.lt_of_ne (fun eq=>E v xv vy (eq ▸ T.1)),T⟩

#print axioms interval_unmarked_limit
#print axioms concentration_at_root
#print axioms adjacent_root_gap
#print axioms root_or_parent_gap
end LogicUnity.CrossRepo.DotEClosureAnchorFork

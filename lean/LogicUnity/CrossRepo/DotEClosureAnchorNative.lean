import LogicUnity.CrossRepo.DotEClosureAnchorFork
import LogicUnity.CrossRepo.DotEClosureAnchorConcentration

namespace LogicUnity.CrossRepo.DotEClosureAnchorNative
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosure JointPinsClosureStuckLimit JointPinsFiniteGapRigidity
open DotEClosureSubcapSweep DotEClosurePacketFrontier
open DotEClosureSubcapCover DotEClosurePacketGeometry DotEClosurePacketLayer
open DotEClosureAnchorConcentration DotEClosureAnchorFork
open SubtleOmega
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {q d t δ r l a w k c j u m p h b A x y : Ω}

local notation "G" => Response 2 (triple b x A) (triple b y A) E E

/-- An actual common-cap direct-pin source strictly below the
moving target. Being such a source is preserved by finite
positive copies fixing the common cap and respecting the bounds. -/
def PinRoot (u m x s:Ω) : Prop :=
  u≤s∧s<x∧Reach s m∧∃ z h,s<z∧z<h∧h<x∧DirectPin s z h

theorem pinRoot_cofinal {s:Ω} (R:PinRoot u m x s) : ReachCofinal s s := by
  obtain ⟨_,_,_,z,h,sz,_,_,Q⟩:=R
  exact Q.cofinal sz

/-- If a bounded family of pin roots is infinite, it has a true
limit of cofinal common-cap roots. This is a second-order root
accumulation, not simply arbitrarily many isolated order points. -/
theorem pinRoot_accumulation (hreg:OmegaRegular Ω)
    (ux:u<x) (xm:x<m) (Inf:({s:Ω|PinRoot u m x s}).Infinite) :
    ∃ ell,u<ell∧ell≤x∧ReachCofinal ell m∧Reach ell m∧
      ∀ z<ell,∃ s,z<s∧s<ell∧PinRoot u m x s∧ReachCofinal s s := by
  classical
  let P:Set Ω:={s | PinRoot u m x s}
  let Cuts (z:Ω):Set Ω:=P ∩ Set.Iio z
  have Ix:(Cuts x).Infinite:=Inf.mono (fun s hs=>⟨hs,hs.2.1⟩)
  obtain ⟨ell,I,Min⟩:=wellFounded_lt.has_min {z|(Cuts z).Infinite} ⟨x,Ix⟩
  have ex:ell≤x:=le_of_not_gt (Min x Ix)
  obtain ⟨s,hs⟩:=I.nonempty
  have ue:u<ell:=hs.1.1.trans_lt hs.2
  have Cof:∀ z<ell,∃ s,z<s∧s<ell∧PinRoot u m x s∧ReachCofinal s s:=by
    intro z zl
    by_contra! N
    have F:(Cuts z).Finite:=Classical.byContradiction (fun J=>Min z J zl)
    exact I ((F.insert z).subset (by
      intro s hs
      have sz:s≤z:=le_of_not_gt (fun zs=>N s zs hs.2 hs.1 (pinRoot_cofinal hs.1))
      rcases sz.eq_or_lt with eq|lt
      · exact Or.inl eq
      exact Or.inr ⟨hs.1,lt⟩))
  have R:ReachCofinal ell m:=by
    intro z zl
    obtain ⟨s,zs,se,Pr,_⟩:=Cof z zl
    exact ⟨s,zs,se,Pr.2.2.1⟩
  exact ⟨ell,ue,ex,R,R.closed hreg ue (ex.trans xm.le),Cof⟩

variable (hreg:OmegaRegular Ω)
variable (B:PacketFarRoof hreg d r a w k c l t δ)
variable (U:QuietObstruction q d t δ)
variable (L:LayerEnd c j)
variable (Xmax:MaxPacketCover hreg d r t δ)

include hreg B U L in
/-- The minimal-target reduction is justified for the real
native residual: every post-pivot target at this same roof has
the marked pivot, and the pivot itself cannot be a target. -/
theorem actual_minimal_anchor (ju:j<u) (ml:m≤l)
    (H:NativeAnchoredPrefix d t δ j u) (Top:IsGreatest {z|Reach u z} m)
    (up:u<p) (K:p⋖h) (Q:DirectPin u p h)
    (Ares:AnchorResidual j u p h m δ) :
    ∃ b A x y,j<b∧b<u∧m⋖A∧A<δ∧h<m∧p<x∧y<m∧
      IsGreatest {z|Reach b z} m∧PrefixLevel b m∧Motion b A x y∧
      Marked (Response 2 (triple b x A) (triple b y A) E E) A p p∧
      Marked (Response 2 (triple b x A) (triple b y A) E E) A u u∧
      (∀ z q,p≤z→z<x→q<m→¬Motion b A z q) := by
  classical
  obtain ⟨b,A,x,y,jb,bu,Km,Av,hm,px,ym,T,Lev,M,Mark,No⟩:=Ares
  let S:Set Ω:={x|p≤x∧∃ y,y<m∧Motion b A x y}
  obtain ⟨x,X,Min⟩:=wellFounded_lt.has_min S ⟨x,px.le,y,ym,M⟩
  obtain ⟨px,y,ym,M⟩:=X
  have db:d<b:=B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
  have Md:Marked (Response 2 (triple b x A) (triple b y A) E E) A d d:=by
    refine ⟨{d},?_,?_⟩
    · intro z hz
      obtain rfl:=Finset.mem_singleton.mp hz
      exact db.trans (M.lo.trans (M.1.trans M.hi))
    intro F f R I
    exact (R.fix d (I (by simp)) db).ge
  have Mp:=DotEClosurePacketSweep.native_pin_target_mark hreg B U L ju H Top.1
    (ml.trans B.top.bound) up K Q M.2 Av (i:=1) (by decide) Md px ym.le (hm.trans Km.lt)
  have px':p<x:=px.lt_of_ne (fun eq=>M.1.ne
    (marked_finite M.2 Mp (i:=1) (by decide) (eq ▸ FiniteLayer.base p)))
  have Ruy:Reach u y:=(show Reach u m from Top.1).lower (up.le.trans (px.trans M.1.le)) ym.le
  have Mu:Marked (Response 2 (triple b x A) (triple b y A) E E) A u u:=by
    rcases DotEClosurePacketSweep.native_cofinal_row hreg B U L ju
      ((reach_le Top.1).trans (ml.trans B.top.bound)) H (Q.cofinal up)
      M.2 Av (i:=1) (by decide) (up.le.trans (px.trans M.1.le))
      (ym.le.trans (ml.trans B.top.bound)) Ruy Md with Z|⟨K',_⟩
    · exact Z.1
    exact (K'.2 ym Km.lt).elim
  exact ⟨b,A,x,y,jb,bu,Km,Av,hm,px',ym,T,Lev,M,Mp,Mu,
    fun z q pz zx qm Q=>Min z ⟨pz,q,qm,Q⟩ zx⟩

/-- A finite-support lemma: include the native pin witnesses of
every source in a prescribed finite set. -/
theorem root_witness_test (Q:Motion b A x y) (F:Finset Ω)
    (Roots:∀ s∈F,PinRoot u m x s) :
    ∃ T:Finset Ω,(∀ z∈T,z<A)∧∀ s∈F,s∈T∧∃ z h,z∈T∧h∈T∧s<z∧z<h∧h<x∧DirectPin s z h := by
  classical
  induction F using Finset.induction_on with
  | empty=>exact ⟨∅,by simp,by simp⟩
  | insert s F hs ih =>
    obtain ⟨T,TL,HT⟩:=ih (fun _ p=>Roots _ (Finset.mem_insert_of_mem p))
    obtain ⟨_,_,_,z,h,sz,zh,hx,P⟩:=Roots s (by simp)
    refine ⟨T∪{s,z,h},?_,?_⟩
    · intro r hr
      rcases Finset.mem_union.mp hr with hr|hr
      · exact TL _ hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl|rfl
      exacts [sz.trans (zh.trans (hx.trans (Q.1.trans Q.hi))),
        zh.trans (hx.trans (Q.1.trans Q.hi)),hx.trans (Q.1.trans Q.hi)]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact ⟨by simp,z,h,by simp,by simp,sz,zh,hx,P⟩
    obtain ⟨rT,z,h,zT,hT,rz,zh,hx,P⟩:=HT _ hr
    exact ⟨Finset.mem_union_left _ rT,z,h,Finset.mem_union_left _ zT,
      Finset.mem_union_left _ hT,rz,zh,hx,P⟩

/-- Strong shift alternative, given arbitrary finite tests:
if no reply can stabilize u and its pivot after adjoining one
finite test, that shifts every prescribed finite family of
common-cap pin roots. The bounded family must actually be infinite. -/
theorem forced_shift_infinite (Q:Motion b A x y) (up:u<p) (K:p⋖h)
    (hx:h<x) (R:Reach u m) (Pin:DirectPin u p h)
    (Shift:∀ F:Finset Ω,(∀ z∈F,z<A)→
      ∃ T f,F⊆T∧u∈T∧m∈T∧y∈T∧G T f∧f m=m∧u<f u) :
    ({s:Ω|PinRoot u m x s}).Infinite := by
  classical
  by_contra N
  have Fin:({s:Ω|PinRoot u m x s}).Finite:=Classical.byContradiction N
  let S:=Fin.toFinset
  have uS:u∈S:=by
    apply Fin.mem_toFinset.mpr
    exact ⟨le_rfl,up.trans (K.lt.trans hx),R,p,h,up,K.lt,hx,Pin⟩
  obtain ⟨T,TL,HT⟩:=root_witness_test Q S (fun s hs=>Fin.mem_toFinset.mp hs)
  obtain ⟨F,f,I,hu,hm,hy,P,fm,shift⟩:=Shift T TL
  have fy:f y=x:=P.pin 1 (by decide) hy
  have sf:∀ s∈S,s∈F:=fun s hs=>I (HT s hs).1
  have im:∀ s∈S,PinRoot u m x (f s):=by
    intro s hs
    obtain ⟨us,sx,Rs,_⟩:=Fin.mem_toFinset.mp hs
    obtain ⟨sT,z,h,zT,hT,sz,zh,hx,Q'⟩:=HT s hs
    have fs:u<f s:=us.eq_or_lt.elim (fun eq=>(congrArg f eq) ▸ shift)
      (fun lt=>shift.trans (P.mono _ hu _ (sf s hs) lt))
    have Rh:Reach (f s) (f m):=P.keep 0 _ _ Rs (fun _ _=>⟨sf s hs,hm⟩)
    refine ⟨fs.le, (P.mono _ (sf s hs) _ hy (sx.trans Q.1)).trans_eq fy,
      fm ▸ Rh,f z,f h,P.mono _ (sf s hs) _ (I zT) sz,
      P.mono _ (I zT) _ (I hT) zh,(P.mono _ (I hT) _ hy (hx.trans Q.1)).trans_eq fy,?_⟩
    exact Q'.map ⟨P.mono,P.fix,P.bound,P.keep⟩ (sf s hs) (I zT) (I hT)
  have incl:S.image f⊆S:=by
    intro z hz
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hz
    exact Fin.mem_toFinset.mpr (im s hs)
  have un:u∉S.image f:=by
    rintro hz
    obtain ⟨s,hs,eq⟩:=Finset.mem_image.mp hz
    have us: u≤s:=(Fin.mem_toFinset.mp hs).1
    have lt:u<f s:=us.eq_or_lt.elim (fun e=>(congrArg f e) ▸ shift)
      (fun e=>shift.trans (P.mono _ hu _ (sf s hs) e))
    exact lt.ne' eq
  have inj:Set.InjOn f (↑S:Set Ω):=by
    intro s hs z hz eq
    exact le_antisymm (le_of_not_gt (fun gt=>(P.mono _ (sf z hz) _ (sf s hs) gt).ne eq.symm))
      (le_of_not_gt (fun lt=>(P.mono _ (sf s hs) _ (sf z hz) lt).ne eq))
  have incl':insert u (S.image f)⊆S:=by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    exacts [uS,incl hz]
  have card:=Finset.card_le_card incl'
  rw [Finset.card_insert_of_notMem un,Finset.card_image_of_injOn inj] at card
  omega

/-- Actual high responses either admit joint fixed pivot replies
on every finite test or force a true limit of cofinal common-cap
native pin sources. -/
theorem fixed_pivot_or_accumulation (hreg:OmegaRegular Ω) (Q:Motion b A x y)
    (Km:m⋖A) (ym:y<m) (Lev:PrefixLevel b m)
    (up:u<p) (K:p⋖h) (hx:h<x) (Pin:DirectPin u p h)
    (R:Reach u m) (Single:SinglePin u) (Mu:Marked G A u u) :
    (∀ F:Finset Ω,(∀ z∈F,z<A)→
      ∃ T f,F⊆T∧G T f∧f m=m∧f u=u∧f p=p) ∨
    ∃ ell,u<ell∧ell≤x∧ReachCofinal ell m∧Reach ell m∧
      ∀ z<ell,∃ s,z<s∧s<ell∧PinRoot u m x s∧ReachCofinal s s := by
  classical
  by_cases Fix:∀ F:Finset Ω,(∀ z∈F,z<A)→
      ∃ T f,F⊆T∧G T f∧f m=m∧f u=u∧f p=p
  · exact .inl Fix
  right
  push Not at Fix
  obtain ⟨F0,L0,No⟩:=Fix
  obtain ⟨W0,Al,H⟩:=Lev
  obtain ⟨J,Jl,W⟩:=Mu
  have Shift:∀ F:Finset Ω,(∀ z∈F,z< A)→
      ∃ T f,F⊆T∧u∈T∧m∈T∧y∈T∧G T f∧f m=m∧u<f u := by
    intro F FL
    let T:=F∪F0∪W0∪J∪{u,p,h,m,y}
    have TL:∀ z∈T,z<A:=by
      intro z hz
      simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with (((hh|hh)|hh)|hh)|rfl|rfl|rfl|rfl|rfl
      exacts [FL _ hh,L0 _ hh,(Al _ hh).trans_lt Km.lt,Jl _ hh,
        up.trans (K.lt.trans (hx.trans (Q.1.trans Q.hi))),K.lt.trans (hx.trans (Q.1.trans Q.hi)),
        hx.trans (Q.1.trans Q.hi),Km.lt,Q.hi]
    obtain ⟨f,P⟩:=Q.2.respond T TL
    have uT:u∈T:=by simp [T]
    have pT:p∈T:=by simp [T]
    have hT:h∈T:=by simp [T]
    have mT:m∈T:=by simp [T]
    have PC:PosCopy A b T f:=⟨P.mono,P.fix,P.bound,P.keep⟩
    have mge:m≤f m:=H T (by intro z hz; simp [T,hz]) A b f PC (by
      intro z hz zb
      rcases zb.eq_or_lt with rfl|zb
      · exact P.pin 0 (by decide) hz
      exact P.fix _ hz zb)
    have fm:f m=m:=(Km.le_of_lt (P.bound _ mT)).antisymm mge
    have fu:u≤f u:=W T f P (by intro z hz; simp [T,hz])
    have shift:u<f u:=fu.lt_of_ne (by
      intro eq
      have eq':f u=u:=eq.symm
      have P':DirectPin (f u) (f p) (f h):=Pin.map PC uT pT hT
      have strict:f u<f p:=P.mono _ uT _ pT up
      rw [eq'] at P' strict
      have fp:f p=p:=Single P' strict Pin up
      exact No T f (by intro z hz; simp [T,hz]) P fm eq' fp)
    exact ⟨T,f,(by intro z hz; simp [T,hz]),uT,mT,(by simp [T]),P,fm,shift⟩
  exact pinRoot_accumulation hreg (up.trans (K.lt.trans hx)) (Q.1.trans ym)
    (forced_shift_infinite Q up K hx R Pin Shift)

#print axioms pinRoot_cofinal
#print axioms pinRoot_accumulation
#print axioms actual_minimal_anchor
#print axioms root_witness_test
#print axioms forced_shift_infinite
#print axioms fixed_pivot_or_accumulation
end LogicUnity.CrossRepo.DotEClosureAnchorNative

import LogicUnity.CrossRepo.DotEClosureAnchorNative
import LogicUnity.CrossRepo.JointPinsOriginRigidity
import LogicUnity.CrossRepo.JointPinsRaiseMaximum

namespace LogicUnity.CrossRepo.DotEClosurePinOriginLimit
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsClosure JointPinsClosureStuckLimit JointPinsFiniteGapRigidity
open JointPinsOriginRigidity DotEClosureAnchorNative DotEClosureAnchorConcentration
open SubtleOmega
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {d b s z h r v k ell x m u : Ω}

/-- Long native pins force cofinally many actual native origins
of their own source. More than mere Reach-cofinality: a positive
pin witness of the predecessor's cofinality is reflected. -/
theorem long_pin_source_origins (hreg:OmegaRegular Ω) (Q:DirectPin s z h)
    (sz:s<z) (Long:∃ k,z<k∧k<h) :
    ∀ b<s,∃ v,b<v∧v<s∧Reach v s∧ReachCofinal v v∧
      ∃ k', k'<h∧DirectPin v s k' := by
  classical
  haveI:NoMaxOrder Ω:=hreg.noMaxOrder
  obtain ⟨k,zk,kh⟩:=Long
  obtain ⟨znext,K⟩:=exists_covBy_of_noMaxOrder z
  have zh':znext<h:=(le_of_not_gt (K.2 zk)).trans_lt kh
  have Short:DirectPin s z znext:=Q.pull (reach_refl _) sz K
  intro b bs
  let F:Finset Ω:={b,s,z,znext}
  obtain ⟨f,P⟩:=Q.respond F (by
    intro t ht
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    exacts [bs.trans (sz.trans (zk.trans kh)),sz.trans (zk.trans kh),zk.trans kh,zh'])
  have fb:f b=b:=P.fix _ (by simp [F]) bs
  have fz:f z=s:=P.pin 0 (by decide) (show z∈F by simp [F])
  have bs':b<f s:=fb.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) bs)
  have ss':f s<s:=(P.mono _ (by simp [F]) _ (by simp [F]) sz).trans_eq fz
  have PC:PosCopy h s F f:=⟨P.mono,P.fix,P.bound,P.keep⟩
  have Q':DirectPin (f s) s (f znext):=fz ▸ Short.map PC (by simp [F]) (by simp [F]) (by simp [F])
  exact ⟨f s,bs',ss',Q'.reach,Q'.cofinal ss',f znext,P.bound _ (by simp [F]),Q'⟩

/-- In particular a long pin is impossible at a source with
finitely many proper pin origins, regardless of the cap. -/
theorem long_pin_infinite_origins (hreg:OmegaRegular Ω)
    (ds:d<s) (Q:DirectPin s z h) (sz:s<z) (Long:∃ k,z<k∧k<h) :
    ({v:Ω|PinnedFrom d v s}).Infinite := by
  classical
  by_contra N
  have Fin:({v:Ω|PinnedFrom d v s}).Finite:=Classical.byContradiction N
  let S:=Fin.toFinset
  let T:=insert d S
  have Tne:T.Nonempty:=⟨d,by simp [T]⟩
  let b:=T.max' Tne
  have bs:b<s:=by
    have mem:=T.max'_mem Tne
    simp only [T,Finset.mem_insert] at mem
    rcases mem with e|e
    · exact e.trans_lt ds
    exact (Fin.mem_toFinset.mp e).lt
  obtain ⟨v,bv,vs,R,C,k,kh,P⟩:=long_pin_source_origins hreg Q sz Long b bs
  have dv:d<v:=(T.le_max' d (by simp [T])).trans_lt bv
  have vS:v∈S:=Fin.mem_toFinset.mpr ⟨dv,vs,k,P⟩
  exact bv.not_ge (T.le_max' v (by simp [T,vS]))

/-- Exact maximum repair gives an unconditional *source* limit
law for direct pins to the same target. It needs real Reach
from the approximating sources to the limit, not merely an
order-convergent family of finite copies. -/
theorem direct_pin_source_limit (br:b<r) (rv:r<v) (K:v⋖k)
    (Cof:∀ q<r,∃ s,q<s∧s<r∧Reach s r∧∃ h,DirectPin s v h) :
    DirectPin r v k := by
  classical
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j ij jn
    obtain rfl : i=0 := by omega
    obtain rfl : j=1 := by omega
    exact rv.trans K.lt
  · intro i j ij jn
    obtain rfl : i=0 := by omega
    obtain rfl : j=1 := by omega
    exact K.lt
  · intro i hi
    interval_cases i
    exacts [rv.le,le_rfl]
  intro F Fl
  let T:=insert b (F.filter (·<r))
  have Tne:T.Nonempty:=⟨b,by simp [T]⟩
  let q:=T.max' Tne
  have qr:q<r:=by
    have mem:=T.max'_mem Tne
    simp only [T,Finset.mem_insert,Finset.mem_filter] at mem
    rcases mem with eq|⟨_,h⟩
    exacts [eq.trans_lt br,h]
  obtain ⟨s,qs,sr,R,h,P⟩:=Cof q qr
  let F':=insert v F
  have Low:∀ z∈F',z<h:=by
    intro z hz
    have vh:=P.shape.right 0 1 (by decide) le_rfl
    rcases Finset.mem_insert.mp hz with rfl|hz
    exacts [vh,(K.le_of_lt (Fl _ hz)).trans_lt vh]
  obtain ⟨f,Q⟩:=P.respond F' Low
  have I:F⊆F':=Finset.subset_insert _ _
  have fv:f v=s:=Q.pin 0 (by decide) (show v∈F' by simp [F'])
  have R':Reach (f v) r:=fv.symm ▸ R
  have low:∀ z∈F,z≤v:=fun z hz=>K.le_of_lt (Fl z hz)
  have O:OrderOn F f:=fun _ p _ q g=>Q.mono _ (I p) _ (I q) g
  let g:=Function.update f v r
  refine ⟨g,O.top low (fv.trans_le sr.le),?_,?_,?_,?_⟩
  · intro z hz zr
    change z<r at zr
    have zq:z≤q:=T.le_max' _ (by simp [T,hz,zr])
    exact (Function.update_of_ne (zr.trans rv).ne _ _).trans (Q.fix _ (I hz) (zq.trans_lt qs))
  · intro i hi hz
    interval_cases i
    · exact Function.update_self ..
    · exact (lt_irrefl _ (Fl _ hz)).elim
  · intro z hz
    rcases (low z hz).eq_or_lt with eq|lt
    · subst z
      exact (show g v=r from Function.update_self ..).trans_lt (rv.trans K.lt)
    exact (show g z=f z from Function.update_of_ne lt.ne _ _).trans_lt
      (((Q.mono _ (I hz) _ (by simp [F']) lt).trans_eq fv).trans (sr.trans (rv.trans K.lt)))
  · intro n x y e onF
    exact (top_iff O low onF R').mpr
      (Q.keep _ _ _ e (fun i hi=>⟨I (onF i hi).1,I (onF i hi).2⟩))

/-- Crossing pin roots at a limit yield a genuine pin from the
limit. If a common-cap root v sits beyond ell and is no later
than cofinally many earlier pin targets, pull all those targets
to v and apply the source limit law. -/
theorem promote_crossing_root_limit (hreg:OmegaRegular Ω) (bm:b<ell)
    (ev:ell<v) (vx:v<x) (xm:x<m) (Rm:Reach v m)
    (Cof:∀ q<ell,∃ s,q<s∧s<ell∧u≤s∧Reach s m∧
      ∃ z h,v≤z∧s<z∧z<h∧h<x∧DirectPin s z h) :
    ∃ k,v⋖k∧k≤x∧DirectPin ell v k∧Reach ell m := by
  classical
  haveI:NoMaxOrder Ω:=hreg.noMaxOrder
  obtain ⟨k,K⟩:=exists_covBy_of_noMaxOrder v
  have kx:k≤x:=le_of_not_gt (K.2 vx)
  have Rcof:ReachCofinal ell m:=by
    intro q ql
    obtain ⟨s,qs,se,_,R,_⟩:=Cof q ql
    exact ⟨s,qs,se,R⟩
  have Rell:Reach ell m:=Rcof.closed hreg bm (ev.le.trans (vx.le.trans xm.le))
  have Pin:DirectPin ell v k:=direct_pin_source_limit bm ev K (by
    intro q ql
    obtain ⟨s,qs,se,us,R,z,h,vz,sz,zh,hx,P⟩:=Cof q ql
    exact ⟨s,qs,se,R.lower se.le (ev.le.trans (vx.le.trans xm.le)),k,
      P.pull (Rm.lower vz (zh.le.trans (hx.le.trans xm.le))) (se.trans ev) K⟩)
  exact ⟨k,K,kx,Pin,Rell⟩

/-- Largest-root cut lowering. If the moving interval lies
strictly below the last common-cap root, its motion already
exists at that smaller actual root roof, not only below the
successor of its own target. -/
theorem motion_below_greatest_root {y:Ω} (Q:Motion b h x y)
    (K:m⋖h) (ym:y<m) (Lev:PrefixLevel b m)
    (R:Reach r m) (rm:r<m) (yr:y<r)
    (Great:∀ s,s<m→Reach s m→s≤r)
    (N:¬Marked (Response 2 (triple b x h) (triple b y h) E E) h ell x) :
    Motion b r x y := by
  classical
  refine ⟨Q.1,unfold_E.mpr ⟨trip_shape Q.lo Q.1.le yr,?_⟩⟩
  intro F Fl
  let T:=insert r F
  obtain ⟨B,f,I,hx,hm,P,fx,fm⟩:=cap_response Q K ym Lev N T (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    exacts [rm.trans K.lt,(Fl _ hz).trans (rm.trans K.lt)])
  have rB:r∈B:=I (by simp [T])
  have sub:F⊆B:=(Finset.subset_insert _ _).trans I
  have R':Reach (f r) m:=fm ▸ P.keep 0 _ _ R (fun _ _=>⟨rB,hm⟩)
  have frm:f r<m:=(P.mono _ rB _ hm rm).trans_eq fm
  have fr:f r≤r:=Great _ frm R'
  refine ⟨f,fun _ p _ q l=>P.mono _ (sub p) _ (sub q) l,
    fun _ p l=>P.fix _ (sub p) l,?_ ,
    fun z hz=>(P.mono _ (sub hz) _ rB (Fl _ hz)).trans_le fr,
    fun n s t e onF=>P.keep n s t e (fun i hi=>⟨sub (onF i hi).1,sub (onF i hi).2⟩)⟩
  intro i hi pi
  interval_cases i
  · exact P.pin 0 (by decide) (sub pi)
  · exact P.pin 1 (by decide) (sub pi)
  · exact (lt_irrefl _ (Fl _ pi)).elim

/-- The cap of the reflected strict-pin obstruction contains a
source with cofinally many actual pin origins. This records
the precise multiplicity obstruction rather than an arbitrary
long exact-cap pin. -/
theorem reflected_failure_has_infinite_origins
    {q d t δ r l a w k c j u m:Ω} (hreg:OmegaRegular Ω)
    (B:DotEClosurePacketLayer.PacketFarRoof hreg d r a w k c l t δ)
    (U:QuietObstruction q d t δ) (L:LayerEnd c j)
    (ju:j<u) (mt:m≤t) (H:DotEClosureSubcapSweep.NativeAnchoredPrefix d t δ j u)
    (R:Reach u m) (Bad:DotEClosurePacketFrontier.StrictPinFailure u m) :
    ∃ p c s z k,p≤s∧s<z∧z<k∧k<c∧c<u∧
      DotEClosureSubcapSweep.SubcapNativePiece d t δ j p c∧DirectPin s z c∧
      ({v:Ω|PinnedFrom d v s}).Infinite := by
  obtain ⟨p,c,s,z,k,ps,sz,zk,kc,cu,C,Q⟩:=
    DotEClosurePacketFrontier.strict_failure_reflects_exact_cap hreg B U L ju mt H R Bad
  exact ⟨p,c,s,z,k,ps,sz,zk,kc,cu,C,Q,
    long_pin_infinite_origins hreg (C.low.trans_le ps) Q sz ⟨k,zk,kc⟩⟩

#print axioms motion_below_greatest_root
#print axioms reflected_failure_has_infinite_origins

#print axioms long_pin_source_origins
#print axioms long_pin_infinite_origins
#print axioms direct_pin_source_limit
#print axioms promote_crossing_root_limit
end LogicUnity.CrossRepo.DotEClosurePinOriginLimit

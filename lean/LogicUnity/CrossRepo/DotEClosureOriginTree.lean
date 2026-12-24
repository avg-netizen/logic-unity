import LogicUnity.CrossRepo.DotEClosurePinOriginLimit
import LogicUnity.CrossRepo.DotEClosureCapDescent

namespace LogicUnity.CrossRepo.DotEClosureOriginTree
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsClosure JointPinsClosureStuckLimit JointPinsFiniteGapRigidity
open JointPinsOriginRigidity DotEClosurePinOriginLimit
open SubtleOmega
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {d a b s v z h r : Ω}
variable (hreg:OmegaRegular Ω)
def Origins (d v:Ω) : Set Ω := {s | PinnedFrom d s v}

/- The pin relation really is a prefix tree of well-orders:
all earlier origins of an origin are precisely the earlier
origins of the ultimate target. -/
include hreg in
theorem origin_prefix (P:PinnedFrom d s v) (a:Ω) :
    PinnedFrom d a s ↔ PinnedFrom d a v ∧ a<s := by
  constructor
  · intro Q
    exact ⟨pinned_trans hreg Q P,Q.lt⟩
  · rintro ⟨Q,as⟩
    exact Q.trim hreg as P.reach

/- A proper limit of origins is itself an origin whenever
the upper target is fixed. This uses actual source-limit
continuity, not an assumption about ordinal CB derivatives. -/
include hreg in
theorem origin_closed_below (dr:d<r) (rv:r<v)
    (Cof:∀ z<r,∃ s,z<s∧s<r∧PinnedFrom d s v) :
    PinnedFrom d r v := by
  classical
  haveI:NoMaxOrder Ω:=hreg.noMaxOrder
  obtain ⟨k,K⟩:=exists_covBy_of_noMaxOrder v
  refine ⟨dr,rv,k,direct_pin_source_limit dr rv K ?_⟩
  intro q qr
  obtain ⟨s,qs,sr,P⟩:=Cof q qr
  exact ⟨s,qs,sr,P.reach.lower sr.le rv.le,P.pin⟩

/- The first infinite-origin target is a limit of actual
origins, not an infinite family trapped below a proper prefix. -/
include hreg in
theorem first_infinite_origin_cofinal (I:(Origins d s).Infinite)
    (Min:∀ z<s,(Origins d z).Finite) :
    d<s∧∀ z<s,∃ r,z<r∧r<s∧PinnedFrom d r s := by
  classical
  obtain ⟨v,V⟩:=I.nonempty
  have ds:d<s:=V.low.trans V.lt
  refine ⟨ds,?_⟩
  intro z zs
  by_contra! N
  let Upper:Set Ω:={r|∀ v∈Origins d s,v≤r}
  have zU:z∈Upper:=by
    intro v V
    exact le_of_not_gt (fun zv=>N v zv V.lt V)
  obtain ⟨r,rU,Least⟩:=wellFounded_lt.has_min Upper ⟨z,zU⟩
  have rs:r<s:=(le_of_not_gt (Least z zU)).trans_lt zs
  have dr:d<r:=V.low.trans_le (rU v V)
  have Pr:PinnedFrom d r s:=by
    by_contra Nr
    apply Nr
    apply origin_closed_below hreg dr rs
    intro a ar
    have aN:a∉Upper:=fun H=>Least a H ar
    change ¬∀ v∈Origins d s,v≤a at aN
    push Not at aN
    obtain ⟨v,V,av⟩:=aN
    exact ⟨v,av,(rU v V).lt_of_ne (fun e=>Nr (e ▸ V)),V⟩
  apply I
  refine ((Min r rs).insert r).subset ?_
  intro q Q
  rcases (rU q Q).eq_or_lt with eq|qr
  · exact Or.inl eq
  exact Or.inr ((origin_prefix hreg Pr q).mpr ⟨Q,qr⟩)

/- At the first infinite origin point every finite order rank
is attained exactly by an actual origin. Together with the
prefix identity and cofinality this gives an omega-chain, not
unrelated finite families at varying endpoints. -/
include hreg in
theorem first_infinite_origin_ranks (I:(Origins d s).Infinite)
    (Min:∀ z<s,(Origins d z).Finite) :
    ∀ n:ℕ,∃ (r:Ω) (T:Finset Ω),PinnedFrom d r s∧T.card=n∧
      ∀ v,PinnedFrom d v r↔v∈T := by
  classical
  obtain ⟨ds,Cof⟩:=first_infinite_origin_cofinal hreg I Min
  intro n
  induction n with
  | zero=>
    obtain ⟨r,R,Least⟩:=wellFounded_lt.has_min (Origins d s) I.nonempty
    refine ⟨r,∅,R,by simp,?_⟩
    intro v
    constructor
    · intro P
      exact (Least v (pinned_trans hreg P R) P.lt).elim
    · simp
  | succ n ih =>
    obtain ⟨r,T,R,card,HT⟩:=ih
    obtain ⟨q,rq,qs,Q⟩:=Cof r R.lt
    let Later:Set Ω:={v| r<v∧PinnedFrom d v s}
    obtain ⟨v,⟨rv,V⟩,Least⟩:=wellFounded_lt.has_min Later ⟨q,rq,Q⟩
    have rT:r∉T:=fun h=>lt_irrefl _ ((HT r).mpr h).lt
    refine ⟨v,insert r T,V,by rw [Finset.card_insert_of_notMem rT,card],?_⟩
    intro z
    constructor
    · intro Z
      have Zs:=pinned_trans hreg Z V
      rcases lt_trichotomy z r with zr|eq|rz
      · exact Finset.mem_insert_of_mem ((HT z).mp ((origin_prefix hreg R z).mpr ⟨Zs,zr⟩))
      · exact eq ▸ Finset.mem_insert_self _ _
      · exact (Least z ⟨rz,Zs⟩ Z.lt).elim
    · intro hz
      rcases Finset.mem_insert.mp hz with eq|hz
      · subst z
        exact (origin_prefix hreg V r).mpr ⟨R,rv⟩
      exact pinned_trans hreg ((HT z).mpr hz) ((origin_prefix hreg V r).mpr ⟨R,rv⟩)


/- Finite-prefix rigidity in an *infinite* origin tree:
when the eventual target stays fixed, no finite initial segment
of its origin order can fall below itself. This does not require
all origins of v to be finite. -/
include hreg in
theorem fixed_target_marks_finite_prefix (P:PinnedFrom d s v)
    (Fin:FiniteOrigins d s) {k:Ω} (K:v⋖k) :
    ∃ T:Finset Ω,(∀ z∈T,z≤k)∧∀ ⦃F c b f⦄,T⊆F→PosCopy c b F f→
       d≤f d→f v=v→s≤f s := by
  classical
  obtain ⟨S,HS⟩:=Fin
  let R:=insert s S
  let T:Finset Ω:={d,v,k}∪R
  have sS:s∉S:=fun p=>lt_irrefl _ ((HS s).mpr p).lt
  refine ⟨T,?_,?_⟩
  · intro z hz
    simp only [T,R,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with (rfl|rfl|rfl)|rfl|hz
    exacts [P.low.le.trans (P.lt.le.trans K.le),K.le,le_rfl,P.lt.le.trans K.le,
      ((HS z).mpr hz).lt.le.trans (P.lt.le.trans K.le)]
  intro F c b f I PC hd hv
  by_contra! fs
  have dF:d∈F:=I (by simp [T])
  have vF:v∈F:=I (by simp [T])
  have kF:k∈F:=I (by simp [T])
  have sub:R⊆F:=Finset.subset_union_right.trans I
  have sF:s∈F:=sub (by simp [R])
  have img:∀ z∈R,f z∈S:=by
    intro z hz
    have zs:z≤s:=by
      rcases Finset.mem_insert.mp hz with rfl|hz
      exacts [le_rfl,((HS z).mpr hz).lt.le]
    have Pz:PinnedFrom d z v:=by
      rcases zs.eq_or_lt with rfl|zs'
      · exact P
      have zS:z∈S:=(Finset.mem_insert.mp hz).resolve_left zs'.ne
      exact pinned_trans hreg ((HS z).mpr zS) P
    have zF:z∈F:=sub hz
    have Q:=Pz.pin.choose_spec.pull (reach_refl _) Pz.lt K
    have Q':DirectPin (f z) v (f k):=hv ▸ Q.map PC zF vF kF
    have dz:d<f z:=hd.trans_lt (PC.mono _ dF _ zF Pz.low)
    have zv:f z<v:=hv ▸ PC.mono _ zF _ vF Pz.lt
    have fzs:f z<s:=zs.eq_or_lt.elim (fun eq=>(congrArg f eq).trans_lt fs)
      (fun lt=>(PC.mono _ zF _ sF lt).trans fs)
    exact (HS (f z)).mp ((origin_prefix hreg P _).mpr ⟨⟨dz,zv,_,Q'⟩,fzs⟩)
  have inj:Set.InjOn f (↑R:Set Ω):=by
    intro a ha b hb eq
    exact le_antisymm (le_of_not_gt (fun gt=>(PC.mono _ (sub hb) _ (sub ha) gt).ne eq.symm))
      (le_of_not_gt (fun lt=>(PC.mono _ (sub ha) _ (sub hb) lt).ne eq))
  have inc:R.image f⊆S:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
    exact img w hw
  have card:=Finset.card_le_card inc
  rw [Finset.card_image_of_injOn inj,show R=insert s S from rfl,Finset.card_insert_of_notMem sS] at card
  omega

/- At the least infinite-origin source, a long pin must attain
the supremal reachable roof; a higher Reach or a higher pin
would reflect that whole long pin to a strictly earlier source
and hence produce an earlier infinite-origin point. -/
include hreg in
theorem first_infinite_long_pin_upper (ds:d<s)
    (Min:∀ z<s,(Origins d z).Finite)
    (Q:DirectPin s z h) (sz:s<z) (Long:∃ k,z<k∧k<h) :
    (∀ v,Reach s v→v≤h)∧(∀ v k,s<v→DirectPin s v k→k≤h) := by
  classical
  obtain ⟨k,zk,kh⟩:=Long
  have Bad:∀ {v:Ω} {f:Ω→Ω},
    d<f s→f s<s→f s<f z→f z<f k→f k<v→DirectPin (f s) (f z) v→False:=by
    intro v f df fs fsz fzk fkv Q'
    exact (long_pin_infinite_origins hreg df Q' fsz ⟨f k,fzk,fkv⟩) (Min _ fs)
  constructor
  · intro v R
    by_contra! hv
    let F:Finset Ω:={d,s,z,k,h}
    obtain ⟨f,P⟩:=R.respond F (by
      intro x hx
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      exacts [ds.trans (sz.trans (zk.trans (kh.trans hv))),sz.trans (zk.trans (kh.trans hv)),
        zk.trans (kh.trans hv),kh.trans hv,hv])
    have fd:f d=d:=P.fix _ (by simp [F]) ds
    have PC:PosCopy s s F f:=⟨P.mono,P.fix,P.bound,P.keep⟩
    exact Bad (fd.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) ds))
      (P.bound _ (by simp [F])) (P.mono _ (by simp [F]) _ (by simp [F]) sz)
      (P.mono _ (by simp [F]) _ (by simp [F]) zk)
      (P.mono _ (by simp [F]) _ (by simp [F]) kh)
      (Q.map PC (by simp [F]) (by simp [F]) (by simp [F]))
  · intro v l sv Q'
    by_contra! hl
    have vl:=Q'.shape.right 0 1 (by decide) le_rfl
    let F:Finset Ω:={d,s,z,k,h,v}
    obtain ⟨f,P⟩:=Q'.respond F (by
      intro x hx
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
      exacts [ds.trans (sz.trans (zk.trans (kh.trans hl))),sz.trans (zk.trans (kh.trans hl)),
        zk.trans (kh.trans hl),kh.trans hl,hl,vl])
    have fd:f d=d:=P.fix _ (by simp [F]) ds
    have fv:f v=s:=P.pin 0 (by decide) (show v∈F by simp [F])
    have PC:PosCopy l s F f:=⟨P.mono,P.fix,P.bound,P.keep⟩
    exact Bad (fd.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) ds))
      ((P.mono _ (by simp [F]) _ (by simp [F]) sv).trans_eq fv)
      (P.mono _ (by simp [F]) _ (by simp [F]) sz)
      (P.mono _ (by simp [F]) _ (by simp [F]) zk)
      (P.mono _ (by simp [F]) _ (by simp [F]) kh)
      (Q.map PC (by simp [F]) (by simp [F]) (by simp [F]))

#print axioms origin_prefix
#print axioms origin_closed_below
#print axioms first_infinite_origin_cofinal
#print axioms first_infinite_origin_ranks
#print axioms fixed_target_marks_finite_prefix
#print axioms first_infinite_long_pin_upper
end LogicUnity.CrossRepo.DotEClosureOriginTree

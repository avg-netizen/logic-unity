import LogicUnity.CrossRepo.DotEClosureOriginBounds
import LogicUnity.CrossRepo.DotEClosureOriginTree

namespace LogicUnity.CrossRepo.DotEClosurePositiveOriginHeight
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure
  JointPinsRoom JointPinsOriginRigidity JointPinsFiniteGapRigidity
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open DotEClosureOriginTree DotEClosurePinOriginLimit DotEClosureOriginBounds
open SubtleOmega RoadELeast
open JointPinsSlidingDichotomy
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {d s z k h0 h1 h2 : Ω}

/-- Successive derived-set depth in the actual proper-origin
tree. The prefix identity identifies each origin's own origin
set with the part of the larger origin set strictly below it. -/
def OriginCB (d:Ω) : ℕ → Ω → Prop
  | 0,s => d<s
  | n+1,s => d<s ∧ ∀ b<s,∃ v,b<v∧v<s∧PinnedFrom d v s∧OriginCB d n v

/-- A long pin with n different admissible long roofs is a
finite POSITIVE certificate of n levels of actual origin
accumulation. The proof uses reflection of all lower roofs
in the largest pin, and true pin-origin induction. -/
theorem finite_long_roof_height (hreg:OmegaRegular Ω) :
    ∀ n:ℕ,∀ {d s z k:Ω},d<s→s<z→z<k→
      ∀ S:Finset Ω,S.card=n→(∀ h∈S,k<h∧DirectPin s z h)→OriginCB d n s := by
  classical
  haveI:NoMaxOrder Ω:=hreg.noMaxOrder
  intro n
  induction n with
  | zero =>
    intro d s z k ds sz zk S card W
    exact ds
  | succ n ih =>
    intro d s z k ds sz zk S card W
    have Sne:S.Nonempty:=Finset.card_pos.mp (by omega)
    let h:=S.max' Sne
    have hS:h∈S:=S.max'_mem Sne
    have kh:k<h:=(W _ hS).1
    have Q:DirectPin s z h:=(W _ hS).2
    obtain ⟨znext,K⟩:=exists_covBy_of_noMaxOrder z
    have zk':znext≤k:=le_of_not_gt (K.2 zk)
    have Short:DirectPin s z znext:=Q.pull (reach_refl _) sz K
    refine ⟨ds,?_⟩
    intro b bs
    let F:=S.erase h ∪ {d,b,s,z,k,znext}
    obtain ⟨f,P⟩:=Q.respond F (by
      intro x hx
      simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with hx|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (S.le_max' _ (Finset.mem_of_mem_erase hx)).lt_of_ne (Finset.ne_of_mem_erase hx)
      exacts [ds.trans (sz.trans (zk.trans kh)),bs.trans (sz.trans (zk.trans kh)),
        sz.trans (zk.trans kh),zk.trans kh,kh,zk'.trans_lt kh])
    have fd:f d=d:=P.fix _ (by simp [F]) ds
    have fb:f b=b:=P.fix _ (by simp [F]) bs
    have fz:f z=s:=P.pin 0 (by decide) (show z∈F by simp [F])
    have fs:f s<s:=(P.mono _ (by simp [F]) _ (by simp [F]) sz).trans_eq fz
    have df:d<f s:=fd.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) ds)
    have bf:b<f s:=fb.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) bs)
    have PC:PosCopy h s F f:=⟨P.mono,P.fix,P.bound,P.keep⟩
    have Ps:DirectPin (f s) s (f znext):=fz ▸ Short.map PC (by simp [F]) (by simp [F]) (by simp [F])
    have sk:s<f k:=fz.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) zk)
    let T:Finset Ω:=(S.erase h).image f
    have I:∀ z∈S.erase h,z∈F:=fun _ hz=>Finset.mem_union_left _ hz
    have inj:Set.InjOn f (↑(S.erase h):Set Ω):=by
      intro a ha b hb eq
      exact le_antisymm
        (le_of_not_gt fun gt=>(P.mono _ (I _ hb) _ (I _ ha) gt).ne eq.symm)
        (le_of_not_gt fun lt=>(P.mono _ (I _ ha) _ (I _ hb) lt).ne eq)
    have cardT:T.card=n:=by
      rw [show T=(S.erase h).image f from rfl,Finset.card_image_of_injOn inj,
        Finset.card_erase_of_mem hS,card]
      omega
    have WT:∀ l∈T,f k<l∧DirectPin (f s) s l:=by
      intro l hl
      obtain ⟨h',hh',rfl⟩:=Finset.mem_image.mp hl
      obtain ⟨kh',Q'⟩:=W h' (Finset.mem_of_mem_erase hh')
      exact ⟨P.mono _ (by simp [F]) _ (I _ hh') kh',
        fz ▸ Q'.map PC (by simp [F]) (by simp [F]) (I _ hh')⟩
    exact ⟨f s,bf,fs,⟨df,fs,f znext,Ps⟩,ih df fs sk T cardT WT⟩

/-- Common roof raising of a direct pin along an actual Reach.
Unlike lowering both roofs, this is unconditional. -/
theorem direct_pin_raise_common_roof (Q:DirectPin s z h0) (R:Reach h0 h1) :
    DirectPin s z h1 := by
  classical
  have zh:=Q.shape.right 0 1 (by decide) le_rfl
  have h01:=reach_le R
  have sz: s≤z:=Q.shape.le 0 (by decide)
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j ij jn
    obtain rfl : i=0 := by omega
    obtain rfl : j=1 := by omega
    exact sz.trans_lt (zh.trans_le h01)
  · intro i j ij jn
    obtain rfl : i=0 := by omega
    obtain rfl : j=1 := by omega
    exact zh.trans_le h01
  · intro i hi
    interval_cases i
    exacts [sz,le_rfl]
  intro F Fl
  obtain ⟨g,P⟩:=R.respond F Fl
  let T:=F.image g
  have I:∀ x∈F,g x∈T:=fun _ h=>Finset.mem_image_of_mem _ h
  obtain ⟨f,Q'⟩:=Q.respond T (by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    exact P.bound _ hy)
  refine ⟨f∘g,fun _ a _ b l=>Q'.mono _ (I _ a) _ (I _ b) (P.mono _ a _ b l),
    ?_,?_,fun _ a=>(Q'.bound _ (I _ a)).trans_le h01,
    fun n x y e onF=>Q'.keep _ _ _ (P.keep _ _ _ e onF)
      (fun i hi=>⟨I _ (onF i hi).1,I _ (onF i hi).2⟩)⟩
  · intro x hx xs
    have eq:g x=x:=P.fix _ hx (xs.trans (sz.trans_lt zh))
    exact (congrArg f eq).trans (Q'.fix _ (eq ▸ I _ hx) xs)
  · intro i hi hz
    interval_cases i
    · have eq:g z=z:=P.fix _ hz zh
      exact (congrArg f eq).trans (Q'.pin 0 (by decide) (eq ▸ I _ hz))
    · exact (lt_irrefl _ (Fl _ hz)).elim

/-- A proper nonstep upper point gives as many distinct roof
values as desired, constructed abstractly in the well-order. -/
theorem many_roofs_before_limit (hreg:OmegaRegular Ω) (h01:h0<h1)
    (N:¬Step h1) :
    ∀ n:ℕ,∃ S:Finset Ω,S.card=n∧∀ h∈S,h0≤h∧h<h1 := by
  classical
  haveI:NoMaxOrder Ω:=hreg.noMaxOrder
  intro n
  induction n with
  | zero=>exact ⟨∅,by simp,by simp⟩
  | succ n ih=>
    obtain ⟨S,card,H⟩:=ih
    let T:=insert h0 S
    have Tne:T.Nonempty:=⟨h0,by simp [T]⟩
    let b:=T.max' Tne
    have bh:b<h1:=by
      have mem:=T.max'_mem Tne
      simp only [T,Finset.mem_insert] at mem
      rcases mem with eq|mem
      exacts [eq.trans_lt h01,(H _ mem).2]
    obtain ⟨v,K⟩:=exists_covBy_of_noMaxOrder b
    have vh:v<h1:=(le_of_not_gt (K.2 bh)).lt_of_ne (fun e=>N ⟨b,e ▸ K⟩)
    have vS:v∉S:=fun h=>K.lt.not_ge (T.le_max' _ (by simp [T,h]))
    refine ⟨insert v S,by rw [Finset.card_insert_of_notMem vS,card],?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ⟨(T.le_max' _ (by simp [T])).trans K.le,vh⟩
    exact H _ hz

/-- ONE finite positive packet (long pin; Reach of its roof to
another proper Reach source) certifies EVERY finite level of
origin accumulation at the very same source. -/
theorem infinite_origin_height_packet (hreg:OmegaRegular Ω)
    (ds:d<s) (sz:s<z) (zk:z<k) (kh:k<h0)
    (Q:DirectPin s z h0) (R01:Reach h0 h1) (h01:h0<h1)
    (R12:Reach h1 h2) (h12:h1<h2) : ∀ n,OriginCB d n s := by
  intro n
  obtain ⟨S,card,HS⟩:=many_roofs_before_limit hreg h01 (no_step_of_reach R12 h12) n
  exact finite_long_roof_height hreg n ds sz zk S card
    (fun h hh=>⟨kh.trans_le (HS _ hh).1,
      direct_pin_raise_common_roof Q (R01.lower (HS _ hh).1 (HS _ hh).2.le)⟩)

/-- In the measured model the first-stage positive structure
has such a finite packet below S, above every pinned d.
Hence finite CB rank bounds at individual origin points are
not general theorems either. -/
theorem normal_measure_infinite_origin_height_stage (M:NormalMeasure Ω)
    {d:Ω} (PinD:Pin d) :
    ∃ s,d<s∧s<(iterCore (normalMeasure_omegaRegular M) 1).1∧
      ∀ n,OriginCB d n s := by
  classical
  obtain ⟨V,dV,PinV⟩:=PinD
  let b:=V.max' ⟨d,dV⟩
  obtain ⟨G,GU,charts⟩:=chart_set M
  obtain ⟨s,sG,bs⟩:=M.above GU b
  obtain ⟨z,zG,sz⟩:=M.above GU s
  obtain ⟨k,kG,zk⟩:=M.above GU z
  obtain ⟨h0,h0G,kh⟩:=M.above GU k
  obtain ⟨h1,h1G,h01⟩:=M.above GU h0
  obtain ⟨h2,h2G,h12⟩:=M.above GU h1
  let F:=V∪{s,z,k,h0,h1,h2}
  obtain ⟨f,P,B⟩:=positive_copy_stageOne (normalMeasure_omegaRegular M) F
  have VF:V⊆F:=Finset.subset_union_left
  have sF:s∈F:=by simp [F]
  have zF:z∈F:=by simp [F]
  have kF:k∈F:=by simp [F]
  have h0F:h0∈F:=by simp [F]
  have h1F:h1∈F:=by simp [F]
  have h2F:h2∈F:=by simp [F]
  have ds:d<s:=(V.le_max' _ dV).trans_lt bs
  have fd:d≤f d:=PinV f (P.sub VF)
  have dfs:d<f s:=fd.trans_lt (P.mono _ (VF dV) _ sF ds)
  have Q:=chart_direct_pin charts sG zG h0G sz (zk.trans kh)
  have R01:Reach h0 h1:= (chart_direct_pin charts h0G h1G h2G h01 h12).reach
  obtain ⟨h3,h3G,h23⟩:=M.above GU h2
  have R12:Reach h1 h2:=(chart_direct_pin charts h1G h2G h3G h12 h23).reach
  have Q':DirectPin (f s) (f z) (f h0):=
    (P.keep 1 _ _ Q (by
      intro i hi
      interval_cases i
      · exact ⟨sF,zF⟩
      · exact ⟨h0F,h0F⟩)).congr
      (by intro i hi; interval_cases i <;> rfl)
      (by intro i hi; interval_cases i <;> rfl)
  have R01':Reach (f h0) (f h1):=P.keep 0 _ _ R01 (fun _ _=>⟨h0F,h1F⟩)
  have R12':Reach (f h1) (f h2):=P.keep 0 _ _ R12 (fun _ _=>⟨h1F,h2F⟩)
  exact ⟨f s,dfs,B _ sF,infinite_origin_height_packet (normalMeasure_omegaRegular M)
    dfs (P.mono _ sF _ zF sz) (P.mono _ zF _ kF zk) (P.mono _ kF _ h0F kh)
    Q' R01' (P.mono _ h0F _ h1F h01) R12' (P.mono _ h1F _ h2F h12)⟩

#print axioms finite_long_roof_height
#print axioms direct_pin_raise_common_roof
#print axioms infinite_origin_height_packet
#print axioms normal_measure_infinite_origin_height_stage
end LogicUnity.CrossRepo.DotEClosurePositiveOriginHeight

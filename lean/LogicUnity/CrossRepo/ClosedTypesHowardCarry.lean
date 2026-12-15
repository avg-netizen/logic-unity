import LogicUnity.CrossRepo.ClosedTypesHowardScale

/-! The depth-zero carry above `a^a·M` (draft
`tracks/A-reflection-algebra/notes/drafts/I1-CLOSED-TYPES-HOWARD-draft.md`).

A self context is `sp b·M + sumL L b`: a leading self power `b^b` with a positive
coefficient `M`, followed by a context of `TransfiniteContexts` (exponents below the
floor). Its lower terms with a multiple of the source are protected below `b^b`
(`tail_protected`, then `PTail.mono`), so the reflection step over `selfScale` gives a
source chart (`selfChart`), and the chart gives the depth-zero carry
(`self_base_carry`). As in `TransfiniteContexts.base_carry` one case is separate: a
bare `b^b` has its first two multiples of the source for free (its own edge reaches
`b^b + (b+b)`), and the chart starts two steps later.

`selfContexts M` adds the self contexts with coefficient `M` to the contexts of
`TransfiniteContexts`; it is an instance of `TransfiniteCarry.Contexts`, so
`TransfiniteCarry.carry_all` applies above `a^a·M`. -/
namespace LogicUnity.CrossRepo.ClosedTypesHowardCarry

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo LogicUnity.CrossRepo.DepthHierarchy
open LogicUnity.CrossRepo.ScaleReflection LogicUnity.CrossRepo.TransfinitePowers
open LogicUnity.CrossRepo.TransfiniteCarry LogicUnity.CrossRepo.TransfiniteContexts
open LogicUnity.CrossRepo.ClosedTypesHowardScale

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem two_add_lt {a u : O} (ea : (ω:O)^a=a) (ua : u<a) : 2+u<a :=
  (ea ▸ isPrincipal_add_omega0_opow a : IsPrincipal (·+·) a)
    ((natCast_lt_omega0 2).trans (omega_lt_of_epsilon ea)) ua

theorem px_le_sp {a ε : O} (ea : (ω:O)^a=a) (εa : ε<a) : px a ε≤sp a := by
  rw [px,sp,ks_eq ea,kx]
  apply (isNormal_opow one_lt_omega0).monotone
  have h : a+a*ε=a*(1+ε) := by rw [mul_add,mul_one]
  rw [h]
  exact mul_le_mul_right (one_add_lt ea εa).le a

/-- The lower terms of a self context with a multiple of the source, below `b^b`. -/
theorem self_tail (hR : presents (· ≤ 1) true R) {φ : O} {L : List (O×O)}
    (dec : Dec L) (bd : Bd φ 0 L) (w : O) :
    PTail R sp (max φ w) (fun a=>sumL L a+a*w) := by
  let ε : O := 1+φ+1
  have e1 : (1:O)≤ε := le_add_self
  have top : ∀ t∈L,1+t.1<ε := fun t ht=>
    (add_le_add_right (bd t ht).2.1 1).trans_lt (lt_add_one _)
  have P := tail_protected hR L dec bd ε e1 top w
  refine P.mono le_rfl (fun {a} ea fa=>px_le_sp ea ?_)
  have φa := (le_max_left φ w).trans_lt fa
  show 1+φ+1<a
  rw [← Order.succ_eq_add_one]
  exact (epsilon_is_limit ea).isSuccPrelimit.succ_lt (one_add_lt ea φa)

/-- The source chart of a self context, for an offset map `w` and a buffer `sh`. -/
theorem selfChart (hR : presents (· ≤ 1) true R) {φ c1 : O} {rest : List (O×O)}
    (dec : Dec rest) (bd : Bd φ 0 rest) (cp : 0<c1) (cφ : c1≤φ)
    {w sh : O → O} (wn : IsNormal w) (wl : ∀ u,u≤w u)
    (wlt : ∀ {a u : O},(ω:O)^a=a → u<a → w u<a) (ws : ∀ u,w (u+1)=w u+1)
    (shlt : ∀ {a : O} (u : O),(ω:O)^a=a → φ<a → sh u<a)
    (bufIff : ∀ {a u : O},(ω:O)^a=a → φ<a → u<a →
      (R 1 a (sp a*c1+sumL rest a+a*w u+sh u)↔R 1 a (sp a*c1+sumL rest a+a*w u)))
    (room : ∀ {a u : O},(ω:O)^a=a → φ<a → u<a → scaleTail c1≤sumL rest a+a*w u+sh u)
    (endpoint : ∀ {a u : O},(ω:O)^a=a → φ<a → u<a →
      sp a+(a+a)≤sp a*c1+(sumL rest a+a*w u)+sh u) :
    SourceOffsetChart R φ (fun u a=>sp a*c1+sumL rest a+a*w u)
      (fun u a=>sp a*c1+sumL rest a+a*w u+sh u) := by
  have low {a : O} (ea : (ω:O)^a=a) : a≤sp a*c1+sumL rest a := by
    have B := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (sp a)
    rw [mul_one] at B
    exact (source_lt_sp ea).le.trans (B.trans le_self_add)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp ((isNormal_mul_right (Proofs.N61.epsilon_pos ea)).comp wn)
  · intro a ea _ u
    exact (low ea).trans le_self_add
  · intro a u ea _ _
    exact (low ea).trans (le_self_add.trans le_self_add)
  · intro a u ea fa ua
    exact bufIff ea fa ua
  · intro a u ea fa _
    have e : sh u+a=a := by
      conv_lhs => rw [← ea]
      rw [add_omega0_opow (ea.symm ▸ shlt u ea fa),ea]
    change sp a*c1+sumL rest a+a*w u+sh u+a=sp a*c1+sumL rest a+a*w (u+1)
    rw [ws,mul_add,mul_one,add_assoc (sp a*c1+sumL rest a+a*w u) (sh u) a,e,add_assoc]
  · intro a u r ea fa ra
    have φa := (le_max_left φ u).trans_lt fa
    have ua := (le_max_right φ u).trans_lt fa
    let s := selfScale hR 0
    have P : PTail R s.P (max φ (w u)) (fun b=>sumL rest b+b*w u) :=
      self_tail hR dec bd (w u)
    have eqTop (b : O) (x : O) :
        scaleTop s c1 (fun b=>sumL rest b+b*w u) x b=sp b*c1+sumL rest b+b*w u+x := by
      change sp b*c1+(sumL rest b+b*w u)+x=sp b*c1+sumL rest b+b*w u+x
      simp only [add_assoc]
    have fl {b : O} (eb : (ω:O)^b=b) : max c1 (max φ (w u))<b↔max φ u<b := by
      constructor
      · intro h
        have h2 := (le_max_right c1 _).trans_lt h
        exact max_lt ((le_max_left φ _).trans_lt h2)
          ((wl u).trans_lt ((le_max_right φ _).trans_lt h2))
      · intro h
        have φb := (le_max_left φ u).trans_lt h
        exact max_lt (cφ.trans_lt φb) (max_lt φb (wlt eb ((le_max_right φ u).trans_lt h)))
    have H := scale_coefficient_succ_of_room s P zero_le cp
      (buf:=sh u)
      (fun eb hb=>shlt u eb ((le_max_left φ u).trans_lt ((fl eb).mp hb)))
      (fun eb hb=>room eb ((le_max_left φ u).trans_lt ((fl eb).mp hb))
        ((le_max_right φ u).trans_lt ((fl eb).mp hb)))
      ea ((fl ea).mpr fa) ra (endpoint ea φa ua)
    rw [eqTop a] at H
    change R 1 a (sp a*c1+sumL rest a+a*w u+sh u+(r+1))↔
      ∀ p<a,∃ e,p<e ∧ e<a ∧ max φ u<e ∧ r<e ∧ (ω:O)^e=e ∧
        R 1 e (sp e*c1+sumL rest e+e*w u+sh u+r)
    constructor
    · intro h p pa
      obtain ⟨e,pe,ea',fe,re,ee,reach⟩ := H.mp h p pa
      rw [eqTop e] at reach
      exact ⟨e,pe,ea',(fl ee).mp fe,re,ee,reach⟩
    · intro h
      apply H.mpr
      intro p pa
      obtain ⟨e,pe,ea',fe,re,ee,reach⟩ := h p pa
      refine ⟨e,pe,ea',(fl ee).mpr fe,re,ee,?_⟩
      rw [eqTop e]
      exact reach

theorem rank_range_self' {f g : O → O} (cal : Calibrates f g) (a : O) :
    a∈Set.range (veblenWith f a)↔diagonal f a=a := by
  constructor
  · rintro ⟨i,eq⟩
    have low := left_le_veblenWith cal.normal cal.positive a 0
    have hi := ((isNormal_veblenWith cal.normal a).monotone
      (show (0:O) ≤ i from zero_le)).trans_eq eq
    exact le_antisymm hi low
  · exact fun h=>⟨0,h⟩

theorem offset_at_epsilon' {start a : O} (st : start=0 ∨ start=1)
    (ea : (ω:O)^a=a) : start+a=a := by
  rcases st with rfl|rfl
  · exact zero_add a
  · exact one_add_of_omega0_le (omega_lt_of_epsilon ea).le

/-- **The depth-zero carry above `b^b·M`.** -/
theorem self_base_carry (hR : presents (· ≤ 1) true R) {φ M : O} {L : List (O×O)}
    (dec : Dec L) (bd : Bd φ 0 L) (Mp : 0<M) (Mφ : M≤φ)
    {F G : O → O} (cal : Calibrates F G) {start : O} (st : start=0 ∨ start=1)
    (eps : ∀ u i,(ω:O)^(veblenWith F (start+u) i)=veblenWith F (start+u) i)
    (base : ∀ {a : O},(ω:O)^a=a → φ<a →
      (R 1 a (sp a*M+sumL L a)↔a∈Set.range (veblenWith F start)))
    {a : O} (ea : (ω:O)^a=a) (fa : φ<a) :
    R 1 a (sp a*M+sumL L a+a*a)↔diagonal F a=a := by
  classical
  have one {b : O} (eb : (ω:O)^b=b) : (1:O)<b := one_lt_omega0.trans (omega_lt_of_epsilon eb)
  have twoB {b : O} (eb : (ω:O)^b=b) : b+b≤b*b := by
    have h := mul_le_mul_right (Order.succ_le_of_lt (one eb)) b
    rwa [Order.succ_eq_add_one,mul_add,mul_one] at h
  by_cases unit : L=[] ∧ M=1
  · obtain ⟨rfl,rfl⟩ := unit
    have free {b : O} (eb : (ω:O)^b=b) {y : O} (hy : y≤b+b) :
        R 1 b (sp b+y)↔R 1 b (sp b) := by
      constructor
      · exact fun h=>rowOne_between hR le_rfl (source_lt_sp eb).le le_self_add h
      · intro h
        exact rowOne_between hR le_rfl ((source_lt_sp eb).le.trans le_self_add)
          (add_le_add_right hy _) (rowOne_transitive hR le_rfl h (sp_edge hR eb))
    have two_mul {b u : O} : b*(2+u)=b+b+b*u := by
      rw [mul_add,show (2:O)=1+1 by norm_num,mul_add,mul_one]
    have C := selfChart hR (rest:=[]) (List.Pairwise.nil) (fun _ h=>by simp at h)
      zero_lt_one Mφ (w:=fun u=>2+u) (sh:=fun _=>0) (isNormal_add_right 2)
      (fun u=>le_add_self) (fun eb ub=>two_add_lt eb ub) (fun u=>(add_assoc 2 u 1).symm)
      (fun _ eb _=>Proofs.N61.epsilon_pos eb)
      (fun _ _ _=>by rw [add_zero])
      (fun {b u} eb _ _=>by
        change scaleTail 1≤sumL [] b+b*(2+u)+0
        rw [sumL,zero_add,add_zero,two_mul]
        exact (scaleTail_le 1).trans ((one eb).le.trans (le_self_add.trans le_self_add)))
      (fun {b u} eb _ _=>by
        change sp b+(b+b)≤sp b*1+(sumL [] b+b*(2+u))+0
        rw [mul_one,sumL,zero_add,add_zero,two_mul]
        exact add_le_add_right le_self_add _)
    have H := C.phase hR cal.normal st eps
      (fun {b} eb fb=>by
        change R 1 b (sp b*1+sumL [] b+b*(2+0))↔b∈Set.range (veblenWith F start)
        have e : sp b*1+sumL [] b+b*(2+0)=sp b+(b+b) := by
          simp only [mul_one,sumL,add_zero]
          rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
        rw [e,free eb le_rfl]
        have := base eb fb
        rwa [mul_one,sumL,add_zero] at this)
      a a ea fa le_rfl
    change R 1 a (sp a*1+sumL [] a+a*(2+a))↔_ at H
    have two : (2:O)+a=a := add_absorp (b:=1) (by rw [opow_one]; exact natCast_lt_omega0 2)
      (by rw [opow_one]; exact (omega_lt_of_epsilon ea).le)
    rw [two,offset_at_epsilon' st ea,rank_range_self' cal] at H
    exact H
  · have wide : L≠[] ∨ 1<M := by
      by_cases lz : L=[]
      · exact .inr (lt_of_le_of_ne (Order.one_le_iff_pos.mpr Mp)
          (fun h=>unit ⟨lz,h.symm⟩))
      · exact .inl lz
    have restLow {b : O} (eb : (ω:O)^b=b) (rz : L≠[]) : b*b≤sumL L b :=
      square_le_sumL eb rz bd
    let sh : O → O := fun u=>if L=[] ∧ u=0 then scaleTail M else 0
    have C := selfChart hR dec bd Mp Mφ (w:=fun u=>u) (sh:=sh) IsNormal.id
      (fun u=>le_rfl) (fun _ ub=>ub) (fun u=>rfl)
      (fun {b} u eb fb=>by
        change (if L=[] ∧ u=0 then scaleTail M else 0)<b
        split
        · exact (scaleTail_le M).trans_lt (Mφ.trans_lt fb)
        · exact Proofs.N61.epsilon_pos eb)
      (fun {b u} eb fb _=>by
        change R 1 b (sp b*M+sumL L b+b*u+(if L=[] ∧ u=0 then scaleTail M else 0))↔
          R 1 b (sp b*M+sumL L b+b*u)
        by_cases z : L=[] ∧ u=0
        · obtain ⟨rfl,rfl⟩ := z
          have hc : 1<M := wide.resolve_left (fun h=>h rfl)
          rw [if_pos ⟨rfl,rfl⟩]
          simp only [sumL,mul_zero,add_zero]
          exact sp_coeff_buffer_iff hR eb hc (Mφ.trans_lt fb)
        · rw [if_neg z,add_zero])
      (fun {b u} eb fb _=>by
        change scaleTail M≤sumL L b+b*u+(if L=[] ∧ u=0 then scaleTail M else 0)
        by_cases z : L=[] ∧ u=0
        · rw [if_pos z]
          exact le_add_self
        · rw [if_neg z,add_zero]
          have cb : scaleTail M≤b := (scaleTail_le M).trans (Mφ.trans fb.le)
          by_cases rz : L=[]
          · have up : 0<u := pos_of_ne_zero (fun h=>z ⟨rz,h⟩)
            have h := mul_le_mul_right (Order.one_le_iff_pos.mpr up) b
            rw [mul_one] at h
            exact cb.trans (h.trans le_add_self)
          · exact cb.trans ((self_le_square eb).trans ((restLow eb rz).trans le_self_add)))
      (fun {b u} eb fb _=>by
        refine le_trans ?_ le_self_add
        rcases wide with rz|hc
        · have B := mul_le_mul_right (Order.one_le_iff_pos.mpr Mp) (sp b)
          rw [mul_one] at B
          exact add_le_add B ((twoB eb).trans ((restLow eb rz).trans le_self_add))
        · have h2 : (1:O)+1≤M := by
            rw [← Order.succ_eq_add_one]
            exact Order.succ_le_of_lt hc
          have B := mul_le_mul_right h2 (sp b)
          rw [mul_add,mul_one] at B
          have P : IsPrincipal (·+·) (sp b) := isPrincipal_add_omega0_opow _
          have bb : b+b<sp b := P (source_lt_sp eb) (source_lt_sp eb)
          exact ((add_le_add_right bb.le _).trans B).trans le_self_add)
    have H := C.phase hR cal.normal st eps
      (fun {b} eb fb=>by
        change R 1 b (sp b*M+sumL L b+b*0)↔b∈Set.range (veblenWith F start)
        rw [mul_zero,add_zero]
        exact base eb fb)
      a a ea fa le_rfl
    rw [offset_at_epsilon' st ea,rank_range_self' cal] at H
    exact H

/-- The self contexts with coefficient `M`. -/
def SelfAdm (M : O) (X : O → O) (φ e : O) : Prop :=
  ∃ L : List (O×O),Dec L ∧ Bd φ e L ∧ M≤φ ∧ e≤φ ∧ X=fun b=>sp b*M+sumL L b

/-- The contexts of `TransfiniteContexts` together with the self contexts. -/
noncomputable def selfContexts (hR : presents (· ≤ 1) true R) (M : O) (Mp : 0<M) :
    Contexts R where
  Adm := fun X φ e=>(contexts hR).Adm X φ e ∨ SelfAdm M X φ e
  Corner := fun _=>False
  mono := by
    rintro X φ e e' (h|⟨L,dec,bd,Mφ,eφ,rfl⟩) le
    · exact .inl ((contexts hR).mono h le)
    · exact .inr ⟨L,dec,fun t ht=>⟨le.trans (bd t ht).1,(bd t ht).2⟩,Mφ,le.trans eφ,rfl⟩
  weaken := by
    rintro X φ φ' e (h|⟨L,dec,bd,Mφ,eφ,rfl⟩) le
    · exact .inl ((contexts hR).weaken h le)
    · exact .inr ⟨L,dec,fun t ht=>⟨(bd t ht).1,(bd t ht).2.1.trans le,(bd t ht).2.2.1,
        (bd t ht).2.2.2.trans le⟩,Mφ.trans le,eφ.trans le,rfl⟩
  low := by
    rintro X φ e (h|⟨L,dec,bd,Mφ,eφ,rfl⟩) a ea fa
    · exact (contexts hR).low h ea fa
    · have B := mul_le_mul_right (Order.one_le_iff_pos.mpr Mp) (sp a)
      rw [mul_one] at B
      exact (source_lt_sp ea).le.trans (B.trans le_self_add)
  ext := by
    rintro X φ e v (h|⟨L,dec,bd,Mφ,eφ,rfl⟩) vp
    · exact .inl ((contexts hR).ext h vp)
    · have eφ' : e≤max φ v := (le_self_add.trans eφ).trans (le_max_left _ _)
      refine .inr ⟨L++[(e,v)],?_,?_,Mφ.trans (le_max_left _ _),eφ',?_⟩
      · refine List.pairwise_append.mpr ⟨dec,List.pairwise_singleton _ _,?_⟩
        intro s hs t ht
        rw [List.mem_singleton.mp ht]
        exact (lt_add_one e).trans_le (bd s hs).1
      · intro t ht
        rcases List.mem_append.mp ht with h|h
        · exact ⟨le_self_add.trans (bd t h).1,(bd t h).2.1.trans (le_max_left _ _),
            (bd t h).2.2.1,(bd t h).2.2.2.trans (le_max_left _ _)⟩
        · rw [List.mem_singleton.mp h]
          exact ⟨le_rfl,eφ',vp,le_max_right _ _⟩
      · funext b
        rw [sumL_append,add_assoc]
  ext_corner := fun _ _ h=>h
  init := fun cp=>.inl ((contexts hR).init cp)
  init_corner := fun h=>h.elim
  base := by
    rintro X φ (h|⟨L,dec,bd,Mφ,_,rfl⟩) F G cal start st eps _ base a ea fa
    · exact (contexts hR).base h cal st eps (fun c=>c.elim) base ea fa
    · exact self_base_carry hR dec bd Mp Mφ cal st eps base ea fa

end LogicUnity.CrossRepo.ClosedTypesHowardCarry

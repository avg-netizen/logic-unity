import LogicUnity.CrossRepo.LevelReachHead

/-! The depth-zero carry above a head context, and the closure step above it
(draft `tracks/A-reflection-algebra/notes/drafts/I1-LEVEL-REACH-draft.md`).

* `headChart`: the source chart of `Y b + Pn k b·c + sumL L b + b·w(u)` for a prefix `Y`
  over the scale `Pn k` (`pre_scale_succ`).
* `head_base_carry`: the depth-zero carry above `hv H b + sumL L b` for every head `H`.
  The last term `(k,γ)` of the head is the scale, the rest is the prefix. As for a bare
  power, a lone `Pn k b` has its first `tc k` multiples of the source for free.
* `headContexts`: an instance of `TransfiniteCarry.Contexts`.
* **`unit0`**: for a head `H` tested by a calibrated `F`,
  `R₁(a, hv H a + a^a) ↔ ∀ δ<a, D δ F a = a`, i.e. `a` is closed over `F`. -/
namespace LogicUnity.CrossRepo.LevelReachCarry

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo LogicUnity.CrossRepo.DepthHierarchy LogicUnity.CrossRepo.ScaleReflection
open LogicUnity.CrossRepo.TransfinitePowers LogicUnity.CrossRepo.TransfiniteCarry
open LogicUnity.CrossRepo.TransfiniteContexts
open LogicUnity.CrossRepo.ClosedTypesHowardScale LogicUnity.CrossRepo.ClosedTypesHowardCarry
open LogicUnity.CrossRepo.LevelReachScale LogicUnity.CrossRepo.LevelReachHead
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- The source chart above a prefix and a power `Pn k`. -/
theorem headChart (hR : presents (· ≤ 1) true R) {φ c1 : O} {k : ℕ} {Y : O → O}
    (Q : PreTrace R φ Y (fun b=>Pn k b*b)) {rest : List (O×O)}
    (dec : Dec rest) (bd : Bd φ 0 rest) (cp : 0<c1) (cφ : c1≤φ)
    {w sh : O → O} (wn : IsNormal w) (wl : ∀ u,u≤w u)
    (wlt : ∀ {a u : O},(ω:O)^a=a → u<a → w u<a) (ws : ∀ u,w (u+1)=w u+1)
    (shlt : ∀ {a : O} (u : O),(ω:O)^a=a → φ<a → sh u<a)
    (bufIff : ∀ {a u : O},(ω:O)^a=a → φ<a → u<a →
      (R 1 a (Y a+Pn k a*c1+sumL rest a+a*w u+sh u)↔R 1 a (Y a+Pn k a*c1+sumL rest a+a*w u)))
    (room : ∀ {a u : O},(ω:O)^a=a → φ<a → u<a →
      Pn k a*c1+scaleTail c1≤Y a+(Pn k a*c1+(sumL rest a+a*w u)+sh u))
    (endpoint : ∀ {a u : O},(ω:O)^a=a → φ<a → u<a →
      Pn k a+tip k a≤Y a+(Pn k a*c1+(sumL rest a+a*w u)+sh u)) :
    SourceOffsetChart R φ (fun u a=>Y a+Pn k a*c1+sumL rest a+a*w u)
      (fun u a=>Y a+Pn k a*c1+sumL rest a+a*w u+sh u) := by
  have low {a : O} (ea : (ω:O)^a=a) : a≤Y a+Pn k a*c1+sumL rest a := by
    have B := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (Pn k a)
    rw [mul_one] at B
    exact (source_lt_Pn ea k).le.trans (B.trans (le_add_self.trans le_self_add))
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
    change Y a+Pn k a*c1+sumL rest a+a*w u+sh u+a=Y a+Pn k a*c1+sumL rest a+a*w (u+1)
    rw [ws,mul_add,mul_one,add_assoc (Y a+Pn k a*c1+sumL rest a+a*w u) (sh u) a,e,add_assoc]
  · intro a u r ea fa ra
    have φa := (le_max_left φ u).trans_lt fa
    have ua := (le_max_right φ u).trans_lt fa
    let s := nScale hR k 0
    have P : PTail R s.P (max φ (w u)) (fun b=>sumL rest b+b*w u) :=
      (self_tail hR dec bd (w u)).mono le_rfl (fun {b} _ _=>(sp_le_Pn k b : sp b≤s.P b))
    have eqTop (b : O) (x : O) :
        Y b+scaleTop s c1 (fun b=>sumL rest b+b*w u) x b=Y b+Pn k b*c1+sumL rest b+b*w u+x := by
      change Y b+(Pn k b*c1+(sumL rest b+b*w u)+x)=Y b+Pn k b*c1+sumL rest b+b*w u+x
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
    have H := pre_scale_succ s P zero_le (Q.mono (le_max_left φ (w u))) cp
      (buf:=sh u)
      (fun eb hb=>shlt u eb ((le_max_left φ u).trans_lt ((fl eb).mp hb)))
      ea ((fl ea).mpr fa) ra (two_lt_Pn ea k).le (room ea φa ua) (endpoint ea φa ua)
    rw [eqTop a] at H
    change R 1 a (Y a+Pn k a*c1+sumL rest a+a*w u+sh u+(r+1))↔
      ∀ p<a,∃ e,p<e ∧ e<a ∧ max φ u<e ∧ r<e ∧ (ω:O)^e=e ∧
        R 1 e (Y e+Pn k e*c1+sumL rest e+e*w u+sh u+r)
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

theorem tc_pos (k : ℕ) : (1:O)≤tc k := by
  unfold tc; split
  · exact (show (1:O)≤2 by norm_num)
  · exact le_rfl

theorem tc_lt {b : O} (eb : (ω:O)^b=b) (k : ℕ) : tc k<b := by
  have h : tc k<ω := by
    unfold tc; split
    · exact natCast_lt_omega0 2
    · exact one_lt_omega0
  exact h.trans (omega_lt_of_epsilon eb)

/-- **The depth-zero carry above a head context.** -/
theorem head_base_carry (hR : presents (· ≤ 1) true R) {φ : O} {Hp : List (ℕ×O)} {k : ℕ}
    {γ : O} {L : List (O×O)}
    (decH : DecH (Hp++[(k,γ)])) (bdH : BdH φ (Hp++[(k,γ)])) (dec : Dec L) (bd : Bd φ 0 L)
    {F G : O → O} (cal : Calibrates F G) {start : O} (st : start=0 ∨ start=1)
    (eps : ∀ u i,(ω:O)^(veblenWith F (start+u) i)=veblenWith F (start+u) i)
    (base : ∀ {a : O},(ω:O)^a=a → φ<a →
      (R 1 a (hv (Hp++[(k,γ)]) a+sumL L a)↔a∈Set.range (veblenWith F start)))
    {a : O} (ea : (ω:O)^a=a) (fa : φ<a) :
    R 1 a (hv (Hp++[(k,γ)]) a+sumL L a+a*a)↔diagonal F a=a := by
  classical
  have pd := List.pairwise_append.mp decH
  have lvHp : ∀ s∈Hp,k<s.1 := fun s hs=>pd.2.2 s hs (k,γ) (by simp)
  have bdHp : BdH φ Hp := fun s hs=>bdH s (List.mem_append_left _ hs)
  obtain ⟨γp,γφ⟩ := bdH (k,γ) (by simp)
  have Q := preTrace_list hR k Hp pd.1 lvHp bdHp
  have Xeq (b : O) : hv (Hp++[(k,γ)]) b+sumL L b=hv Hp b+Pn k b*γ+sumL L b := by
    rw [hv_append]
  have big {b : O} (hp : Hp≠[]) : Pn (k+1) b≤hv Hp b :=
    hv_ge hp (fun s hs=>⟨lvHp s hs,(bdHp s hs).1⟩)
  by_cases unit : Hp=[] ∧ L=[] ∧ γ=1
  · obtain ⟨rfl,rfl,rfl⟩ := unit
    have free {b : O} (eb : (ω:O)^b=b) {y : O} (hy : y≤tip k b) :
        R 1 b (Pn k b+y)↔R 1 b (Pn k b) := by
      constructor
      · exact fun h=>rowOne_between hR le_rfl (source_lt_Pn eb k).le le_self_add h
      · intro h
        exact rowOne_between hR le_rfl ((source_lt_Pn eb k).le.trans le_self_add)
          (add_le_add le_rfl hy) (rowOne_transitive hR le_rfl h (Pn_edge hR eb k))
    have tw {b u : O} : b*tc k≤b*(tc k+u) := mul_le_mul_right le_self_add b
    have C := headChart hR Q (rest:=[]) List.Pairwise.nil (fun _ h=>by simp at h)
      zero_lt_one γφ (w:=fun u=>tc k+u) (sh:=fun _=>0) (isNormal_add_right _)
      (fun u=>le_add_self)
      (fun {b u} eb ub=>(eb ▸ isPrincipal_add_omega0_opow b : IsPrincipal (·+·) b) (tc_lt eb k) ub)
      (fun u=>(add_assoc _ u 1).symm)
      (fun _ eb _=>Proofs.N61.epsilon_pos eb)
      (fun _ _ _=>by rw [add_zero])
      (fun {b u} eb _ _=>by
        simp only [hv_nil,zero_add,sumL,add_zero]
        refine add_le_add le_rfl ((scaleTail_le 1).trans ?_)
        have one : (1:O)≤b := (one_lt_omega0.trans (omega_lt_of_epsilon eb)).le
        have h := mul_le_mul_right ((tc_pos k).trans (le_self_add : tc k≤tc k+u)) b
        rw [mul_one] at h
        exact one.trans h)
      (fun {b u} eb _ _=>by
        simp only [hv_nil,zero_add,sumL,add_zero,mul_one]
        exact add_le_add le_rfl tw)
    have H := C.phase hR cal.normal st eps
      (fun {b} eb fb=>by
        have e1 : hv [] b+Pn k b*1+sumL [] b+b*(tc k+0)=Pn k b+tip k b := by
          simp only [hv_nil,zero_add,mul_one,sumL,add_zero,tip]
        have e2 : hv ([]++[(k,1)]) b+sumL [] b=Pn k b := by
          simp only [List.nil_append,hv_cons,hv_nil,mul_one,add_zero,sumL]
        rw [e1,free eb le_rfl]
        have := base eb fb
        rwa [e2] at this)
      a a ea fa le_rfl
    have absorb : tc k+a=a := by
      have h : tc k<ω := by
        unfold tc; split
        · exact natCast_lt_omega0 2
        · exact one_lt_omega0
      exact add_absorp (b:=1) (by rw [opow_one]; exact h)
        (by rw [opow_one]; exact (omega_lt_of_epsilon ea).le)
    change R 1 a (hv [] a+Pn k a*1+sumL [] a+a*(tc k+a))↔_ at H
    rw [absorb,offset_at_epsilon' st ea,rank_range_self' cal] at H
    have e3 : hv ([]++[(k,1)]) a+sumL [] a+a*a=hv [] a+Pn k a*1+sumL [] a+a*a := by
      simp only [List.nil_append,hv_cons,hv_nil,mul_one,add_zero,zero_add,sumL]
    rw [e3]
    exact H
  · let sh : O → O := fun u=>if Hp=[] ∧ L=[] ∧ u=0 then scaleTail γ else 0
    have wide (hp : Hp=[]) : L≠[] ∨ 1<γ := by
      by_cases lz : L=[]
      · exact .inr (lt_of_le_of_ne (Order.one_le_iff_pos.mpr γp)
          (fun h=>unit ⟨hp,lz,h.symm⟩))
      · exact .inl lz
    have C := headChart hR Q dec bd γp γφ (w:=fun u=>u) (sh:=sh) IsNormal.id
      (fun u=>le_rfl) (fun _ ub=>ub) (fun u=>rfl)
      (fun {b} u eb fb=>by
        change (if Hp=[] ∧ L=[] ∧ u=0 then scaleTail γ else 0)<b
        split
        · exact (scaleTail_le γ).trans_lt (γφ.trans_lt fb)
        · exact Proofs.N61.epsilon_pos eb)
      (fun {b u} eb fb _=>by
        change R 1 b (hv Hp b+Pn k b*γ+sumL L b+b*u+
            (if Hp=[] ∧ L=[] ∧ u=0 then scaleTail γ else 0))↔
          R 1 b (hv Hp b+Pn k b*γ+sumL L b+b*u)
        by_cases z : Hp=[] ∧ L=[] ∧ u=0
        · obtain ⟨h1,h2,h3⟩ := z
          have hc : 1<γ := (wide h1).resolve_left (fun h=>h h2)
          rw [if_pos ⟨h1,h2,h3⟩,h1,h2,h3]
          simp only [hv_nil,zero_add,sumL,mul_zero,add_zero]
          exact Pn_coeff_buffer_iff hR eb k hc (γφ.trans_lt fb)
        · rw [if_neg z,add_zero])
      (fun {b u} eb fb _=>by
        change Pn k b*γ+scaleTail γ≤hv Hp b+(Pn k b*γ+(sumL L b+b*u)+
          (if Hp=[] ∧ L=[] ∧ u=0 then scaleTail γ else 0))
        by_cases hp : Hp=[]
        · subst hp
          rw [hv_nil,zero_add,add_assoc]
          refine add_le_add le_rfl ?_
          by_cases z : L=[] ∧ u=0
          · rw [if_pos ⟨rfl,z⟩]
            exact le_add_self
          · rw [if_neg (fun h=>z h.2),add_zero]
            have cb : scaleTail γ≤b := (scaleTail_le γ).trans (γφ.trans fb.le)
            by_cases rz : L=[]
            · have up : 0<u := pos_of_ne_zero (fun h=>z ⟨rz,h⟩)
              have h := mul_le_mul_right (Order.one_le_iff_pos.mpr up) b
              rw [mul_one] at h
              exact cb.trans (h.trans le_add_self)
            · exact cb.trans ((self_le_square eb).trans ((square_le_sumL eb rz bd).trans
                le_self_add))
        · have h := Pn_mul_add_lt_succ eb (γφ.trans_lt fb) k
            (((scaleTail_le γ).trans_lt (γφ.trans_lt fb)).trans (source_lt_Pn eb k))
          exact (h.le.trans (big hp)).trans le_self_add)
      (fun {b u} eb fb _=>by
        change Pn k b+tip k b≤hv Hp b+(Pn k b*γ+(sumL L b+b*u)+
          (if Hp=[] ∧ L=[] ∧ u=0 then scaleTail γ else 0))
        by_cases hp : Hp=[]
        · subst hp
          rw [hv_nil,zero_add]
          refine le_trans ?_ le_self_add
          rcases wide rfl with rz|hc
          · have B := mul_le_mul_right (Order.one_le_iff_pos.mpr γp) (Pn k b)
            rw [mul_one] at B
            have tb : tip k b≤b*b := (tip_le k b).trans (by
              have h := mul_le_mul_right (Order.succ_le_of_lt
                (one_lt_omega0.trans (omega_lt_of_epsilon eb))) b
              rwa [Order.succ_eq_add_one,mul_add,mul_one] at h)
            exact add_le_add B (tb.trans ((square_le_sumL eb rz bd).trans le_self_add))
          · have h2 : (1:O)+1≤γ := by
              rw [← Order.succ_eq_add_one]
              exact Order.succ_le_of_lt hc
            have B := mul_le_mul_right h2 (Pn k b)
            rw [mul_add,mul_one] at B
            have tt : tip k b≤Pn k b := ((tip_le k b).trans (two_lt_Pn eb k).le)
            exact ((add_le_add le_rfl tt).trans B).trans le_self_add
        · exact ((Pn_tip_lt_succ eb k).le.trans (big hp)).trans le_self_add)
    have H := C.phase hR cal.normal st eps
      (fun {b} eb fb=>by
        change R 1 b (hv Hp b+Pn k b*γ+sumL L b+b*0)↔b∈Set.range (veblenWith F start)
        rw [mul_zero,add_zero,← Xeq]
        exact base eb fb)
      a a ea fa le_rfl
    rw [offset_at_epsilon' st ea,rank_range_self' cal] at H
    rw [Xeq]
    exact H

/-- Head contexts: a nonempty head followed by a context of `TransfiniteContexts`. -/
def HeadAdm (X : O → O) (φ e : O) : Prop :=
  ∃ (H : List (ℕ×O)) (L : List (O×O)),H≠[] ∧ DecH H ∧ BdH φ H ∧ Dec L ∧ Bd φ e L ∧ e≤φ ∧
    X=fun b=>hv H b+sumL L b

/-- The contexts of `TransfiniteContexts` together with the head contexts. -/
noncomputable def headContexts (hR : presents (· ≤ 1) true R) : Contexts R where
  Adm := fun X φ e=>(contexts hR).Adm X φ e ∨ HeadAdm X φ e
  Corner := fun _=>False
  mono := by
    rintro X φ e e' (h|⟨H,L,ne,dh,bh,dec,bd,eφ,rfl⟩) le
    · exact .inl ((contexts hR).mono h le)
    · exact .inr ⟨H,L,ne,dh,bh,dec,fun t ht=>⟨le.trans (bd t ht).1,(bd t ht).2⟩,le.trans eφ,rfl⟩
  weaken := by
    rintro X φ φ' e (h|⟨H,L,ne,dh,bh,dec,bd,eφ,rfl⟩) le
    · exact .inl ((contexts hR).weaken h le)
    · exact .inr ⟨H,L,ne,dh,bh.weaken le,dec,fun t ht=>⟨(bd t ht).1,(bd t ht).2.1.trans le,
        (bd t ht).2.2.1,(bd t ht).2.2.2.trans le⟩,eφ.trans le,rfl⟩
  low := by
    rintro X φ e (h|⟨H,L,ne,dh,bh,dec,bd,eφ,rfl⟩) a ea fa
    · exact (contexts hR).low h ea fa
    · exact (source_lt_hv ea ne (fun t ht=>(bh t ht).1)).le.trans le_self_add
  ext := by
    rintro X φ e v (h|⟨H,L,ne,dh,bh,dec,bd,eφ,rfl⟩) vp
    · exact .inl ((contexts hR).ext h vp)
    · have eφ' : e≤max φ v := (le_self_add.trans eφ).trans (le_max_left _ _)
      refine .inr ⟨H,L++[(e,v)],ne,dh,bh.weaken (le_max_left _ _),?_,?_,eφ',?_⟩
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
    rintro X φ (h|⟨H,L,ne,dh,bh,dec,bd,_,rfl⟩) F G cal start st eps _ base a ea fa
    · exact (contexts hR).base h cal st eps (fun c=>c.elim) base ea fa
    · have e := List.dropLast_append_getLast ne
      set t := H.getLast ne
      obtain ⟨k,γ⟩ := t
      rw [← e] at dh bh base ⊢
      exact head_base_carry hR dh bh dec bd cal st eps base ea fa

private theorem not_lim_succ'' (q : O) : ¬IsSuccLimit (q+1) := by
  rw [←Order.succ_eq_add_one]
  exact fun lim=>(lt_irrefl _) (lim.isSuccPrelimit.succ_lt (Order.lt_succ q))

private theorem one_lt_eps'' {a : O} (ea : (ω:O)^a=a) : (1:O)<a :=
  one_lt_omega0.trans (omega_lt_of_epsilon ea)

/-- **Closure above a head.** If the head `H` is tested by a calibrated `F` with epsilon
values, then `hv H a + a^a` is tested by closure over `F`. -/
theorem unit0 (hR : presents (· ≤ 1) true R) {φ : O} {H : List (ℕ×O)} (ne : H≠[])
    (dh : DecH H) (bh : BdH φ H)
    {F G : O → O} (cal : Calibrates F G) (vals : ∀ i,(ω:O)^(F i)=F i)
    (base : ∀ {b : O},(ω:O)^b=b → φ<b → (R 1 b (hv H b)↔b∈Set.range F))
    {a : O} (ea : (ω:O)^a=a) (fa : φ<a) :
    R 1 a (hv H a+Pn 0 a)↔∀ δ<a,D δ F a=a := by
  let K := headContexts (R:=R) hR
  have eps : ∀ u i,(ω:O)^(veblenWith F (0+u) i)=veblenWith F (0+u) i := by
    intro u x
    rw [zero_add]
    by_cases uz : u=0
    · subst u
      rw [veblenWith_zero]
      exact vals x
    · have h := veblenWith_veblenWith_of_lt cal.normal (pos_of_ne_zero uz) x
      rw [veblenWith_zero] at h
      exact cal.epsilon _ h
  have carry : ∀ j<a,(R 1 a (hv H a+a^(2+j))↔Test j F a) := by
    intro j ja
    have adm : K.Adm (hv H) (max φ j) j :=
      .inr ⟨H,[],ne,dh,bh.weaken (le_max_left _ _),List.Pairwise.nil,
        fun _ h=>by simp at h,le_max_right _ _,by funext b; simp [sumL]⟩
    exact carry_all hR K j adm cal (start:=0) (.inl rfl) eps (fun c=>c.elim)
      (fun {b} eb fb=>by rw [veblenWith_zero]; exact base eb ((le_max_left _ _).trans_lt fb)) ea
      (max_lt fa ja) ja
  have la := epsilon_is_limit ea
  let N : O → O := fun i=>hv H a+a^(2+i)
  have NN : IsNormal N :=
    (isNormal_add_right _).comp ((isNormal_opow (one_lt_eps'' ea)).comp (isNormal_add_right 2))
  have top : N a=hv H a+Pn 0 a := by
    have two : (2:O)+a=a := add_absorp (b:=1) (by rw [opow_one]; exact natCast_lt_omega0 2)
      (by rw [opow_one]; exact (omega_lt_of_epsilon ea).le)
    simp only [N,two,Pn_zero,sp_eq ea]
  have lowN (i : O) : a≤N i :=
    (source_lt_hv ea ne (fun t ht=>(bh t ht).1)).le.trans le_self_add
  rw [←top]
  constructor
  · intro reach δ hδ
    have hs := la.isSuccPrelimit.succ_lt hδ
    rw [Order.succ_eq_add_one] at hs
    have r := rowOne_between hR le_rfl (lowN _) (NN.monotone hs.le) reach
    have t := (carry (δ+1) hs).mp r
    rw [test_fixed (not_lim_succ'' δ),D_succ,Sx_fixed_iff (good_depth δ) cal] at t
    have one := t.2 1 (one_lt_eps'' ea)
    rwa [show (1:O)=0+1 by rw [zero_add],Lv_succ,Lv_zero] at one
  · intro fixed
    have lm := NN.map_isSuccLimit la
    have strict : a<N a := (lowN 1).trans_lt (NN.strictMono (one_lt_eps'' ea))
    apply rowOne_right_at_limit hR le_rfl strict
      (fun _ h=>lm.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro d ad dj
    obtain ⟨i,hi,di⟩ := (NN.lt_iff_exists_lt la).mp dj
    have r := (carry i hi).mpr (test_of_fixed (fixed i hi))
    exact rowOne_between hR le_rfl ad di.le r

end LogicUnity.CrossRepo.LevelReachCarry

#print axioms LogicUnity.CrossRepo.LevelReachCarry.head_base_carry
#print axioms LogicUnity.CrossRepo.LevelReachCarry.headContexts
#print axioms LogicUnity.CrossRepo.LevelReachCarry.unit0

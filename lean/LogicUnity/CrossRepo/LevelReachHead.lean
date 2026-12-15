import LogicUnity.CrossRepo.LevelReachScale

/-! Head contexts with point-dependent coefficients
(draft `tracks/A-reflection-algebra/notes/drafts/I1-LEVEL-REACH-draft.md`).

A *head* is a list `H` of pairs `(k, γ)` with strictly decreasing levels `k : ℕ` and
positive constant coefficients `γ`; its value is
`hv H b = Σ Pn k b · γ = b^b · (b^(k₁)·γ₁ + … + b^(kₙ)·γₙ)`,
i.e. the self power `b^b` times a coefficient that depends on the point `b`.

* `PreTrace`: what the reflection step needs from a prefix `Y` standing above the
  leading power of a scale: markers forcing every additive copy to transport `Y`
  from below, and band terms for `Y` followed by any smaller term.
* `preTrace_list`: every head above level `k` is such a prefix (markers from
  `Pn_trace` and `finite_protected_pure_scale_trace`, band terms from
  `Pn_coefficient_term`).
* `pre_scale_succ`: `ScaleReflection.scale_coefficient_succ_of_room` with a prefix.
* `headChart`, `head_base_carry`: the source chart and the depth-zero carry above
  `hv H b + sumL L b`, generalizing A-R1016's `selfChart` / `self_base_carry`
  (the case `H = [(0,M)]`).
* `headContexts`: these contexts together with those of `TransfiniteContexts`, an
  instance of `TransfiniteCarry.Contexts`. -/
namespace LogicUnity.CrossRepo.LevelReachHead

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo LogicUnity.CrossRepo.ScaleReflection
open LogicUnity.CrossRepo.TransfinitePowers LogicUnity.CrossRepo.TransfiniteCarry
open LogicUnity.CrossRepo.TransfiniteContexts
open LogicUnity.CrossRepo.ClosedTypesHowardScale LogicUnity.CrossRepo.ClosedTypesHowardCarry
open LogicUnity.CrossRepo.LevelReachScale
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

/-! ### Heads -/

/-- The value of a head: `Σ Pn k b · γ`. -/
noncomputable def hv : List (ℕ×O) → O → O
  | [],_ => 0
  | t::H,b => Pn t.1 b*t.2+hv H b

theorem hv_nil (b : O) : hv [] b=0 := rfl
theorem hv_cons (t : ℕ×O) (H : List (ℕ×O)) (b : O) : hv (t::H) b=Pn t.1 b*t.2+hv H b := rfl

theorem hv_append (H : List (ℕ×O)) (t : ℕ×O) (b : O) :
    hv (H++[t]) b=hv H b+Pn t.1 b*t.2 := by
  induction H with
  | nil => simp [hv]
  | cons s H ih => simp only [List.cons_append,hv,ih,add_assoc]

/-- Strictly decreasing levels. -/
def DecH (H : List (ℕ×O)) : Prop := H.Pairwise (fun s t=>t.1<s.1)

/-- Positive coefficients at most `φ`. -/
def BdH (φ : O) (H : List (ℕ×O)) : Prop := ∀ t∈H,0<t.2 ∧ t.2≤φ

theorem BdH.weaken {φ φ' : O} {H : List (ℕ×O)} (h : BdH φ H) (le : φ≤φ') : BdH φ' H :=
  fun t ht=>⟨(h t ht).1,(h t ht).2.trans le⟩

theorem hv_lt {a : O} (ea : (ω:O)^a=a) {k : ℕ} :
    ∀ {H : List (ℕ×O)},(∀ t∈H,t.1<k) → (∀ t∈H,t.2<a) → hv H a<Pn k a
  | [],_,_ => Pn_pos k a
  | t::H,hl,hc => by
    have P : IsPrincipal (·+·) (Pn k a) := isPrincipal_add_omega0_opow _
    have h1 : Pn t.1 a*t.2<Pn k a :=
      (Pn_mul_lt_succ ea (hc t (by simp)) t.1).trans_le (Pn_mono a (hl t (by simp)))
    exact P h1 (hv_lt ea (fun s hs=>hl s (by simp [hs])) (fun s hs=>hc s (by simp [hs])))

theorem hv_ge {a : O} {k : ℕ} {H : List (ℕ×O)} (ne : H≠[]) (bd : ∀ t∈H,k≤t.1 ∧ 0<t.2) :
    Pn k a≤hv H a := by
  cases H with
  | nil => exact (ne rfl).elim
  | cons t H =>
    obtain ⟨kt,tp⟩ := bd t (by simp)
    have B := mul_le_mul_right (Order.one_le_iff_pos.mpr tp) (Pn t.1 a)
    rw [mul_one] at B
    exact (Pn_mono a kt).trans (B.trans le_self_add)

theorem source_lt_hv {a : O} (ea : (ω:O)^a=a) {H : List (ℕ×O)} (ne : H≠[])
    (bd : ∀ t∈H,0<t.2) : a<hv H a :=
  (source_lt_Pn ea 0).trans_le (hv_ge ne (fun t ht=>⟨Nat.zero_le _,bd t ht⟩))

/-! ### Prefixes -/

/-- A prefix standing above every term below `Bd`. -/
structure PreTrace (R : Rows) (floor : O) (Y Bd : O → O) : Prop where
  trace : ∀ {a : O},(ω:O)^a=a → floor<a → ∃ S : Finset O,Y a∈S ∧ (∀ x∈S,x≤Y a+(a+a)) ∧
    ∀ f : O → O,AddCopy R 1 S f → (∀ x∈S,x<a → f x=x) → (ω:O)^f a=f a → floor<f a →
      R 1 a (Y a+(a+a)) → Y (f a)≤f (Y a)
  ext : ∀ fl : O,floor≤fl → ∀ V : O → O → O,
    (∀ {a r : O},(ω:O)^a=a → fl<a → r<a → V a r<Bd a) →
    (∃ T : O → BandTerm,(∀ r,(T r).IsNew) ∧ ∀ {a r : O},(ω:O)^a=a → fl<a → r<a →
      (T r).Valid a ∧ (T r).val a=V a r) →
    ∃ T : O → BandTerm,(∀ r,(T r).IsNew) ∧ ∀ {a r : O},(ω:O)^a=a → fl<a → r<a →
      (T r).Valid a ∧ (T r).val a=Y a+V a r

theorem PreTrace.mono {floor floor' : O} {Y Bd : O → O} (Q : PreTrace R floor Y Bd)
    (h : floor≤floor') : PreTrace R floor' Y Bd := by
  refine ⟨fun ea fa=>?_,fun fl hf V small T=>Q.ext fl (h.trans hf) V small T⟩
  obtain ⟨S,yS,cap,force⟩ := Q.trace ea (h.trans_lt fa)
  exact ⟨S,yS,cap,fun f copy keep ee ff reach=>force f copy keep ee (h.trans_lt ff) reach⟩

/-- **Every head above level `k` is a prefix over the scale `Pn k`.** -/
theorem preTrace_list (hR : presents (· ≤ 1) true R) (k : ℕ) {φ : O} :
    ∀ H : List (ℕ×O),DecH H → (∀ t∈H,k<t.1) → BdH φ H →
      PreTrace R φ (hv H) (fun b=>Pn k b*b) := by
  classical
  intro H
  induction H with
  | nil =>
    intro _ _ _
    refine ⟨fun {a} _ _=>⟨{0},by simp [hv],by simp [hv],fun f _ _ _ _ _=>by simp [hv]⟩,?_⟩
    rintro fl _ V _ ⟨T,new,hT⟩
    exact ⟨T,new,fun ea fa ra=>by rw [hv_nil,zero_add]; exact hT ea fa ra⟩
  | cons t H ih =>
    intro dec lv bd
    have dec' := List.pairwise_cons.mp dec
    have IH := ih dec'.2 (fun s hs=>lv s (List.mem_cons_of_mem _ hs))
      (fun s hs=>bd s (List.mem_cons_of_mem _ hs))
    obtain ⟨tp,tφ⟩ := bd t (by simp)
    refine ⟨fun {a} ea fa=>?_,?_⟩
    · obtain ⟨S1,yS,capS1,force1⟩ := IH.trace ea fa
      obtain ⟨M,aM,pM,capM,_,forceM⟩ := Pn_trace hR ea t.1
      have t2a : t.2<a := tφ.trans_lt fa
      obtain ⟨Q,_,_,zQ,capQ,_,forceQ⟩ := finite_protected_pure_scale_trace hR ea
        (a_le_kn ea t.1) (kn_inside hR ea t.1) t.2 tp t2a
      let z := Pn t.1 a*t.2
      let y := hv H a
      have zQ' : z∈Q := zQ
      have Pz : Pn t.1 a≤z := by
        have B := mul_le_mul_right (Order.one_le_iff_pos.mpr tp) (Pn t.1 a)
        rwa [mul_one] at B
      let S := insert (z+y) ((S1∪M)∪Q)
      have i1 : S1⊆S := fun x hx=>Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      have i2 : M⊆S := fun x hx=>Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
      have i3 : Q⊆S := fun x hx=>Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
      have top : z+(a+a)≤z+y+(a+a) := by
        rw [add_assoc]; exact add_le_add le_rfl le_add_self
      refine ⟨S,Finset.mem_insert_self _ _,?_,?_⟩
      · intro x hx
        change x≤z+y+(a+a)
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact le_self_add
        rcases Finset.mem_union.mp hx with hx|hx
        · rcases Finset.mem_union.mp hx with hx|hx
          · exact (capS1 x hx).trans (add_le_add le_add_self le_rfl)
          · exact (capM x hx).trans ((add_le_add Pz (tip_le t.1 a)).trans top)
        · refine (capQ x hx).trans ((add_le_add le_rfl ?_).trans top)
          exact ((scaleTail_le t.2).trans t2a.le).trans le_self_add
      · intro f copy keep ee ff reach
        change R 1 a (z+y+(a+a)) at reach
        change Pn t.1 (f a)*t.2+hv H (f a)≤f (z+y)
        have reach1 : R 1 a (y+(a+a)) := rowOne_between hR le_rfl
          (le_self_add.trans le_add_self) (add_le_add le_add_self le_rfl) reach
        have reach0 : R 1 a (sp a+(a+a)) := rowOne_between hR le_rfl
          ((source_lt_sp ea).le.trans le_self_add)
          (add_le_add ((sp_le_Pn t.1 a).trans (Pz.trans le_self_add)) le_rfl) reach
        have h1 := force1 f (copy.restrict i1) (fun x hx=>keep x (i1 hx)) ee ff reach1
        obtain ⟨_,pw⟩ := forceM S f i2 copy (Proofs.N61.epsilon_pos ee) reach0
        have h2 := forceQ f (copy.restrict i3) (fun x hx=>keep x (i3 hx)) ee (tφ.trans_lt ff)
          (kn t.1 (f a)) (a_le_kn ee t.1) (kn_inside hR ee t.1) pw
        have eq : f z+f y=f (z+y) :=
          copy.add z (i3 zQ') y (i1 yS) (z+y) (Finset.mem_insert_self _ _) rfl
        exact (add_le_add h2 h1).trans_eq eq
    · rintro fl hfl V small ⟨T,new,hT⟩
      obtain ⟨T1,_,h1⟩ := IH.ext fl hfl V small ⟨T,new,hT⟩
      have small' : ∀ {a r : O},(ω:O)^a=a → fl<a → r<a → hv H a+V a r<Pn t.1 a := by
        intro a r ea fa ra
        have P : IsPrincipal (·+·) (Pn t.1 a) := isPrincipal_add_omega0_opow _
        refine P (hv_lt ea (fun s hs=>dec'.1 s hs)
          (fun s hs=>((bd s (List.mem_cons_of_mem _ hs)).2.trans hfl).trans_lt fa)) ?_
        have h := small ea fa ra
        rw [← Pn_succ ea] at h
        exact h.trans_le (Pn_mono a (lv t (by simp)))
      obtain ⟨T2,new2,h2⟩ := Pn_coefficient_term t.1 fl (fun a r=>hv H a+V a r) small'
        ⟨T1,fun ea fa ra=>h1 ea fa ra⟩ t.2 tp
      refine ⟨T2,new2,fun {a r} ea fa ra=>?_⟩
      obtain ⟨v,e⟩ := h2 ea ((tφ.trans hfl).trans_lt fa) fa ra
      exact ⟨v,by rw [e,hv_cons,add_assoc]⟩

/-! ### The reflection step with a prefix -/

/-- `scale_coefficient_succ_of_room` with a prefix `Y` above the scale. -/
theorem pre_scale_succ {hR : presents (· ≤ 1) true R} (s : PowerScale R hR)
    {floor : O} {V Y : O→O} (P : PTail R s.P floor V) (sf : s.floor≤floor)
    (Q : PreTrace R floor Y (fun b=>s.P b*b))
    {c buf : O} (cp : 0<c)
    (bufC : ∀ {b : O},(ω:O)^b=b → max c floor<b → buf<b)
    {a r : O} (ea : (ω:O)^a=a) (fa : max c floor<a) (ra : r<a)
    (two : a+a≤s.P a)
    (room : s.P a*c+scaleTail c≤Y a+scaleTop s c V buf a)
    (endpoint : s.P a+s.tip a≤Y a+scaleTop s c V buf a) :
    R 1 a (Y a+scaleTop s c V buf a+(r+1))↔
    ∀ p<a,∃ e,p<e ∧ e<a ∧ max c floor<e ∧ r<e ∧ (ω:O)^e=e ∧
      R 1 e (Y e+scaleTop s c V buf e+r) := by
  classical
  have ca := (le_max_left c floor).trans_lt fa
  have fla := (le_max_right c floor).trans_lt fa
  have sfa : s.floor<a := sf.trans_lt fla
  have small {b : O} (eb : (ω:O)^b=b) (cb : max c floor<b) {r : O} (rb : r<b) : buf+r<b :=
    (eb ▸ isPrincipal_add_omega0_opow b : IsPrincipal (·+·) b) (bufC eb cb) rb
  constructor
  · intro reach p pa
    obtain ⟨S,_,_,cs,capS,_,forceS⟩ := finite_protected_pure_scale_trace hR ea
      (s.lower ea sfa) (s.inside ea sfa) c cp ca
    obtain ⟨M,capM,forceM⟩ := s.trace ea sfa
    obtain ⟨T,ts,capT,forceT⟩ := P.trace ea fla
    obtain ⟨W,yW,capW,forceW⟩ := Q.trace ea fla
    let b := s.P a
    let z := b*c
    let v := z+V a
    let y := Y a
    let u := y+v
    let q := buf+r
    let t := u+q
    let F : Finset O :=
      (((({0,p,a,max c floor,q,r,v,u,y,t} : Finset O)∪S)∪T)∪M)∪W
    have qa : q<a := small ea fa ra
    have hT0 : Y a+scaleTop s c V buf a≤t := by
      change y+(z+V a+buf)≤y+(z+V a)+(buf+r)
      rw [← add_assoc y (z+V a) buf]
      exact add_le_add le_rfl le_self_add
    have endBound : b+s.tip a≤t := endpoint.trans hT0
    have low : a≤t := (s.above ea sfa).le.trans (le_self_add.trans endBound)
    have boundS : z+scaleTail c≤t := room.trans hT0
    have bz : b≤z := by
      have B := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) b
      rwa [mul_one] at B
    have boundW : y+(a+a)≤t :=
      (add_le_add le_rfl (two.trans (bz.trans le_self_add))).trans le_self_add
    have E : Y a+scaleTop s c V buf a+(r+1)=Order.succ t := by
      simp only [scaleTop,Order.succ_eq_add_one,t,u,v,q,z,b,y,add_assoc]
    have bound (x : O) (hx : x∈F) : x<Y a+scaleTop s c V buf a+(r+1) := by
      rw [E]
      apply (Order.lt_succ_iff).mpr
      rcases Finset.mem_union.mp hx with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · rcases Finset.mem_union.mp hx with hx|hx
          · rcases Finset.mem_union.mp hx with hx|hx
            · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
              rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact zero_le
              · exact pa.le.trans low
              · exact low
              · exact fa.le.trans low
              · exact qa.le.trans low
              · exact ra.le.trans low
              · exact le_add_self.trans le_self_add
              · exact le_self_add
              · exact le_self_add.trans le_self_add
              · exact le_rfl
            · exact (capS x hx).trans boundS
          · exact (capT x hx).le.trans (le_self_add.trans endBound)
        · exact (capM x hx).trans endBound
      · exact (capW x hx).trans boundW
    obtain ⟨f,hf,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
    have mem0 {x : O} (h : x∈({0,p,a,max c floor,q,r,v,u,y,t} : Finset O)) : x∈F :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ h)))
    have f0 : (0:O)∈F := mem0 (by simp)
    have faM : a∈F := mem0 (by simp)
    have ffl : max c floor∈F := mem0 (by simp)
    have fq : q∈F := mem0 (by simp)
    have fr : r∈F := mem0 (by simp)
    have fv : v∈F := mem0 (by simp)
    have fu : u∈F := mem0 (by simp)
    have fy : y∈F := mem0 (by simp)
    have ft : t∈F := mem0 (by simp)
    have fp : p∈F := mem0 (by simp)
    have incS : S⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    have incT : T⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hx))
    have incM : M⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have incW : W⊆F := fun _ hx=>Finset.mem_union_right _ hx
    have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x<y) : f x<f y :=
      lt_of_not_ge (fun ge=>h.not_ge ((ord y hy x hx).mpr ge))
    have pe : p<f a := (fix p fp pa) ▸ lt fp faM pa
    have fe : max c floor<f a := (fix _ ffl fa) ▸ lt ffl faM fa
    have re : r<f a := (fix _ fr ra) ▸ lt fr faM ra
    have copy : AddCopy R 1 F f := by
      refine ⟨fun _ hx _ hy h=>lt hx hy h,?_,?_,?_⟩
      · intro x hx
        constructor
        · rintro rfl
          exact fix 0 f0 (epsilon_pos ea)
        · intro eq
          by_contra! hn
          have hl := lt f0 hx (pos_of_ne_zero hn)
          rw [fix 0 f0 (epsilon_pos ea),eq] at hl
          exact (lt_irrefl _ hl)
      · exact fun X hx Y hy Z hz h=>(add rfl X hx Y hy Z hz).mp h
      · exact fun j hj X hx Y hy h=>(row j hj X hx Y hy).mp h
    have flfe : floor<f a := (le_max_right c floor).trans_lt fe
    have sfe : s.floor<f a := sf.trans_lt flfe
    have orig := rowOne_between hR le_rfl ((s.above ea sfa).le.trans le_self_add)
      (endBound.trans ((bound t ft).le)) reach
    obtain ⟨ee,power⟩ := forceM F f faM incM copy (fun x hx xa=>fix x hx xa)
      (zero_le.trans_lt pe) sfe orig
    have zBound := forceS f (copy.restrict incS) (fun _ hx=>fix _ (incS hx)) ee
      ((le_max_left c floor).trans_lt fe) (s.k (f a)) (s.lower ee sfe) (s.inside ee sfe) power
    have vBound := forceT f (copy.restrict incT) (fun _ hx=>fix _ (incT hx)) ee flfe
    have reachW := rowOne_between hR le_rfl (le_self_add.trans le_add_self)
      (boundW.trans (bound t ft).le) reach
    have yBound := forceW f (copy.restrict incW) (fun _ hx=>fix _ (incW hx)) ee flfe reachW
    have eV := copy.add _ (incS cs) _ (incT ts) _ fv (show z+V a=v from rfl)
    have eU := copy.add _ fy _ fv _ fu (show y+v=u from rfl)
    have eT := copy.add _ fu _ fq _ ft (show u+q=t from rfl)
    have image : Y (f a)+scaleTop s c V buf (f a)+r≤f t := by
      rw [←eT,←eU,←eV,fix q fq qa]
      simp only [scaleTop,add_assoc,q]
      exact add_le_add yBound (add_le_add zBound (add_le_add vBound le_rfl))
    have reachT := copy.row 1 le_rfl _ faM _ ft
      (rowOne_between hR le_rfl low (bound t ft).le reach)
    exact ⟨f a,pe,hf a faM,fe,re,ee,rowOne_between hR le_rfl
      ((scaleTop_lower s ee sfe cp V buf).trans (le_add_self.trans le_self_add)) image reachT⟩
  · intro cof
    let q := buf+r
    obtain ⟨T,new,term⟩ := s.coeffTerm floor (fun a r=>V a+r) sf P.small P.term c cp
    have bd : ∀ {b r : O},(ω:O)^b=b → max c floor<b → r<b →
        (ω:O)^(s.k b)*c+(V b+r)<s.P b*b := by
      intro b r eb fb rb
      have cb := (le_max_left c floor).trans_lt fb
      have vs := P.small eb ((le_max_right c floor).trans_lt fb) rb
      calc (ω:O)^(s.k b)*c+(V b+r)<s.P b*c+s.P b := (isNormal_add_right _).strictMono vs
        _ = s.P b*Order.succ c := by rw [Order.succ_eq_add_one,mul_add,mul_one]
        _ ≤ s.P b*b := mul_le_mul_right (Order.succ_le_of_lt cb) _
    obtain ⟨T2,new2,term2⟩ := Q.ext (max c floor) (le_max_right _ _)
      (fun b r=>(ω:O)^(s.k b)*c+(V b+r)) bd
      ⟨T,new,fun eb fb rb=>term eb ((le_max_left c floor).trans_lt fb)
        ((le_max_right c floor).trans_lt fb) rb⟩
    have qa : q<a := small ea fa ra
    obtain ⟨tV,tE⟩ := term2 ea fa qa
    have Eq (b : O) : Y b+((ω:O)^s.k b*c+(V b+q))=Y b+scaleTop s c V buf b+r := by
      simp only [scaleTop,PowerScale.P,q,add_assoc]
    have H := rowOne_succ_of_cofinal_bandTerms hR ea tV (new2 q) (by
      intro p hp
      obtain ⟨e,pe,ea',fe,re,ee,reach⟩ := cof p hp
      obtain ⟨eV,eE⟩ := term2 ee fe (small ee fe re)
      exact ⟨e,ea',pe,ee,eV,(eE.trans (Eq e)) ▸ reach⟩)
    rw [tE,Eq a,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

end LogicUnity.CrossRepo.LevelReachHead

#print axioms LogicUnity.CrossRepo.LevelReachHead.preTrace_list
#print axioms LogicUnity.CrossRepo.LevelReachHead.pre_scale_succ

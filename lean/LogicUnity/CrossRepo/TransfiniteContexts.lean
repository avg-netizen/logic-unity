import LogicUnity.CrossRepo.TransfinitePowers
import LogicUnity.CrossRepo.TransfiniteCarry

/-! The depth-zero carry for contexts with ordinal exponents, and with it the
arithmetic description of `longMinimum 1` (note A-R973).

A context is a finite sum `b^(2+e₁)·c₁ + … + b^(2+eₙ)·cₙ` with strictly
decreasing exponents and positive coefficients (`sumL`). Its lower terms
together with a multiple of the source form a protected tail below the leading
power (`tail_protected`), so the reflection step of `ScaleReflection` gives a
source chart (`chart`) and the chart gives the depth-zero carry
(`base_carry`). One case is separate: a single power with coefficient one has
its first multiple of the source for free, and the chart starts one step
later.

These contexts are an instance of `TransfiniteCarry.Contexts`
(`contexts`), which removes the assumption from `power_all`, `self_power`
and `longMinimum_one_diagonal`. -/
namespace LogicUnity.CrossRepo.TransfiniteContexts

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo LogicUnity.CrossRepo.DepthHierarchy
open LogicUnity.CrossRepo.ScaleReflection LogicUnity.CrossRepo.TransfinitePowers
open LogicUnity.CrossRepo.TransfiniteCarry

private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- The value of a list of terms `(e,c)`, each read as `b^(2+e)·c`. -/
noncomputable def sumL : List (O×O) → O → O
  | [],_ => 0
  | t::L,b => b^(2+t.1)*t.2+sumL L b

theorem sumL_append (L : List (O×O)) (t : O×O) (b : O) :
    sumL (L++[t]) b=sumL L b+b^(2+t.1)*t.2 := by
  induction L with
  | nil => simp [sumL]
  | cons s L ih => simp only [List.cons_append,sumL,ih,add_assoc]

/-- Strictly decreasing exponents. -/
def Dec (L : List (O×O)) : Prop := L.Pairwise (fun s t=>t.1<s.1)

/-- Exponents at least `e`; exponents and coefficients at most `φ`; positive coefficients. -/
def Bd (φ e : O) (L : List (O×O)) : Prop := ∀ t∈L,e≤t.1 ∧ t.1≤φ ∧ 0<t.2 ∧ t.2≤φ

theorem pow_eq_px {a : O} (ea : (ω:O)^a=a) (e : O) : a^(2+e)=px a (1+e) := by
  rw [px_eq_opow ea,← add_assoc,one_add_one_eq_two]

theorem square_le_sumL {a : O} (ea : (ω:O)^a=a) {φ e : O} {L : List (O×O)} (ne : L≠[])
    (bd : Bd φ e L) : a*a≤sumL L a := by
  cases L with
  | nil => exact (ne rfl).elim
  | cons t L =>
    have cp := (bd t (by simp)).2.2.1
    rw [sumL,pow_eq_px ea]
    have B := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (px a (1+t.1))
    rw [mul_one] at B
    exact (square_le_px ea le_self_add).trans (B.trans le_self_add)

/-- The lower terms of a context with a multiple of the source, below any higher power. -/
theorem tail_protected (hR : presents (· ≤ 1) true R) {φ : O} (L : List (O×O)) :
    Dec L → Bd φ 0 L → ∀ ε : O,1≤ε → (∀ t∈L,1+t.1<ε) → ∀ w : O,
      PTail R (fun a=>px a ε) (max φ w) (fun a=>sumL L a+a*w) := by
  induction L with
  | nil =>
    intro _ _ ε e1 _ w
    have P := (PTail.source hR w e1).mono (le_max_right φ w) (fun _ _=>le_rfl)
    exact P.congr (fun _ _=>by rw [sumL,zero_add])
  | cons t L ih =>
    intro dec bd ε _ top w
    have dec' := List.pairwise_cons.mp dec
    obtain ⟨_,tφ,cp,cφ⟩ := bd t (by simp)
    have IH := ih dec'.2 (fun s hs=>bd s (List.mem_cons_of_mem _ hs)) (1+t.1) le_self_add
      (fun s hs=>(add_lt_add_iff_left 1).mpr (dec'.1 s hs)) w
    have G := PTail.grow hR (le_self_add : (1:O)≤1+t.1) IH
      (fun ea fa=>one_add_lt ea (tφ.trans_lt ((le_max_left φ w).trans_lt fa))) cp
    have M := G.mono (max_le (cφ.trans (le_max_left φ w)) le_rfl : max t.2 (max φ w)≤max φ w)
      (fun {a} _ _=>px_mono a (Order.add_one_le_of_lt (top t (by simp))))
    exact M.congr (fun ea _=>by rw [sumL,pow_eq_px ea,add_assoc])

/-- The source chart of a context, for an offset map `w` and a buffer `sh`. -/
theorem chart (hR : presents (· ≤ 1) true R) {φ e1 c1 : O} {rest : List (O×O)}
    (dec : Dec ((e1,c1)::rest)) (bd : Bd φ 0 ((e1,c1)::rest))
    {w sh : O → O} (wn : IsNormal w) (wl : ∀ u,u≤w u)
    (wlt : ∀ {a u : O},(ω:O)^a=a → u<a → w u<a) (ws : ∀ u,w (u+1)=w u+1)
    (shlt : ∀ {a : O} (u : O),(ω:O)^a=a → φ<a → sh u<a)
    (bufIff : ∀ {a u : O},(ω:O)^a=a → φ<a → u<a →
      (R 1 a (sumL ((e1,c1)::rest) a+a*w u+sh u)↔R 1 a (sumL ((e1,c1)::rest) a+a*w u)))
    (room : ∀ {a u : O},(ω:O)^a=a → φ<a → u<a → scaleTail c1≤sumL rest a+a*w u+sh u)
    (endpoint : ∀ {a u : O},(ω:O)^a=a → φ<a → u<a →
      px a (1+e1)+(a+powerTail (1+e1))≤px a (1+e1)*c1+(sumL rest a+a*w u)+sh u) :
    SourceOffsetChart R φ (fun u a=>sumL ((e1,c1)::rest) a+a*w u)
      (fun u a=>sumL ((e1,c1)::rest) a+a*w u+sh u) := by
  obtain ⟨_,e1φ,cp,cφ⟩ := bd (e1,c1) (by simp)
  have dec' := List.pairwise_cons.mp dec
  have low {a : O} (ea : (ω:O)^a=a) : a≤sumL ((e1,c1)::rest) a :=
    (self_le_square ea).trans (square_le_sumL ea (by simp) bd)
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
    change sumL ((e1,c1)::rest) a+a*w u+sh u+a=sumL ((e1,c1)::rest) a+a*w (u+1)
    rw [ws,mul_add,mul_one,add_assoc (sumL ((e1,c1)::rest) a+a*w u) (sh u) a,e,add_assoc]
  · intro a u r ea fa ra
    have φa := (le_max_left φ u).trans_lt fa
    have ua := (le_max_right φ u).trans_lt fa
    let s := powScale hR (1+e1) le_self_add e1 (fun eb fb=>one_add_lt eb fb)
    have P : PTail R s.P (max φ (w u)) (fun b=>sumL rest b+b*w u) :=
      tail_protected hR rest dec'.2 (fun t ht=>bd t (List.mem_cons_of_mem _ ht)) (1+e1)
        le_self_add (fun t ht=>(add_lt_add_iff_left 1).mpr (dec'.1 t ht)) (w u)
    have eqTop (b : O) (eb : (ω:O)^b=b) (x : O) :
        scaleTop s c1 (fun b=>sumL rest b+b*w u) x b=sumL ((e1,c1)::rest) b+b*w u+x := by
      change px b (1+e1)*c1+(sumL rest b+b*w u)+x=(b^(2+e1)*c1+sumL rest b)+b*w u+x
      rw [pow_eq_px eb]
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
    have H := scale_coefficient_succ_of_room s P (e1φ.trans (le_max_left φ (w u))) cp
      (buf:=sh u)
      (fun eb hb=>shlt u eb ((le_max_left φ u).trans_lt ((fl eb).mp hb)))
      (fun eb hb=>room eb ((le_max_left φ u).trans_lt ((fl eb).mp hb))
        ((le_max_right φ u).trans_lt ((fl eb).mp hb)))
      ea ((fl ea).mpr fa) ra (endpoint ea φa ua)
    rw [eqTop a ea] at H
    change R 1 a (sumL ((e1,c1)::rest) a+a*w u+sh u+(r+1))↔
      ∀ p<a,∃ e,p<e ∧ e<a ∧ max φ u<e ∧ r<e ∧ (ω:O)^e=e ∧
        R 1 e (sumL ((e1,c1)::rest) e+e*w u+sh u+r)
    constructor
    · intro h p pa
      obtain ⟨e,pe,ea',fe,re,ee,reach⟩ := H.mp h p pa
      rw [eqTop e ee] at reach
      exact ⟨e,pe,ea',(fl ee).mp fe,re,ee,reach⟩
    · intro h
      apply H.mpr
      intro p pa
      obtain ⟨e,pe,ea',fe,re,ee,reach⟩ := h p pa
      refine ⟨e,pe,ea',(fl ee).mpr fe,re,ee,?_⟩
      rw [eqTop e ee]
      exact reach

private theorem rank_range_self {f g : O → O} (cal : Calibrates f g) (a : O) :
    a∈Set.range (veblenWith f a)↔diagonal f a=a := by
  constructor
  · rintro ⟨i,eq⟩
    have low := left_le_veblenWith cal.normal cal.positive a 0
    have hi := ((isNormal_veblenWith cal.normal a).monotone
      (show (0:O) ≤ i from zero_le)).trans_eq eq
    exact le_antisymm hi low
  · exact fun h=>⟨0,h⟩

private theorem offset_at_epsilon {start a : O} (st : start=0 ∨ start=1)
    (ea : (ω:O)^a=a) : start+a=a := by
  rcases st with rfl|rfl
  · exact zero_add a
  · exact one_add_of_omega0_le (omega_lt_of_epsilon ea).le

/-- The depth-zero carry for every context. -/
theorem base_carry (hR : presents (· ≤ 1) true R) {φ : O} {L : List (O×O)} (ne : L≠[])
    (dec : Dec L) (bd : Bd φ 0 L) {F G : O → O} (cal : Calibrates F G) {start : O}
    (st : start=0 ∨ start=1)
    (eps : ∀ u i,(ω:O)^(veblenWith F (start+u) i)=veblenWith F (start+u) i)
    (base : ∀ {a : O},(ω:O)^a=a → φ<a →
      (R 1 a (sumL L a)↔a∈Set.range (veblenWith F start)))
    {a : O} (ea : (ω:O)^a=a) (fa : φ<a) :
    R 1 a (sumL L a+a*a)↔diagonal F a=a := by
  classical
  cases L with
  | nil => exact (ne rfl).elim
  | cons t rest =>
  obtain ⟨e1,c1⟩ := t
  obtain ⟨_,e1φ,cp,cφ⟩ := bd (e1,c1) (by simp)
  have εlt {b : O} (eb : (ω:O)^b=b) (fb : φ<b) : 1+e1<b := one_add_lt eb (e1φ.trans_lt fb)
  have one {b : O} (eb : (ω:O)^b=b) : (1:O)<b := one_lt_omega0.trans (omega_lt_of_epsilon eb)
  by_cases unit : rest=[] ∧ c1=1
  · obtain ⟨rfl,rfl⟩ := unit
    have Xb {b : O} (eb : (ω:O)^b=b) : sumL [(e1,1)] b=px b (1+e1) := by
      simp only [sumL,mul_one,add_zero,pow_eq_px eb]
    have edge {b : O} (eb : (ω:O)^b=b) (fb : φ<b) :
        R 1 (px b (1+e1)) (px b (1+e1)+(b+powerTail (1+e1))) := by
      obtain ⟨_,_,_,_,edge,_⟩ := power_trace hR eb (εlt eb fb)
      exact edge (zero_lt_one.trans_le le_self_add)
    have free {b : O} (eb : (ω:O)^b=b) (fb : φ<b) {y : O} (hy : y≤b+powerTail (1+e1)) :
        R 1 b (px b (1+e1)+y)↔R 1 b (px b (1+e1)) := by
      constructor
      · exact fun h=>rowOne_between hR le_rfl (source_le_px eb _) le_self_add h
      · intro h
        exact rowOne_between hR le_rfl ((source_le_px eb _).trans le_self_add)
          (add_le_add_right hy _) (rowOne_transitive hR le_rfl h (edge eb fb))
    have ptlt {b : O} (eb : (ω:O)^b=b) (fb : φ<b) : powerTail (1+e1)<b :=
      (powerTail_le _).trans_lt (εlt eb fb)
    let sh : O → O := fun u=>if u=0 then powerTail (1+e1) else 0
    have C := chart hR dec bd (w:=fun u=>1+u) (sh:=sh) (isNormal_add_right 1)
      (fun u=>le_add_self) (fun eb ub=>one_add_lt eb ub) (fun u=>(add_assoc 1 u 1).symm)
      (fun {b} u eb fb=>by
        change (if u=0 then powerTail (1+e1) else 0)<b
        split
        · exact ptlt eb fb
        · exact Proofs.N61.epsilon_pos eb)
      (fun {b u} eb fb _=>by
        change R 1 b (sumL [(e1,1)] b+b*(1+u)+(if u=0 then powerTail (1+e1) else 0))↔
          R 1 b (sumL [(e1,1)] b+b*(1+u))
        by_cases uz : u=0
        · subst u
          rw [if_pos rfl,Xb eb,add_zero,mul_one,add_assoc]
          exact (free eb fb le_rfl).trans (free eb fb le_self_add).symm
        · rw [if_neg uz,add_zero])
      (fun {b u} eb _ _=>by
        change scaleTail 1≤sumL [] b+b*(1+u)+sh u
        have h := mul_le_mul_right (le_self_add : (1:O)≤1+u) b
        rw [mul_one] at h
        exact (scaleTail_le 1).trans ((one eb).le.trans (h.trans (le_add_self.trans le_self_add))))
      (fun {b u} eb fb _=>by
        change px b (1+e1)+(b+powerTail (1+e1))≤
          px b (1+e1)*1+(sumL [] b+b*(1+u))+(if u=0 then powerTail (1+e1) else 0)
        rw [mul_one,sumL,zero_add]
        by_cases uz : u=0
        · subst u
          rw [if_pos rfl,add_zero,mul_one,add_assoc]
        · rw [if_neg uz,add_zero]
          apply add_le_add_right
          have u1 : (1:O)≤u := Order.one_le_iff_pos.mpr (pos_of_ne_zero uz)
          have h := mul_le_mul_right (add_le_add_right u1 1) b
          rw [mul_add,mul_one] at h
          exact (add_le_add_right (ptlt eb fb).le b).trans h)
    have H := C.phase hR cal.normal st eps
      (fun {b} eb fb=>by
        change R 1 b (sumL [(e1,1)] b+b*(1+0))↔b∈Set.range (veblenWith F start)
        rw [add_zero,mul_one,Xb eb]
        exact (free eb fb le_self_add).trans ((Xb eb) ▸ base eb fb))
      a a ea fa le_rfl
    change R 1 a (sumL [(e1,1)] a+a*(1+a))↔_ at H
    rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,offset_at_epsilon st ea,
      rank_range_self cal] at H
    exact H
  · have wide : rest≠[] ∨ 1<c1 := by
      by_cases rz : rest=[]
      · exact .inr (lt_of_le_of_ne (Order.one_le_iff_pos.mpr cp)
          (fun h=>unit ⟨rz,h.symm⟩))
      · exact .inl rz
    have restLow {b : O} (eb : (ω:O)^b=b) (rz : rest≠[]) : b*b≤sumL rest b :=
      square_le_sumL eb rz (fun t ht=>bd t (List.mem_cons_of_mem _ ht))
    let sh : O → O := fun u=>if rest=[] ∧ u=0 then scaleTail c1 else 0
    have C := chart hR dec bd (w:=fun u=>u) (sh:=sh) IsNormal.id
      (fun u=>le_rfl) (fun _ ub=>ub) (fun u=>rfl)
      (fun {b} u eb fb=>by
        change (if rest=[] ∧ u=0 then scaleTail c1 else 0)<b
        split
        · exact (scaleTail_le c1).trans_lt (cφ.trans_lt fb)
        · exact Proofs.N61.epsilon_pos eb)
      (fun {b u} eb fb _=>by
        change R 1 b (sumL ((e1,c1)::rest) b+b*u+(if rest=[] ∧ u=0 then scaleTail c1 else 0))↔
          R 1 b (sumL ((e1,c1)::rest) b+b*u)
        by_cases z : rest=[] ∧ u=0
        · obtain ⟨rfl,rfl⟩ := z
          have hc : 1<c1 := wide.resolve_left (fun h=>h rfl)
          rw [if_pos ⟨rfl,rfl⟩]
          simp only [sumL,mul_zero,add_zero,pow_eq_px eb]
          have s1 : 1+e1+1<b := by
            rw [← Order.succ_eq_add_one]
            exact (epsilon_is_limit eb).isSuccPrelimit.succ_lt (εlt eb fb)
          exact px_coeff_buffer_iff hR eb hc (cφ.trans_lt fb) le_self_add s1
        · rw [if_neg z,add_zero])
      (fun {b u} eb fb _=>by
        change scaleTail c1≤sumL rest b+b*u+(if rest=[] ∧ u=0 then scaleTail c1 else 0)
        by_cases z : rest=[] ∧ u=0
        · rw [if_pos z]
          exact le_add_self
        · rw [if_neg z,add_zero]
          have cb : scaleTail c1≤b := (scaleTail_le c1).trans (cφ.trans fb.le)
          by_cases rz : rest=[]
          · have up : 0<u := pos_of_ne_zero (fun h=>z ⟨rz,h⟩)
            have h := mul_le_mul_right (Order.one_le_iff_pos.mpr up) b
            rw [mul_one] at h
            exact cb.trans (h.trans le_add_self)
          · exact cb.trans ((self_le_square eb).trans ((restLow eb rz).trans le_self_add)))
      (fun {b u} eb fb _=>by
        have ptlt : powerTail (1+e1)<b := (powerTail_le _).trans_lt (εlt eb fb)
        refine le_trans ?_ le_self_add
        rcases wide with rz|hc
        · have B := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (px b (1+e1))
          rw [mul_one] at B
          exact add_le_add B ((tip_lt_square eb ptlt).le.trans
            ((restLow eb rz).trans le_self_add))
        · have h2 : (1:O)+1≤c1 := by
            rw [← Order.succ_eq_add_one]
            exact Order.succ_le_of_lt hc
          have B := mul_le_mul_right h2 (px b (1+e1))
          rw [mul_add,mul_one] at B
          exact ((add_le_add_right (tip_lt_px eb le_self_add ptlt).le _).trans B).trans
            le_self_add)
    have H := C.phase hR cal.normal st eps
      (fun {b} eb fb=>by
        change R 1 b (sumL ((e1,c1)::rest) b+b*0)↔b∈Set.range (veblenWith F start)
        rw [mul_zero,add_zero]
        exact base eb fb)
      a a ea fa le_rfl
    rw [offset_at_epsilon st ea,rank_range_self cal] at H
    exact H

/-- The contexts with ordinal exponents. -/
noncomputable def contexts (hR : presents (· ≤ 1) true R) : Contexts R where
  Adm := fun X φ e=>∃ L : List (O×O),L≠[] ∧ Dec L ∧ Bd φ e L ∧ X=sumL L
  Corner := fun _=>False
  mono := by
    rintro X φ e e' ⟨L,ne,dec,bd,rfl⟩ le
    exact ⟨L,ne,dec,fun t ht=>⟨le.trans (bd t ht).1,(bd t ht).2⟩,rfl⟩
  weaken := by
    rintro X φ φ' e ⟨L,ne,dec,bd,rfl⟩ le
    exact ⟨L,ne,dec,fun t ht=>⟨(bd t ht).1,(bd t ht).2.1.trans le,(bd t ht).2.2.1,
      (bd t ht).2.2.2.trans le⟩,rfl⟩
  low := by
    rintro X φ e ⟨L,ne,dec,bd,rfl⟩ a ea _
    exact (self_le_square ea).trans (square_le_sumL ea ne bd)
  ext := by
    rintro X φ e v ⟨L,ne,dec,bd,rfl⟩ vp
    refine ⟨L++[(e,v)],by simp,?_,?_,?_⟩
    · refine List.pairwise_append.mpr ⟨dec,List.pairwise_singleton _ _,?_⟩
      intro s hs t ht
      rw [List.mem_singleton.mp ht]
      exact (lt_add_one e).trans_le (bd s hs).1
    · intro t ht
      rcases List.mem_append.mp ht with h|h
      · exact ⟨le_self_add.trans (bd t h).1,(bd t h).2.1.trans (le_max_left _ _),
          (bd t h).2.2.1,(bd t h).2.2.2.trans (le_max_left _ _)⟩
      · rw [List.mem_singleton.mp h]
        obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil L ne
        exact ⟨le_rfl,(le_self_add.trans (bd s hs).1).trans
          ((bd s hs).2.1.trans (le_max_left _ _)),vp,le_max_right _ _⟩
    · funext b
      exact (sumL_append L (e,v) b).symm
  ext_corner := fun _ _ h=>h
  init := by
    intro e c cp
    refine ⟨[(e,c)],by simp,List.pairwise_singleton _ _,?_,?_⟩
    · intro t ht
      rw [List.mem_singleton.mp ht]
      exact ⟨le_rfl,le_max_right _ _,cp,le_max_left _ _⟩
    · funext b
      simp [sumL]
  init_corner := fun h=>h.elim
  base := by
    rintro X φ ⟨L,ne,dec,bd,rfl⟩ F G cal start st eps _ base a ea fa
    exact base_carry hR ne dec bd cal st eps base ea fa

/-- Every power below the source is tested by the depth hierarchy over the scale. -/
theorem power_iff (hR : presents (· ≤ 1) true R) (δ : O) {a : O} (ea : (ω:O)^a=a) (da : δ<a) :
    R 1 a (a^(2+δ))↔Test δ (scale 0) a := power_all hR (contexts hR) δ ea da

/-- An epsilon number reaches its own power exactly when every depth below it fixes it. -/
theorem self_power_iff (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (a^a)↔∀ δ<a,D δ (scale 0) a=a := self_power hR (contexts hR) ea

/-- `longMinimum 1` is the least epsilon number fixed by every depth below itself. -/
theorem longMinimum_one_isLeast (hR : presents (· ≤ 1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ ∀ δ<a,D δ (scale 0) a=a} (longMinimum 1) :=
  longMinimum_one_diagonal hR (contexts hR)

/-- The same description for the canonical row system, with no hypothesis left. -/
theorem longMinimum_one_depths :
    IsLeast {a : O | (ω:O)^a=a ∧ ∀ δ<a,D δ (scale 0) a=a} (longMinimum 1) :=
  longMinimum_one_isLeast (presents_canon (· ≤ 1) true)

#print axioms base_carry
#print axioms contexts
#print axioms power_iff
#print axioms self_power_iff
#print axioms longMinimum_one_isLeast
#print axioms longMinimum_one_depths
end LogicUnity.CrossRepo.TransfiniteContexts

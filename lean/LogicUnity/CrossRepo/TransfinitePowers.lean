import LogicUnity.CrossRepo.ScaleReflection

/-! Powers of an epsilon source with an ordinal exponent, as scales
(note A-R973).

For an epsilon number `a`, `px a e = ω^(a+a·e) = a^(1+e)`. The exponent `e`
is any ordinal below `a`. Writing `e` as a sum of powers of ω, each further
summand `ω^r` multiplies the power by `a^(ω^r) = ω^(ω^(a+r))`, and the power
reached has an outgoing row-one edge of length exactly `a+r`. An additive
copy that fixes `r` and preserves that edge is therefore forced to send the
power at least as high as the corresponding power over the copied source
(`power_trace`). This replaces, for arbitrary exponents, the nested gadget
that `NestedPowerCopy` uses for finite ones.

The file then builds the scale `powScale e` and the two constructions of
protected tails below it: a multiple of the source (`PTail.source`) and one
more power with an ordinal coefficient (`PTail.grow`). -/
namespace LogicUnity.CrossRepo.TransfinitePowers

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo LogicUnity.CrossRepo.ScaleReflection
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- The exponent of `a^(1+e)` as a power of ω. -/
noncomputable def kx (a e : O) : O := a+a*e

/-- `a^(1+e)` for an epsilon number `a`. -/
noncomputable def px (a e : O) : O := (ω:O)^(kx a e)

theorem px_eq_opow {a : O} (ea : (ω:O)^a=a) (e : O) : px a e=a^(1+e) := by
  rw [px,kx]
  conv_rhs => rw [← ea]
  rw [← opow_mul,mul_add,mul_one]

theorem px_pos (a e : O) : 0<px a e := opow_pos _ omega0_pos

theorem kx_mono (a : O) {e e' : O} (h : e≤e') : kx a e≤kx a e' :=
  add_le_add_right (mul_le_mul_right h a) a

theorem px_mono (a : O) {e e' : O} (h : e≤e') : px a e≤px a e' :=
  (isNormal_opow one_lt_omega0).monotone (kx_mono a h)

theorem source_le_px {a : O} (ea : (ω:O)^a=a) (e : O) : a≤px a e := by
  conv_lhs => rw [← ea]
  exact (isNormal_opow one_lt_omega0).monotone le_self_add

theorem kx_succ (a e : O) : kx a (e+1)=kx a e+a := by
  rw [kx,kx,mul_add,mul_one,add_assoc]

theorem px_succ {a : O} (ea : (ω:O)^a=a) (e : O) : px a (e+1)=px a e*a := by
  rw [px,kx_succ,opow_add,ea,px]

theorem square {a : O} (ea : (ω:O)^a=a) : a*a=(ω:O)^(a+a) := by
  rw [opow_add,ea]

theorem square_le_px {a : O} (ea : (ω:O)^a=a) {e : O} (e1 : 1≤e) : a*a≤px a e := by
  rw [square ea]
  apply (isNormal_opow one_lt_omega0).monotone
  have h := mul_le_mul_right e1 a
  rw [mul_one] at h
  exact add_le_add_right h a

theorem source_lt_px {a : O} (ea : (ω:O)^a=a) {e : O} (e1 : 1≤e) : a<px a e := by
  have ap := Proofs.N61.epsilon_pos ea
  have one : (1:O)<a := one_lt_omega0.trans (omega_lt_of_epsilon ea)
  have h := (isNormal_mul_right ap).strictMono one
  rw [mul_one] at h
  exact h.trans_le (square_le_px ea e1)

/-- Whatever lies below the source, added to the source, is below the power. -/
theorem tip_lt_px {a : O} (ea : (ω:O)^a=a) {e : O} (e1 : 1≤e) {g : O} (ga : g<a) :
    a+g<px a e := by
  have P : IsPrincipal (·+·) ((ω:O)^(a+a)) := isPrincipal_add_omega0_opow _
  have lt : a<(ω:O)^(a+a) := by
    conv_lhs => rw [← ea]
    exact (isNormal_opow one_lt_omega0).strictMono
      (lt_add_of_pos_right a (Proofs.N61.epsilon_pos ea))
  exact (P lt (ga.trans lt)).trans_le ((square ea).symm.trans_le (square_le_px ea e1))

theorem px_coeff_add_lt {a c s : O} (ea : (ω:O)^a=a) (ca : c<a) {e : O} (sl : s<px a e) :
    px a e*c+s<px a (e+1) := by
  rw [px_succ ea]
  calc px a e*c+s<px a e*c+px a e := (isNormal_add_right _).strictMono sl
    _ = px a e*Order.succ c := by rw [Order.succ_eq_add_one,mul_add,mul_one]
    _ ≤ px a e*a := mul_le_mul_right (Order.succ_le_of_lt ca) _

theorem kx_inside (hR : presents (· ≤ 1) true R) {a e : O} (ea : (ω:O)^a=a) (eA : e<a) :
    kx a e<nextEpsLevel hR a 0 := by
  have nx := (nextEpsLevel_isLeast hR a 0).1
  have en : (ω:O)^(nextEpsLevel hR a 0)=nextEpsLevel hR a 0 := nx.1
  have P : IsPrincipal (·+·) (nextEpsLevel hR a 0) := en ▸ isPrincipal_add_omega0_opow _
  have an : a<nextEpsLevel hR a 0 := nx.2
  have sq : a*a<nextEpsLevel hR a 0 := by
    rw [square ea]
    exact ((isNormal_opow one_lt_omega0).strictMono (P an an)).trans_eq en
  exact P an ((mul_le_mul_right eA.le a).trans_lt sq)

theorem px_inside (hR : presents (· ≤ 1) true R) {a e : O} (ea : (ω:O)^a=a) (eA : e<a) :
    px a e<nextEpsLevel hR a 0 :=
  ((isNormal_opow one_lt_omega0).strictMono (kx_inside hR ea eA)).trans_eq
    (nextEpsLevel_isLeast hR a 0).1.1

theorem self_le_square {a : O} (ea : (ω:O)^a=a) : a≤a*a := by
  have h := mul_le_mul_right (one_lt_omega0.trans (omega_lt_of_epsilon ea)).le a
  rwa [mul_one] at h

theorem tip_lt_square {a g : O} (ea : (ω:O)^a=a) (ga : g<a) : a+g<a*a := by
  have h := tip_lt_px ea (le_refl (1:O)) ga
  rwa [px,kx,mul_one,← square ea] at h

/-- The growth buffer of a coefficient greater than one is free. -/
theorem px_coeff_buffer_iff (hR : presents (· ≤ 1) true R) {a c e : O} (ea : (ω:O)^a=a)
    (hc : 1<c) (ca : c<a) (e1 : 1≤e) (eA : e+1<a) :
    R 1 a (px a e*c+scaleTail c)↔R 1 a (px a e*c) := by
  have base : px a e≤px a e*c := by
    simpa only [mul_one] using mul_le_mul_right hc.le (px a e)
  have lt : a<px a e*c := (source_lt_px ea e1).trans_le base
  refine ⟨fun h=>rowOne_between hR le_rfl lt.le le_self_add h,?_⟩
  intro reach
  apply rowOne_transitive hR le_rfl reach
  have ins : px a e*c<nextEpsLevel hR a 0 :=
    ((mul_le_mul_right ca.le _).trans_eq (px_succ ea e).symm).trans_lt (px_inside hR ea eA)
  have no : (ω:O)^(px a e*c)≠px a e*c := fun h=>
    ins.not_ge ((nextEpsLevel_isLeast hR a 0).2 ⟨h,lt⟩)
  rw [rowOne_iff_nonEpsilonCap hR no]
  have cap := pure_coefficient_actual_cap ea hc ca (le_self_add : a≤kx a e)
    ⟨1+e,show a+a*e=a*(1+e) by rw [mul_add,mul_one]⟩
  exact ⟨le_self_add,cap.ge⟩

/-- A row-one edge at least as long as its own start begins at an epsilon number. -/
theorem eps_of_long_edge (hR : presents (· ≤ 1) true R) {b c : O} (bp : 0<b)
    (h : R 1 b c) (long : b+b≤c) : (ω:O)^b=b := by
  by_contra hX
  have cap := ((rowOne_iff_nonEpsilonCap hR hX).mp h).2
  have lt : nonEpsilonCap b<b+b := by
    unfold nonEpsilonCap
    split
    · rename_i ex
      have sp := ex.choose_spec
      have tp := trailingPower_le sp.1
      have ub : ex.choose<b := by
        rcases lt_or_eq_of_le ((right_le_opow _ one_lt_omega0).trans_eq sp.2.symm) with h|h
        · exact h
        · have e2 := sp.2
          rw [h] at e2
          exact (hX e2.symm).elim
      exact (isNormal_add_right b).strictMono (tp.trans_lt ub)
    · exact lt_add_of_pos_right b bp
  exact (lt_irrefl _) (lt.trans_le (long.trans cap))

private theorem mul_power {a : O} (ea : (ω:O)^a=a) (r : O) : a*(ω:O)^r=(ω:O)^(a+r) := by
  rw [opow_add,ea]

private theorem kx_step {a : O} (ea : (ω:O)^a=a) (s r : O) :
    kx a (s+(ω:O)^r)=kx a s+(ω:O)^(a+r) := by
  rw [kx,kx,mul_add,mul_power ea,add_assoc]

/-- Finite markers that force every additive copy to transport `a^(1+e)`. The
last power of ω in `e` also gives the exact outgoing edge of the power. -/
theorem power_trace (hR : presents (· ≤ 1) true R) {a e : O} (ea : (ω:O)^a=a) (eA : e<a) :
    ∃ S : Finset O,a∈S ∧ px a e∈S ∧ (∀ x∈S,x≤px a e+(a+powerTail e)) ∧
      (0<e → R 1 (px a e) (px a e+(a+powerTail e))) ∧
      ∀ f : O → O,AddCopy R 1 S f → (∀ x∈S,x<a → f x=x) →
        (ω:O)^f a=f a → e<f a → px (f a) e≤f (px a e) := by
  classical
  obtain ⟨steps,es⟩ := GrowthSteps.represents e
  subst e
  induction steps with
  | nil =>
    have z : px a GrowthSteps.nil.value=a := by
      simp only [GrowthSteps.value,px,kx,mul_zero,add_zero,ea]
    refine ⟨{a},by simp,by simp [z],?_,?_,?_⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx,z]
      exact le_self_add
    · intro h
      exact (lt_irrefl _ (by simpa only [GrowthSteps.value] using h)).elim
    · intro f _ _ de _
      rw [z]
      simp only [GrowthSteps.value,px,kx,mul_zero,add_zero,de]
      exact le_rfl
  | snoc steps r ih =>
    let s := steps.value
    let t := s+(ω:O)^r
    change t<a at eA
    have st : s<t := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    have rt : r≤t := (right_le_opow _ one_lt_omega0).trans le_add_self
    have ra : r<a := rt.trans_lt eA
    have sa : s<a := st.trans eA
    obtain ⟨S,aS,vS,old,_,force⟩ := ih sa
    let V := px a s
    let U := px a t
    change V∈S at vS
    have form : kx a t=kx a s+(ω:O)^(a+r) := kx_step ea s r
    have kst : kx a s<kx a t := by
      rw [form]
      exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    have VU : V<U := (isNormal_opow one_lt_omega0).strictMono kst
    have aV : a≤V := source_le_px ea s
    have pt : powerTail t=r := powerTail_snoc s r
    have oldU (x : O) (hx : x∈S) : x<U := by
      have P : IsPrincipal (·+·) U := isPrincipal_add_omega0_opow _
      exact (old x hx).trans_lt
        (P VU (P (aV.trans_lt VU) (((powerTail_le s).trans_lt sa).trans_le aV |>.trans VU)))
    have ins : (ω:O)^(kx a s+(ω:O)^(a+r))<nextEpsLevel hR a 0 := by
      rw [← form]
      exact px_inside hR ea eA
    have cap := rowOne_growth_endpoint hR ea (le_self_add : a≤kx a s) ins
    have edge : R 1 U (U+(a+r)) := by
      have h : R 1 ((ω:O)^(kx a s+(ω:O)^(a+r))) ((ω:O)^(kx a s+(ω:O)^(a+r))+(a+r)) :=
        (cap.2 _ le_self_add).mpr le_rfl
      rw [← form] at h
      exact h
    let T := insert r (insert (a+r) (insert U (insert (U+(a+r)) S)))
    have inc : S⊆T := fun x hx=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
    have rT : r∈T := by simp [T]
    have arT : a+r∈T := by simp [T]
    have uT : U∈T := by simp [T]
    have uarT : U+(a+r)∈T := by simp [T]
    refine ⟨T,inc aS,uT,?_,?_,?_⟩
    · intro x xt
      change x≤U+(a+powerTail t)
      rw [pt]
      simp only [T,Finset.mem_insert] at xt
      rcases xt with rfl|rfl|rfl|rfl|hs
      · exact le_add_self.trans le_add_self
      · exact le_add_self
      · exact le_self_add
      · exact le_rfl
      · exact (oldU _ hs).le.trans le_self_add
    · intro _
      change R 1 U (U+(a+powerTail t))
      rw [pt]
      exact edge
    · intro f copy keep de td
      let d := f a
      change (ω:O)^d=d at de
      have Lo : px d s≤f V :=
        force f (copy.restrict inc) (fun x hx xa=>keep x (inc hx) xa) de (st.trans td)
      have rfix := keep r rT ra
      have eAR : d+r=f (a+r) := by
        simpa only [rfix] using copy.add a (inc aS) r rT (a+r) arT rfl
      have Eq : f U+(d+r)=f (U+(a+r)) := by
        have h := copy.add U uT (a+r) arT (U+(a+r)) uarT rfl
        rw [← eAR] at h
        exact h
      have formD : kx d t=kx d s+(ω:O)^(d+r) := kx_step de s r
      have insD : (ω:O)^(kx d s+(ω:O)^(d+r))<nextEpsLevel hR d 0 := by
        rw [← formD]
        exact px_inside hR de td
      have H := rowOne_growth_forces_lower_bound hR de (le_self_add : d≤kx d s)
        ((Proofs.N61.epsilon_pos de).trans_le le_self_add) insD
        (Lo.trans_lt (copy.mono (inc vS) uT VU)) Eq.le
        (copy.row 1 le_rfl U uT (U+(a+r)) uarT edge)
      change px d t≤f U
      rw [px,formD]
      exact H

/-- `coefficient_term_schema` with a floor on the source. -/
theorem coefficient_term_floor (B : O → O) (H : O → BandTerm) (floor : O)
    (head : ∀ {a e : O},(ω:O)^a=a → floor<a → e<a →
      (H e).Valid a ∧ a≤(H e).val a ∧ (ω:O)^((H e).val a)=B a*ω^e)
    (big : ∀ {a : O},(ω:O)^a=a → floor<a → a<B a)
    (V : O → O → O)
    (small : ∀ {a r : O},(ω:O)^a=a → floor<a → r<a → V a r<B a)
    (lower : ∃ U : O → BandTerm,∀ {a r : O},(ω:O)^a=a → floor<a → r<a →
      (U r).Valid a ∧ (U r).val a=V a r) :
    ∀ c : O,0<c →
      ∃ T : O → BandTerm,(∀ r,(T r).IsNew) ∧
        ∀ {a r : O},(ω:O)^a=a → c<a → floor<a → r<a →
          (T r).Valid a ∧ (T r).val a=B a*c+V a r := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro cp
    let e := log ω c
    let b := (ω:O)^e
    let q := c%b
    have qLt : q<c := mod_opow_log_lt_self _ cp.ne'
    have qb : q<b := Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt c one_lt_omega0)
    have np : 0<n := by
      have hp := div_opow_log_pos ω cp.ne'
      rw [hn] at hp
      exact_mod_cast hp
    have eq : b*(n:O)+q=c := by rw [← hn]; exact Ordinal.div_add_mod _ _
    obtain ⟨U,hU⟩ : ∃ U : O → BandTerm,∀ {a r : O},(ω:O)^a=a → c<a → floor<a → r<a →
          (U r).Valid a ∧ (U r).val a=B a*q+V a r := by
      by_cases qz : q=0
      · obtain ⟨U,hU⟩ := lower
        refine ⟨U,fun ea _ fa ra=>?_⟩
        simpa only [qz,mul_zero,zero_add] using hU ea fa ra
      · obtain ⟨U,_,hU⟩ := ih q qLt (pos_of_ne_zero qz)
        exact ⟨U,fun ea ca fa ra=>hU ea (qLt.trans ca) fa ra⟩
    let P := H e
    let T r := BandTerm.node P n (U r)
    refine ⟨T,fun _=>trivial,?_⟩
    intro a r ea ca fa ra
    have eA : e<a := (log_le_self _ _).trans_lt ca
    obtain ⟨pV,Plo,ex⟩ := head ea fa eA
    obtain ⟨uV,uE⟩ := hU ea ca fa ra
    have val : (T r).val a=B a*c+V a r := by
      change ω^(P.val a)*(n:O)+(U r).val a=_
      rw [ex,uE,mul_assoc,← add_assoc,← mul_add,eq]
    have Ulim : (U r).val a<(ω:O)^(P.val a) := by
      rw [uE,ex]
      calc B a*q+V a r<B a*q+B a :=
          (isNormal_add_right _).strictMono (small ea fa ra)
        _ = B a*Order.succ q := by rw [Order.succ_eq_add_one,mul_add,mul_one]
        _ ≤ B a*b := mul_le_mul_right (Order.succ_le_of_lt qb) _
    have base : B a≤B a*c := by
      simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (B a)
    have large : a<(T r).val a := by
      rw [val]
      exact (big ea fa).trans_le (base.trans le_self_add)
    exact ⟨⟨pV,uV,Plo,np,Ulim,large⟩,val⟩

theorem one_add_lt {a e : O} (ea : (ω:O)^a=a) (eA : e<a) : 1+e<a :=
  (ea ▸ isPrincipal_add_omega0_opow a : IsPrincipal (·+·) a)
    (one_lt_omega0.trans (omega_lt_of_epsilon ea)) eA

/-- The coefficient term above `a^(1+e)`. -/
theorem px_coefficient_term (e : O) (e1 : 1≤e) (fl : O)
    (ef : ∀ {a : O},(ω:O)^a=a → fl<a → e<a) (V : O → O → O)
    (small : ∀ {a r : O},(ω:O)^a=a → fl<a → r<a → V a r<px a e)
    (lower : ∃ U : O → BandTerm,∀ {a r : O},(ω:O)^a=a → fl<a → r<a →
      (U r).Valid a ∧ (U r).val a=V a r) :
    ∀ c : O,0<c →
      ∃ T : O → BandTerm,(∀ r,(T r).IsNew) ∧
        ∀ {a r : O},(ω:O)^a=a → c<a → fl<a → r<a →
          (T r).Valid a ∧ (T r).val a=px a e*c+V a r := by
  obtain ⟨H,_,hH⟩ := internal_mul_tail_term (1+e) (zero_lt_one.trans_le le_self_add)
  refine coefficient_term_floor (fun a=>px a e) H fl ?_ (fun ea _=>source_lt_px ea e1)
    V small lower
  intro a x ea fa xa
  obtain ⟨v,eq⟩ := hH ea (one_add_lt ea (ef ea fa)) xa
  have val : (H x).val a=kx a e+x := by rw [eq,kx,mul_add,mul_one]
  refine ⟨v,?_,?_⟩
  · rw [val]
    exact le_self_add.trans le_self_add
  · rw [val,opow_add,px]

/-- The scale `a^(1+e)`, for `1 ≤ e`, above any floor that bounds `e` at epsilon numbers. -/
noncomputable def powScale (hR : presents (· ≤ 1) true R) (e : O) (e1 : 1≤e) (fl : O)
    (hf : ∀ {a : O},(ω:O)^a=a → fl<a → e<a) : PowerScale R hR where
  k := fun a=>kx a e
  floor := fl
  tip := fun a=>a+powerTail e
  lower := fun _ _=>le_self_add
  inside := fun ea fa=>kx_inside hR ea (hf ea fa)
  above := fun ea _=>source_lt_px ea e1
  trace := by
    classical
    intro a ea fa
    obtain ⟨S,aS,pS,cap,edge,force⟩ := power_trace hR ea (hf ea fa)
    refine ⟨insert (px a e+a) S,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hs
      · exact add_le_add_right le_self_add _
      · exact cap x hs
    · intro F f aF inc copy keep fp fe reach
      have incS : S⊆F := fun x hx=>inc (Finset.mem_insert_of_mem hx)
      have paF : px a e+a∈F := inc (Finset.mem_insert_self _ _)
      have pF : px a e∈F := incS pS
      have short : R 1 a (px a e+a) := rowOne_between hR le_rfl
        ((source_le_px ea e).trans le_self_add) (add_le_add_right le_self_add _) reach
      have img := copy.row 1 le_rfl a aF _ paF short
      rw [← copy.add _ pF _ aF _ paF rfl] at img
      have lt : f a<f (px a e) := copy.mono aF pF (source_lt_px ea e1)
      have ee := eps_of_long_edge hR fp img (add_le_add_left lt.le _)
      exact ⟨ee,force f (copy.restrict incS) (fun x hx xa=>keep x (incS hx) xa) ee (hf ee fe)⟩
  coeffTerm := fun fl' V le small lower=>
    px_coefficient_term e e1 fl' (fun ea fa=>hf ea (le.trans_lt fa)) V small lower

theorem powScale_P (hR : presents (· ≤ 1) true R) (e : O) (e1 : 1≤e) (fl : O)
    (hf : ∀ {a : O},(ω:O)^a=a → fl<a → e<a) (a : O) : (powScale hR e e1 fl hf).P a=px a e := rfl

/-- A multiple of the source is protected below every power. -/
theorem PTail.source (hR : presents (· ≤ 1) true R) (u : O) {e : O} (e1 : 1≤e) :
    PTail R (fun a=>px a e) u (fun a=>a*u) := by
  have lt {a r : O} (ea : (ω:O)^a=a) (ua : u<a) (ra : r<a) : a*u+r<px a e := by
    have h := source_tail_lt_nestedPower ea ua ra 0
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    exact (h.trans_eq sq).trans_le (square_le_px ea e1)
  refine ⟨fun ea ua ra=>lt ea ua ra,?_,?_⟩
  · by_cases uz : u=0
    · subst u
      exact ⟨BandTerm.old,fun _ _ ra=>⟨ra,by simp [BandTerm.val]⟩⟩
    · obtain ⟨T,_,h⟩ := internal_mul_tail_term u (pos_of_ne_zero uz)
      exact ⟨T,h⟩
  · intro a ea ua
    obtain ⟨S,mem,cap,force⟩ := nested_source_trace hR ea ua
    exact ⟨S,mem,fun x hx=>(cap x hx).trans_lt (lt ea ua ((scaleTail_le u).trans_lt ua)),
      fun f cp fix ef uf=>force f cp fix ef uf⟩

/-- One more power with an ordinal coefficient, above a protected tail. -/
theorem PTail.grow (hR : presents (· ≤ 1) true R) {e : O} (e1 : 1≤e) {floor : O} {V : O → O}
    (P : PTail R (fun a=>px a e) floor V) (ef : ∀ {a : O},(ω:O)^a=a → floor<a → e<a)
    {c : O} (cp : 0<c) :
    PTail R (fun a=>px a (e+1)) (max c floor) (fun a=>px a e*c+V a) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro a r ea fa ra
    rw [add_assoc]
    exact px_coeff_add_lt ea ((le_max_left c floor).trans_lt fa)
      (P.small ea ((le_max_right c floor).trans_lt fa) ra)
  · obtain ⟨T,_,valid⟩ :=
      px_coefficient_term e e1 floor ef (fun a r=>V a+r) P.small P.term c cp
    exact ⟨T,fun ea fa ra=>by
      simpa only [add_assoc] using valid ea ((le_max_left c floor).trans_lt fa)
        ((le_max_right c floor).trans_lt fa) ra⟩
  · intro a ea fa
    have ca := (le_max_left c floor).trans_lt fa
    have fla := (le_max_right c floor).trans_lt fa
    have eA := ef ea fla
    obtain ⟨S,_,_,mem,cap,_,forceS⟩ := finite_protected_pure_scale_trace hR ea
      (le_self_add : a≤kx a e) (kx_inside hR ea eA) c cp ca
    obtain ⟨T,tm,tc,forceT⟩ := P.trace ea fla
    obtain ⟨Q,_,_,qc,_,forceQ⟩ := power_trace hR ea eA
    let b := px a e
    let v := b*c+V a
    let U := insert v ((S∪T)∪Q)
    have mem' : b*c∈S := mem
    have incS : S⊆U := fun _ hx=>Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have incT : T⊆U := fun _ hx=>Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have incQ : Q⊆U := fun _ hx=>Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
    have step : b<px a (e+1) := by
      have h := px_coeff_add_lt ea (one_lt_omega0.trans (omega_lt_of_epsilon ea)) (px_pos a e)
        (s:=0)
      simpa only [mul_one,add_zero] using h
    refine ⟨U,by simp [U,v,b],?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · have sm := P.small ea fla (r:=0) (Proofs.N61.epsilon_pos ea)
        rw [add_zero] at sm
        exact px_coeff_add_lt ea ca sm
      · rcases Finset.mem_union.mp hx with hx|hq
        · rcases Finset.mem_union.mp hx with hs|ht
          · exact (cap _ hs).trans_lt (px_coeff_add_lt ea ca
              (((scaleTail_le c).trans_lt ca).trans (source_lt_px ea e1)))
          · exact (tc _ ht).trans step
        · have h := px_coeff_add_lt ea (one_lt_omega0.trans (omega_lt_of_epsilon ea))
            (tip_lt_px ea e1 ((powerTail_le e).trans_lt eA))
          rw [mul_one] at h
          exact (qc _ hq).trans_lt h
    · intro f copy fix ee ff
      have cf := (le_max_left c floor).trans_lt ff
      have flf := (le_max_right c floor).trans_lt ff
      have power := forceQ f (copy.restrict incQ) (fun x hx=>fix x (incQ hx)) ee
        (ef ee flf)
      have wBound := forceS f (copy.restrict incS) (fun x hx=>fix x (incS hx)) ee cf
        (kx (f a) e) le_self_add (kx_inside hR ee (ef ee flf)) power
      have low := forceT f (copy.restrict incT) (fun x hx=>fix x (incT hx)) ee flf
      have sum := copy.add _ (incS mem') _ (incT tm) v (by simp [U]) (show b*c+V a=v from rfl)
      exact (add_le_add wBound low).trans_eq sum

#print axioms power_trace
#print axioms powScale
#print axioms PTail.source
#print axioms PTail.grow
end LogicUnity.CrossRepo.TransfinitePowers

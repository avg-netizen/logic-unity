import LogicUnity.CrossRepo.ClosedTypesHowardCarry

/-! The powers `a^(a+k)` of an epsilon source, `k : ℕ`, as scales
(draft `tracks/A-reflection-algebra/notes/drafts/I1-LEVEL-REACH-draft.md`).

`Pn k a = ω^(kn k a)` with `kn k a = ks a + a·k`, so `Pn 0 = sp` (`a^a`) and
`Pn (k+1) a = Pn k a · a`. The exponent of `Pn (k+1) a` is one growth step
`kn k a + ω^a` over `kn k a`, so `Pn (k+1) a` has the exact row-one cap `Pn (k+1) a + a`
(`rowOne_growth_endpoint`), and an additive copy preserving that edge transports the
power (`rowOne_growth_forces_lower_bound`). Starting from `sp_trace` this gives markers
for every `Pn k` (`Pn_trace`). With a band term for `kn k a + e` (`kn_head`), `Pn k` is a
`PowerScale` (`nScale`). -/
namespace LogicUnity.CrossRepo.LevelReachScale

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo LogicUnity.CrossRepo.ScaleReflection
open LogicUnity.CrossRepo.TransfinitePowers LogicUnity.CrossRepo.ClosedTypesHowardScale
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- The exponent of `a^(a+k)`. -/
noncomputable def kn (k : ℕ) (a : O) : O := ks a+a*(k:O)

/-- `a^(a+k)` for an epsilon number `a`. -/
noncomputable def Pn (k : ℕ) (a : O) : O := (ω:O)^(kn k a)

/-- The free tail of the bare power `Pn k a`. -/
noncomputable def tc (k : ℕ) : O := if k=0 then 2 else 1

noncomputable def tip (k : ℕ) (a : O) : O := a*tc k

theorem kn_zero (a : O) : kn 0 a=ks a := by simp [kn]

theorem Pn_zero (a : O) : Pn 0 a=sp a := by rw [Pn,kn_zero]; rfl

theorem kn_succ (k : ℕ) (a : O) : kn (k+1) a=kn k a+a := by
  rw [kn,kn,Nat.cast_succ,mul_add,mul_one,add_assoc]

theorem Pn_succ {a : O} (ea : (ω:O)^a=a) (k : ℕ) : Pn (k+1) a=Pn k a*a := by
  rw [Pn,kn_succ,opow_add,ea]; rfl

theorem Pn_growth {a : O} (ea : (ω:O)^a=a) (k : ℕ) :
    Pn (k+1) a=(ω:O)^(kn k a+(ω:O)^a) := by
  rw [ea,Pn,kn_succ]

theorem Pn_eq {a : O} (ea : (ω:O)^a=a) (k : ℕ) : Pn k a=a^(a+(k:O)) := by
  rw [Pn,kn,ks_eq ea]
  conv_rhs => rw [← ea]
  rw [← opow_mul,mul_add,ea]

theorem tip_zero (a : O) : tip 0 a=a+a := by
  rw [tip,tc,if_pos rfl,show (2:O)=1+1 by norm_num,mul_add,mul_one]

theorem tip_succ (k : ℕ) (a : O) : tip (k+1) a=a := by
  rw [tip,tc,if_neg (Nat.succ_ne_zero k),mul_one]

theorem tip_le (k : ℕ) (a : O) : tip k a≤a+a := by
  cases k with
  | zero => rw [tip_zero]
  | succ k => rw [tip_succ]; exact le_self_add

theorem a_le_kn {a : O} (ea : (ω:O)^a=a) (k : ℕ) : a≤kn k a :=
  (a_lt_ks ea).le.trans le_self_add

theorem a_dvd_kn {a : O} (ea : (ω:O)^a=a) (k : ℕ) : a∣kn k a :=
  ⟨a+(k:O),by rw [kn,ks_eq ea,mul_add]⟩

theorem nat_lt_eps {a : O} (ea : (ω:O)^a=a) (k : ℕ) : (k:O)<a :=
  (natCast_lt_omega0 k).trans (omega_lt_of_epsilon ea)

theorem kn_inside (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω:O)^a=a) (k : ℕ) :
    kn k a<nextEpsLevel hR a 0 := by
  have nx := (nextEpsLevel_isLeast hR a 0).1
  have en : (ω:O)^(nextEpsLevel hR a 0)=nextEpsLevel hR a 0 := nx.1
  have P : IsPrincipal (·+·) (nextEpsLevel hR a 0) := en ▸ isPrincipal_add_omega0_opow _
  have k1 := ks_inside hR ea
  have k2 : a*(k:O)≤ks a := by
    rw [ks_eq ea]; exact mul_le_mul_right (nat_lt_eps ea k).le a
  exact P k1 (k2.trans_lt k1)

theorem Pn_inside (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω:O)^a=a) (k : ℕ) :
    Pn k a<nextEpsLevel hR a 0 :=
  ((isNormal_opow one_lt_omega0).strictMono (kn_inside hR ea k)).trans_eq
    (nextEpsLevel_isLeast hR a 0).1.1

theorem Pn_pos (k : ℕ) (a : O) : 0<Pn k a := opow_pos _ omega0_pos

theorem sp_le_Pn (k : ℕ) (a : O) : sp a≤Pn k a :=
  (isNormal_opow one_lt_omega0).monotone (le_self_add : ks a≤kn k a)

theorem Pn_mono (a : O) {k k' : ℕ} (h : k≤k') : Pn k a≤Pn k' a := by
  apply (isNormal_opow one_lt_omega0).monotone
  exact add_le_add_right (mul_le_mul_right (by exact_mod_cast h) a) _

theorem source_lt_Pn {a : O} (ea : (ω:O)^a=a) (k : ℕ) : a<Pn k a :=
  (source_lt_sp ea).trans_le (sp_le_Pn k a)

theorem two_lt_sp {a : O} (ea : (ω:O)^a=a) : a+a<sp a := by
  have P : IsPrincipal (·+·) (sp a) := isPrincipal_add_omega0_opow _
  exact P (source_lt_sp ea) (source_lt_sp ea)

theorem two_lt_Pn {a : O} (ea : (ω:O)^a=a) (k : ℕ) : a+a<Pn k a :=
  (two_lt_sp ea).trans_le (sp_le_Pn k a)

/-- `Pn k a·c < Pn (k+1) a` for `c < a`. -/
theorem Pn_mul_lt_succ {a c : O} (ea : (ω:O)^a=a) (ca : c<a) (k : ℕ) :
    Pn k a*c<Pn (k+1) a := by
  rw [Pn_succ ea]; exact (isNormal_mul_right (Pn_pos k a)).strictMono ca

/-- Everything of the form `Pn k a·c + s` with `c, s < a`... stays below `Pn (k+1) a`. -/
theorem Pn_mul_add_lt_succ {a c s : O} (ea : (ω:O)^a=a) (ca : c<a) (k : ℕ) (sl : s<Pn k a) :
    Pn k a*c+s<Pn (k+1) a := by
  rw [Pn_succ ea]
  calc Pn k a*c+s<Pn k a*c+Pn k a := (isNormal_add_right _).strictMono sl
    _ = Pn k a*Order.succ c := by rw [Order.succ_eq_add_one,mul_add,mul_one]
    _ ≤ Pn k a*a := mul_le_mul_right (Order.succ_le_of_lt ca) _

theorem Pn_tip_lt_succ {a : O} (ea : (ω:O)^a=a) (k : ℕ) : Pn k a+tip k a<Pn (k+1) a := by
  have h := Pn_mul_add_lt_succ ea (one_lt_omega0.trans (omega_lt_of_epsilon ea)) k
    ((tip_le k a).trans_lt (two_lt_Pn ea k))
  rwa [mul_one] at h

theorem sp_tip_le {a : O} (ea : (ω:O)^a=a) (k : ℕ) : sp a+(a+a)≤Pn k a+tip k a := by
  cases k with
  | zero => rw [Pn_zero,tip_zero]
  | succ k =>
    have h := Pn_tip_lt_succ ea 0
    rw [Pn_zero,tip_zero] at h
    exact h.le.trans ((Pn_mono a (by omega : 1≤k+1)).trans le_self_add)

/-- **Markers for every power `a^(a+k)`.** -/
theorem Pn_trace (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω:O)^a=a) :
    ∀ k : ℕ,∃ M : Finset O,a∈M ∧ Pn k a∈M ∧ (∀ x∈M,x≤Pn k a+tip k a) ∧
      R 1 (Pn k a) (Pn k a+tip k a) ∧
      ∀ (S : Finset O) (f : O → O),M⊆S → AddCopy R 1 S f → 0<f a →
        R 1 a (sp a+(a+a)) → (ω:O)^f a=f a ∧ Pn k (f a)≤f (Pn k a) := by
  classical
  intro k
  induction k with
  | zero =>
    obtain ⟨M,cap,force⟩ := sp_trace hR ea
    refine ⟨insert a (insert (sp a) M),by simp,by simp [Pn_zero],?_,?_,?_⟩
    · intro x hx
      rw [Pn_zero,tip_zero]
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · exact (source_lt_sp ea).le.trans le_self_add
      · exact le_self_add
      · exact cap x hx
    · rw [Pn_zero,tip_zero]; exact sp_edge hR ea
    · intro S f inc copy fp reach
      have aS : a∈S := inc (by simp)
      have MS : M⊆S := fun x hx=>inc (by simp [hx])
      obtain ⟨ee,le⟩ := force S f aS MS copy fp reach
      exact ⟨ee,by rw [Pn_zero,Pn_zero]; exact le⟩
  | succ k ih =>
    obtain ⟨M,aM,pM,cap,_,force⟩ := ih
    let U := Pn (k+1) a
    have ins : (ω:O)^(kn k a+(ω:O)^a)<nextEpsLevel hR a 0 := by
      rw [← Pn_growth ea]; exact Pn_inside hR ea (k+1)
    have capU := rowOne_growth_endpoint hR ea (a_le_kn ea k) ins
    have edge : R 1 U (U+a) := by
      have h := (capU.2 _ le_self_add).mpr le_rfl
      rw [← Pn_growth ea] at h
      exact h
    have VU : Pn k a<U := by
      have h := Pn_tip_lt_succ ea k
      exact (le_self_add.trans_lt h)
    have oldU (x : O) (hx : x∈M) : x≤U+a :=
      ((cap x hx).trans (Pn_tip_lt_succ ea k).le).trans le_self_add
    refine ⟨insert U (insert (U+a) M),by simp [aM],by simp [U],?_,?_,?_⟩
    · intro x hx
      rw [tip_succ]
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · exact le_self_add
      · exact le_rfl
      · exact oldU x hx
    · rw [tip_succ]; exact edge
    · intro S f inc copy fp reach
      have uS : U∈S := inc (by simp)
      have uaS : U+a∈S := inc (by simp)
      have aS : a∈S := inc (by simp [aM])
      have pS : Pn k a∈S := inc (by simp [pM])
      have MS : M⊆S := fun x hx=>inc (by simp [hx])
      obtain ⟨ee,lo⟩ := force S f MS copy fp reach
      refine ⟨ee,?_⟩
      let d := f a
      have eq : f U+d=f (U+a) := copy.add U uS a aS (U+a) uaS rfl
      have img := copy.row 1 le_rfl U uS (U+a) uaS edge
      have insD : (ω:O)^(kn k d+(ω:O)^d)<nextEpsLevel hR d 0 := by
        rw [← Pn_growth ee]; exact Pn_inside hR ee (k+1)
      have low : (ω:O)^(kn k d)<f U := lo.trans_lt (copy.mono pS uS VU)
      have H := rowOne_growth_forces_lower_bound hR ee (a_le_kn ee k)
        (Proofs.N61.epsilon_pos ee) insD low eq.le img
      rw [← Pn_growth ee] at H
      exact H

/-- A band term for `kn k a + e`. -/
theorem kn_head (k : ℕ) : ∃ H : O → BandTerm,∀ {a e : O},(ω:O)^a=a → e<a →
    (H e).Valid a ∧ a≤(H e).val a ∧ (ω:O)^((H e).val a)=Pn k a*(ω:O)^e := by
  cases k with
  | zero =>
    refine ⟨ksTerm,fun {a e} ea eA=>?_⟩
    obtain ⟨v,eq⟩ := ksTerm_spec ea eA
    refine ⟨v,?_,?_⟩
    · rw [eq]; exact (a_lt_ks ea).le.trans le_self_add
    · rw [eq,opow_add,Pn_zero]; rfl
  | succ j =>
    obtain ⟨T,_,hT⟩ := internal_mul_tail_term (((j+1 : ℕ) : O))
      (by exact_mod_cast Nat.succ_pos j)
    let inner : BandTerm := .node .root 2 (.old 0)
    refine ⟨fun e=>.node inner 1 (T e),fun {a e} ea eA=>?_⟩
    have ap := Proofs.N61.epsilon_pos ea
    obtain ⟨tv,te⟩ := hT ea (nat_lt_eps ea (j+1)) eA
    have two : (ω:O)^a*((2:ℕ):O)+0=a+a := by
      rw [ea,add_zero,Nat.cast_ofNat,show (2:O)=1+1 by norm_num,mul_add,mul_one]
    have iv' : inner.val a=a+a := by simpa only [inner,BandTerm.val] using two
    have aa : a<a+a := lt_add_of_pos_right a ap
    have iv : inner.Valid a := by
      refine ⟨trivial,ap,le_rfl,by norm_num,?_,?_⟩
      · simpa only [BandTerm.val] using opow_pos a omega0_pos
      · rw [iv']; exact aa
    have val : (BandTerm.node inner 1 (T e)).val a=kn (j+1) a+e := by
      change (ω:O)^(inner.val a)*((1:ℕ):O)+(T e).val a=_
      rw [iv',te,Nat.cast_one,mul_one,kn,add_assoc]; rfl
    have lowlt : (T e).val a<(ω:O)^(inner.val a) := by
      rw [te,iv',← square ea]
      have P : IsPrincipal (·+·) (a*a) := by rw [square ea]; exact isPrincipal_add_omega0_opow _
      have m : a*(((j+1:ℕ)):O)<a*a :=
        (isNormal_mul_right ap).strictMono (nat_lt_eps ea (j+1))
      exact P m (eA.trans_le (self_le_square ea))
    have big : a<kn (j+1) a+e :=
      ((a_lt_ks ea).trans_le le_self_add).trans_le le_self_add
    refine ⟨⟨iv,tv,?_,Nat.one_pos,lowlt,?_⟩,?_,?_⟩
    · rw [iv']; exact le_self_add
    · rw [val]; exact big
    · rw [val]; exact big.le
    · rw [val,opow_add]; rfl

/-- The coefficient term above `Pn k a`. -/
theorem Pn_coefficient_term (k : ℕ) (fl : O) (V : O → O → O)
    (small : ∀ {a r : O},(ω:O)^a=a → fl<a → r<a → V a r<Pn k a)
    (lower : ∃ U : O → BandTerm,∀ {a r : O},(ω:O)^a=a → fl<a → r<a →
      (U r).Valid a ∧ (U r).val a=V a r) :
    ∀ c : O,0<c →
      ∃ T : O → BandTerm,(∀ r,(T r).IsNew) ∧
        ∀ {a r : O},(ω:O)^a=a → c<a → fl<a → r<a →
          (T r).Valid a ∧ (T r).val a=Pn k a*c+V a r := by
  obtain ⟨H,hH⟩ := kn_head k
  exact coefficient_term_floor (Pn k) H fl (fun ea _ eA=>hH ea eA)
    (fun ea _=>source_lt_Pn ea k) V small lower

/-- The scale `a^(a+k)`. -/
noncomputable def nScale (hR : presents (· ≤ 1) true R) (k : ℕ) (fl : O) : PowerScale R hR where
  k := kn k
  floor := fl
  tip := tip k
  lower := fun ea _=>a_le_kn ea k
  inside := fun ea _=>kn_inside hR ea k
  above := fun ea _=>source_lt_Pn ea k
  trace := by
    intro a ea _
    obtain ⟨M,_,_,cap,_,force⟩ := Pn_trace hR ea k
    refine ⟨M,cap,fun S f _ inc copy _ fp _ reach=>?_⟩
    have r2 := rowOne_between hR le_rfl ((source_lt_sp ea).le.trans le_self_add)
      (sp_tip_le ea k) reach
    exact force S f inc copy fp r2
  coeffTerm := fun fl' V _ small lower=>Pn_coefficient_term k fl' V small lower

theorem nScale_P (hR : presents (· ≤ 1) true R) (k : ℕ) (fl a : O) :
    (nScale hR k fl).P a=Pn k a := rfl

/-- The growth buffer of a coefficient greater than one above `Pn k a` is free. -/
theorem Pn_coeff_buffer_iff (hR : presents (· ≤ 1) true R) {a c : O} (ea : (ω:O)^a=a)
    (k : ℕ) (hc : 1<c) (ca : c<a) :
    R 1 a (Pn k a*c+scaleTail c)↔R 1 a (Pn k a*c) := by
  have base : Pn k a≤Pn k a*c := by
    simpa only [mul_one] using mul_le_mul_right hc.le (Pn k a)
  have lt : a<Pn k a*c := (source_lt_Pn ea k).trans_le base
  refine ⟨fun h=>rowOne_between hR le_rfl lt.le le_self_add h,?_⟩
  intro reach
  apply rowOne_transitive hR le_rfl reach
  have nx := (nextEpsLevel_isLeast hR a 0).1
  have en : (ω:O)^(nextEpsLevel hR a 0)=nextEpsLevel hR a 0 := nx.1
  have P : IsPrincipal (·*·) (nextEpsLevel hR a 0) := by
    have := isPrincipal_mul_omega0_opow_opow (nextEpsLevel hR a 0)
    rwa [en,en] at this
  have ins : Pn k a*c<nextEpsLevel hR a 0 :=
    P (Pn_inside hR ea k) (ca.trans nx.2)
  have no : (ω:O)^(Pn k a*c)≠Pn k a*c := fun h=>
    ins.not_ge ((nextEpsLevel_isLeast hR a 0).2 ⟨h,lt⟩)
  rw [rowOne_iff_nonEpsilonCap hR no]
  have cap := pure_coefficient_actual_cap ea hc ca (a_le_kn ea k) (a_dvd_kn ea k)
  exact ⟨le_self_add,cap.ge⟩

theorem Pn_edge (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω:O)^a=a) (k : ℕ) :
    R 1 (Pn k a) (Pn k a+tip k a) := by
  obtain ⟨_,_,_,_,e,_⟩ := Pn_trace hR ea k
  exact e

end LogicUnity.CrossRepo.LevelReachScale

#print axioms LogicUnity.CrossRepo.LevelReachScale.Pn_trace
#print axioms LogicUnity.CrossRepo.LevelReachScale.nScale
#print axioms LogicUnity.CrossRepo.LevelReachScale.Pn_coeff_buffer_iff

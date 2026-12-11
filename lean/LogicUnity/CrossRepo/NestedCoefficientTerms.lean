import LogicUnity.CrossRepo.NestedPowerCaps

/-! Hereditary band terms for ordinal coefficients at any finite
power, above a separately certified smaller relative tail. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem nestedPower_pos_of_epsilon {a : O} (ea : (ω : O)^a=a) (d : ℕ) :
    0 < nestedPower a d := opow_pos _ (epsilon_pos ea)

theorem nestedPower_coeff_add_lt_next {a c s : O} (ea : (ω : O)^a=a)
    (ca : c<a) (d : ℕ) (sl : s<nestedPower a d) :
    nestedPower a d*c+s < nestedPower a (d+1) := by
  rw [←nestedPower_step]
  calc nestedPower a d*c+s < nestedPower a d*c+nestedPower a d :=
      (isNormal_add_right _).strictMono sl
    _ = nestedPower a d*Order.succ c := by rw [Order.succ_eq_add_one,mul_add,mul_one]
    _ ≤ nestedPower a d*a := mul_le_mul_right (Order.succ_le_of_lt ca) _

theorem nested_exponent_term (d : ℕ) {a e : O} (ea : (ω : O)^a=a) (eA : e<a) :
    (BandTerm.node .root (d+2) (.old e)).Valid a ∧
      (BandTerm.node .root (d+2) (.old e)).val a=nestedExponent a d+e := by
  have ap := epsilon_pos ea
  have ad : a<nestedExponent a d := by
    simpa only [nestedExponent,mul_one] using (isNormal_mul_right ap).strictMono
      (show (1:O)<((d+2:ℕ):O) by exact_mod_cast (show 1<d+2 by omega))
  have E : (BandTerm.node .root (d+2) (.old e)).val a=nestedExponent a d+e := by
    simp only [BandTerm.val,nestedExponent,ea]
  refine ⟨⟨trivial,eA,le_rfl,by omega,ea.symm ▸ eA,?_⟩,E⟩
  rw [E]
  exact ad.trans_le le_self_add

/-- Prepend an old coefficient times a finite power to any uniform
hereditary term for the lower tail. The construction uses the finite
Cantor expansion of the coefficient; it is independent of the source. -/
theorem coefficient_term_schema (B : O→O) (H : O→BandTerm)
    (head : ∀ {a e : O}, (ω : O)^a=a → e<a →
      (H e).Valid a ∧ a≤(H e).val a ∧ (ω : O)^((H e).val a)=B a*ω^e)
    (big : ∀ {a : O}, (ω : O)^a=a → a<B a)
    (floor : O) (V : O→O→O)
    (small : ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a → V a r<B a)
    (lower : ∃ U : O→BandTerm, ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a →
      (U r).Valid a ∧ (U r).val a=V a r) :
    ∀ c : O, 0<c →
      ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧
        ∀ {a r : O}, (ω : O)^a=a → c<a → floor<a → r<a →
          (T r).Valid a ∧ (T r).val a=B a*c+V a r := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro cp
    let e := log ω c
    let b := (ω : O)^e
    let q := c%b
    have qLt : q<c := mod_opow_log_lt_self _ cp.ne'
    have qb : q<b := Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt c one_lt_omega0)
    have np : 0<n := by
      have hp := div_opow_log_pos ω cp.ne'
      rw [hn] at hp
      exact_mod_cast hp
    have eq : b*(n:O)+q=c := by rw [←hn]; exact Ordinal.div_add_mod _ _
    obtain ⟨U,hU⟩ : ∃ U : O→BandTerm, ∀ {a r : O}, (ω : O)^a=a → c<a → floor<a → r<a →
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
    obtain ⟨pV,Plo,ex⟩ := head ea eA
    obtain ⟨uV,uE⟩ := hU ea ca fa ra
    have val : (T r).val a=B a*c+V a r := by
      change ω^(P.val a)*(n:O)+(U r).val a=_
      rw [ex,uE,mul_assoc,←add_assoc,←mul_add,eq]
    have Ulim : (U r).val a < (ω : O)^(P.val a) := by
      rw [uE,ex]
      calc B a*q+V a r < B a*q+B a :=
          (isNormal_add_right _).strictMono (small ea fa ra)
        _ = B a*Order.succ q := by rw [Order.succ_eq_add_one,mul_add,mul_one]
        _ ≤ B a*b := mul_le_mul_right (Order.succ_le_of_lt qb) _
    have base : B a≤B a*c := by
      simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (B a)
    have large : a<(T r).val a := by
      rw [val]
      exact (big ea).trans_le (base.trans le_self_add)
    exact ⟨⟨pV,uV,Plo,np,Ulim,large⟩,val⟩

theorem nested_coefficient_term (d : ℕ) (floor : O) (V : O→O→O)
    (small : ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a → V a r<nestedPower a d)
    (lower : ∃ U : O→BandTerm, ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a →
      (U r).Valid a ∧ (U r).val a=V a r) :
    ∀ c : O, 0<c →
      ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧
        ∀ {a r : O}, (ω : O)^a=a → c<a → floor<a → r<a →
          (T r).Valid a ∧ (T r).val a=nestedPower a d*c+V a r :=
  coefficient_term_schema (fun a=>nestedPower a d) (fun e=>.node .root (d+2) (.old e))
    (fun ea eA=>by
      obtain ⟨hh,eq⟩ := nested_exponent_term d ea eA
      refine ⟨hh,?_,?_⟩
      · rw [eq]; exact (nestedExponent_lower d).trans le_self_add
      · rw [eq,opow_add,nestedPower_as_pure ea]) (fun ea=>epsilon_lt_nestedPower ea d) floor V small lower

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.nested_coefficient_term

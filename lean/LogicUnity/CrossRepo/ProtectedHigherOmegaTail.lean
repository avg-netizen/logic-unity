import LogicUnity.CrossRepo.HigherOmegaCoefficientTrace

/-! A protected tail bounded by a successor omega-power can itself
contain earlier omega-power coefficients. The proof carries both
finite partner copies and the earlier omega-power markers. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

structure ProtectedHigherOmegaTail (R : Rows) (N D : ℕ) (floor : O) (V : O→O) : Prop where
  small : ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a → V a+r<higherOmegaPower a N
  term : ∃ T : O→BandTerm, ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a →
    (T r).Valid a ∧ (T r).val a=V a+r
  trace : ∀ {a : O}, (ω : O)^a=a → floor<a →
    ∃ S : Finset O, V a∈S ∧ (∀ x∈S,x<higherOmegaPower a N) ∧
      ∀ f : O→O, AddCopy R 1 S f → (∀ x∈S,x<a → f x=x) →
        (ω : O)^f a=f a → floor<f a →
        (∀ i<D,nestedPower (f a) i≤f (nestedPower a i)) →
        (∀ i<N,higherOmegaPower (f a) i≤f (higherOmegaPower a i)) →
          V (f a)≤f (V a)

theorem nestedPower_le_higherOmegaPower {a : O} (ea : (ω : O)^a=a) (D N : ℕ) :
    nestedPower a D≤higherOmegaPower a N :=
  (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone
    ((natCast_lt_omega0 (D+2)).le.trans le_self_add)

theorem ProtectedPowerTail.toHigherOmegaTail {D : ℕ} {floor : O} {V : O→O}
    (P : ProtectedPowerTail R D floor V) (N : ℕ) : ProtectedHigherOmegaTail R N D floor V := by
  refine ⟨fun ea fa ra=>(P.small ea fa ra).trans_le (nestedPower_le_higherOmegaPower ea D N),P.term,?_⟩
  intro a ea fa
  obtain ⟨S,mem,cap,force⟩ := P.trace ea fa
  exact ⟨S,mem,fun x hx=>(cap x hx).trans_le (nestedPower_le_higherOmegaPower ea D N),
    fun f cp keep ep ff ids _=>force f cp keep ep ff ids⟩

theorem higherOmegaPower_coeff_add_lt_next {a c s : O} (ea : (ω : O)^a=a)
    (ca : c<a) (N : ℕ) (sl : s<higherOmegaPower a N) :
    higherOmegaPower a N*c+s<higherOmegaPower a (N+1) := by
  rw [higherOmegaPower_step]
  calc higherOmegaPower a N*c+s < higherOmegaPower a N*c+higherOmegaPower a N :=
      (isNormal_add_right _).strictMono sl
    _ = higherOmegaPower a N*Order.succ c := by rw [Order.succ_eq_add_one,mul_add,mul_one]
    _ ≤ higherOmegaPower a N*a := mul_le_mul_right (Order.succ_le_of_lt ca) _

theorem ProtectedHigherOmegaTail.weaken {N D : ℕ} {floor : O} {V : O→O}
    (P : ProtectedHigherOmegaTail R N D floor V) :
    ProtectedHigherOmegaTail R (N+1) D floor V := by
  have step {a : O} (ea : (ω : O)^a=a) :
      higherOmegaPower a N<higherOmegaPower a (N+1) :=
    le_self_add.trans_lt (higherOmegaPower_separated ea N)
  refine ⟨fun ea fa ra=>(P.small ea fa ra).trans (step ea),P.term,?_⟩
  intro a ea fa
  obtain ⟨S,mem,cap,force⟩ := P.trace ea fa
  exact ⟨S,mem,fun x hx=>(cap x hx).trans (step ea),
    fun f cp keep ep ff fin inf=>force f cp keep ep ff fin (fun i hi=>inf i (Nat.lt_succ_of_lt hi))⟩

theorem ProtectedHigherOmegaTail.grow (hR : presents (·≤1) true R)
    {N D : ℕ} {floor : O} {V : O→O} (P : ProtectedHigherOmegaTail R N D floor V)
    (c : O) : ProtectedHigherOmegaTail R (N+1) D (max c floor) (fun a=>higherOmegaPower a N*c+V a) := by
  classical
  by_cases cz : c=0
  · subst c
    simpa only [max_eq_right zero_le,mul_zero,zero_add] using P.weaken
  have cp := pos_of_ne_zero cz
  refine ⟨?_,?_,?_⟩
  · intro a r ea fa ra
    rw [add_assoc]
    exact higherOmegaPower_coeff_add_lt_next ea ((le_max_left c floor).trans_lt fa) N
      (P.small ea ((le_max_right c floor).trans_lt fa) ra)
  · obtain ⟨T,_,valid⟩ := higherOmegaPower_coefficient_term N floor (fun a r=>V a+r) P.small P.term c cp
    exact ⟨T,fun ea fa ra=>by
      simpa only [add_assoc] using valid ea ((le_max_left c floor).trans_lt fa)
        ((le_max_right c floor).trans_lt fa) ra⟩
  · intro a ea fa
    have ca := (le_max_left c floor).trans_lt fa
    obtain ⟨S,mem,cap,forceS⟩ := finite_higherOmegaPower_coefficient_trace hR ea cp ca N
    obtain ⟨T,tm,tc,forceT⟩ := P.trace ea ((le_max_right c floor).trans_lt fa)
    let b := higherOmegaPower a N
    let v := b*c+V a
    let U := insert v (S∪T)
    have incS : S⊆U := fun _ hx=>Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    have incT : T⊆U := fun _ hx=>Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
    refine ⟨U,by simp [U,v,b],?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · have sm := P.small ea ((le_max_right c floor).trans_lt fa) (r:=0) (epsilon_pos ea)
        rw [add_zero] at sm
        exact higherOmegaPower_coeff_add_lt_next ea ca N sm
      · rcases Finset.mem_union.mp hx with hs|ht
        · exact (cap _ hs).trans_lt (higherOmegaPower_coeff_add_lt_next ea ca N
            ((scaleTail_le c).trans_lt (ca.trans (epsilon_lt_higherOmegaPower ea N))))
        · exact (tc _ ht).trans (le_self_add.trans_lt (higherOmegaPower_separated ea N))
    · intro f cpU fix ef ff pf powers
      have wBound := forceS f (cpU.restrict incS) (fun x hx=>fix x (incS hx)) ef
        ((le_max_left c floor).trans_lt ff) (powers N (Nat.lt_succ_self N))
      have low := forceT f (cpU.restrict incT) (fun x hx=>fix x (incT hx)) ef
        ((le_max_right c floor).trans_lt ff) pf (fun i hi=>powers i (Nat.lt_succ_of_lt hi))
      have sum := cpU.add _ (incS mem) _ (incT tm) v (by simp [U]) (show b*c+V a=v from rfl)
      exact (add_le_add wBound low).trans_eq sum

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.ProtectedHigherOmegaTail.grow

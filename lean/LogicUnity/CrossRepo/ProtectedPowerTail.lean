import LogicUnity.CrossRepo.NestedCoefficientTerms

/-! Composable lower tails. Each stage carries hereditary syntax and
a finite forced lower bound. Adding a power coefficient raises the
size ceiling by exactly one power. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

structure ProtectedPowerTail (R : Rows) (d : ℕ) (floor : O) (V : O→O) : Prop where
  small : ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a → V a+r<nestedPower a d
  term : ∃ T : O→BandTerm, ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a →
    (T r).Valid a ∧ (T r).val a=V a+r
  trace : ∀ {a : O}, (ω : O)^a=a → floor<a →
    ∃ S : Finset O, V a∈S ∧ (∀ x∈S,x<nestedPower a d) ∧
      ∀ f : O→O, AddCopy R 1 S f → (∀ x∈S,x<a → f x=x) →
        (ω : O)^f a=f a → floor<f a →
        (∀ i<d,nestedPower (f a) i≤f (nestedPower a i)) → V (f a)≤f (V a)

theorem ProtectedPowerTail.source (hR : presents (· ≤ 1) true R) (d : ℕ) (u : O) :
    ProtectedPowerTail R d u (fun a=>a*u) := by
  refine ⟨fun ea ua ra=>source_tail_lt_nestedPower ea ua ra d,?_,?_⟩
  · by_cases uz : u=0
    · subst u
      exact ⟨BandTerm.old,fun _ _ ra=>⟨ra,by simp [BandTerm.val]⟩⟩
    · obtain ⟨T,_,h⟩ := internal_mul_tail_term u (pos_of_ne_zero uz)
      exact ⟨T,h⟩
  · intro a ea ua
    obtain ⟨S,mem,cap,force⟩ := nested_source_trace hR ea ua
    exact ⟨S,mem,fun x hx=>(cap x hx).trans_lt
      (source_tail_lt_nestedPower ea ua ((scaleTail_le u).trans_lt ua) d),
      fun f cp fix ef uf _=>force f cp fix ef uf⟩

theorem ProtectedPowerTail.weaken {d : ℕ} {floor : O} {V : O→O}
    (P : ProtectedPowerTail R d floor V) : ProtectedPowerTail R (d+1) floor V := by
  have step {a : O} (ea : (ω : O)^a=a) : nestedPower a d<nestedPower a (d+1) :=
    le_self_add.trans_lt (epsilon_nestedPower_separated ea (Nat.lt_succ_self d))
  refine ⟨fun ea fa ra=>(P.small ea fa ra).trans (step ea),P.term,?_⟩
  intro a ea fa
  obtain ⟨S,mem,cap,force⟩ := P.trace ea fa
  exact ⟨S,mem,fun x hx=>(cap x hx).trans (step ea),
    fun f cp fix ef ff power=>force f cp fix ef ff (fun i id=>power i (Nat.lt_succ_of_lt id))⟩

/-- Add a power times a coefficient above an already forced smaller
tail, using the protected coefficient trace and the copied power. -/
theorem ProtectedPowerTail.grow (hR : presents (· ≤ 1) true R)
    {d : ℕ} {floor : O} {V : O→O} (P : ProtectedPowerTail R d floor V)
    (c : O) : ProtectedPowerTail R (d+1) (max c floor) (fun a=>nestedPower a d*c+V a) := by
  classical
  by_cases cz : c=0
  · subst c
    simpa only [max_eq_right zero_le,mul_zero,zero_add] using P.weaken
  have cp := pos_of_ne_zero cz
  refine ⟨?_,?_,?_⟩
  · intro a r ea fa ra
    rw [add_assoc]
    exact nestedPower_coeff_add_lt_next ea ((le_max_left c floor).trans_lt fa) d
      (P.small ea ((le_max_right c floor).trans_lt fa) ra)
  · obtain ⟨T,_,valid⟩ := nested_coefficient_term d floor (fun a r=>V a+r) P.small P.term c cp
    exact ⟨T,fun ea fa ra=>by
      simpa only [add_assoc] using valid ea ((le_max_left c floor).trans_lt fa)
        ((le_max_right c floor).trans_lt fa) ra⟩
  · intro a ea fa
    have ca := (le_max_left c floor).trans_lt fa
    obtain ⟨S,_,_,mem,cap,_,forceS⟩ := finite_protected_pure_scale_trace hR ea
      (nestedExponent_lower d) (nestedExponent_inside hR a d) c cp ca
    obtain ⟨T,tm,tc,forceT⟩ := P.trace ea ((le_max_right c floor).trans_lt fa)
    let b := nestedPower a d
    let v := b*c+V a
    let U := insert v (S∪T)
    have mem' : b*c∈S := by simpa only [nestedPower_as_pure ea] using mem
    have incS : S⊆U := fun _ hx=>Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    have incT : T⊆U := fun _ hx=>Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
    refine ⟨U,by simp [U,v,b],?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · have sm := P.small ea ((le_max_right c floor).trans_lt fa) (r:=0) (epsilon_pos ea)
        rw [add_zero] at sm
        exact nestedPower_coeff_add_lt_next ea ca d sm
      · rcases Finset.mem_union.mp hx with hs|ht
        · have B := cap _ hs
          rw [nestedPower_as_pure ea] at B
          exact B.trans_lt (nestedPower_coeff_add_lt_next ea ca d
            ((scaleTail_le c).trans_lt (ca.trans (epsilon_lt_nestedPower ea d))))
        · exact (tc _ ht).trans (le_self_add.trans_lt (epsilon_nestedPower_separated ea (Nat.lt_succ_self d)))
    · intro f copy fix ef ff powers
      have wBound := forceS f (copy.restrict incS) (fun x hx=>fix x (incS hx)) ef
        ((le_max_left c floor).trans_lt ff) (nestedExponent (f a) d)
        (nestedExponent_lower d) (nestedExponent_inside hR (f a) d)
        (by simpa only [nestedPower_as_pure ef,nestedPower_as_pure ea] using powers d (Nat.lt_succ_self d))
      rw [nestedPower_as_pure ef,nestedPower_as_pure ea] at wBound
      have low := forceT f (copy.restrict incT) (fun x hx=>fix x (incT hx)) ef
        ((le_max_right c floor).trans_lt ff) (fun i id=>powers i (Nat.lt_succ_of_lt id))
      have sum := copy.add _ (incS mem') _ (incT tm) v (by simp [U]) (show b*c+V a=v from rfl)
      exact (add_le_add wBound low).trans_eq sum

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.ProtectedPowerTail.grow

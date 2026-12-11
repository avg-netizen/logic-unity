import LogicUnity.CrossRepo.NextExponentScalarSyntax

/-! Lower tails below K_2 may include a proper old coefficient of A.
Their trace supplies the K_2 chart with exact term and force proofs. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

structure ProtectedPreNextTail (R : Rows) (N D : ℕ) (floor : O) (V : O→O) : Prop where
  small : ∀ {a r : O}, (ω:O)^a=a → floor<a → r<a → V a+r<multipleSuccessorPower a 2 2
  term : ∃ T : O→BandTerm, ∀ {a r : O}, (ω:O)^a=a → floor<a → r<a →
    (T r).Valid a ∧ (T r).val a=V a+r
  trace : ∀ {a : O}, (ω:O)^a=a → floor<a →
    ∃ Q : Finset O, V a∈Q ∧ (∀ x∈Q,x≤multipleSuccessorPower a 2 2) ∧
      ∀ f : O→O, AddCopy R 1 Q f → (∀ x∈Q,x<a→f x=x) → (ω:O)^(f a)=f a → floor<f a →
        (∀ i≤D,nestedPower (f a) i≤f (nestedPower a i)) →
        (∀ i≤N,higherOmegaPower (f a) i≤f (higherOmegaPower a i)) →
        omegaMultiplePower (f a) 2≤f (omegaMultiplePower a 2) →
        doubleOmegaAnchor (f a)≤f (doubleOmegaAnchor a) → V (f a)≤f (V a)

theorem ProtectedPreAnchorTail.toPreNext {N D : ℕ} {floor : O} {V : O→O}
    (P : ProtectedPreAnchorTail R N D floor V) : ProtectedPreNextTail R N D floor V := by
  refine ⟨fun e fl rt=>(P.small e fl rt).trans_le (next_held_power_mono e (by decide : 1≤2)),P.term,?_⟩
  intro a ea fa
  obtain ⟨Q,m,b,Z⟩ := P.trace ea fa
  exact ⟨Q,m,fun x hx=>(b x hx).trans (next_held_power_mono ea (by decide : 1≤2)),
    fun f C fix e fl nested higher second _=>Z f C fix e fl nested higher second⟩

private theorem scalar_short_below_next {a c t : O}
    (ca : c<a) (tA : t<doubleOmegaAnchor a) :
    doubleOmegaScalar c a+t<multipleSuccessorPower a 2 2 := by
  let A := doubleOmegaAnchor a
  calc
    A*c+t<A*c+A := (isNormal_add_right _).strictMono tA
    _=A*Order.succ c := by rw [Order.succ_eq_add_one,mul_add,mul_one]
    _≤A*a := mul_le_mul_right (Order.succ_le_of_lt ca) _
    _=multipleSuccessorPower a 2 2 := doubleOmegaAnchor_mul_source a

theorem ProtectedPreAnchorTail.prepend_anchor (hR : presents (·≤1) true R)
    {N D : ℕ} {floor : O} {V : O→O} (P : ProtectedPreAnchorTail R N D floor V) (c : O) :
    ProtectedPreNextTail R N D (max c floor) (fun a=>doubleOmegaScalar c a+V a) := by
  classical
  by_cases z : c=0
  · subst c
    simpa only [max_eq_right zero_le,doubleOmegaScalar,mul_zero,zero_add] using P.toPreNext
  have cp := pos_of_ne_zero z
  refine ⟨?_,?_,?_⟩
  · intro a r ea fa ra
    rw [add_assoc]
    exact scalar_short_below_next ((le_max_left _ _).trans_lt fa)
      (P.small ea ((le_max_right _ _).trans_lt fa) ra)
  · obtain ⟨T,_,V'⟩ := doubleOmegaScalar_term floor (fun a r=>V a+r) P.small P.term c cp
    exact ⟨T,fun ea fa ra=>by
      simpa only [add_assoc] using
        V' ea ((le_max_left _ _).trans_lt fa) ((le_max_right _ _).trans_lt fa) ra⟩
  · intro a ea fa
    have ca := (le_max_left _ _).trans_lt fa
    obtain ⟨S,ms,cs,fs⟩ := finite_doubleOmegaScalar_trace hR ea cp ca
    obtain ⟨U,mu,cu,fu⟩ := P.trace ea ((le_max_right _ _).trans_lt fa)
    let Q := insert (doubleOmegaScalar c a+V a) (S∪U)
    have iS : S⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    have iU : U⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    have AK : doubleOmegaAnchor a≤multipleSuccessorPower a 2 2 :=
      next_held_power_mono ea (by decide : 1≤2)
    refine ⟨Q,Finset.mem_insert_self _ _,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact (scalar_short_below_next ca (by
          simpa only [add_zero] using
            P.small ea ((le_max_right _ _).trans_lt fa) (epsilon_pos ea))).le
      rcases Finset.mem_union.mp hx with hs|hu
      · exact (cs _ hs).trans (scalar_short_below_next ca
          (((scaleTail_le c).trans_lt ca).trans
            (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1))).le
      · exact (cu _ hu).trans AK
    · intro f C keep ef cf nested higher second force
      have head := fs f (C.restrict iS) (fun x xs=>keep x (iS xs)) ef
        ((le_max_left _ _).trans_lt cf) force
      have low := fu f (C.restrict iU) (fun x xu=>keep x (iU xu)) ef
        ((le_max_right _ _).trans_lt cf) nested higher second
      exact (add_le_add head low).trans_eq (C.add _ (iS ms) _ (iU mu) _ (Finset.mem_insert_self _ _) rfl)

theorem ProtectedPreNextTail.fixed_atom (R : Rows) (b : O) :
    ProtectedPreNextTail R 0 0 b (fun _=>b) :=
  (ProtectedPreAnchorTail.fixed_atom R b).toPreNext

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.ProtectedPreAnchorTail.prepend_anchor

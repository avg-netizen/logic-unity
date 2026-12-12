import LogicUnity.CrossRepo.NextExponentScalarReflection

/-! Reusable protected finite-successor grammar. Appending a
proper coefficient of K_j turns a tail below K_j into a tail
below K_(j+1), with exactly one new level of power protection. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

structure ProtectedSuccessorTowerTail (R : Rows) (N D j : ℕ) (floor : O) (V : O→O) : Prop where
  small : ∀ {a r : O}, (ω:O)^a=a → floor<a → r<a → V a+r<multipleSuccessorPower a 2 j
  term : ∃ T : O→BandTerm, ∀ {a r : O}, (ω:O)^a=a → floor<a → r<a →
    (T r).Valid a ∧ (T r).val a=V a+r
  trace : ∀ {a : O}, (ω:O)^a=a → floor<a →
    ∃ Q : Finset O, V a∈Q ∧ (∀ x∈Q,x≤multipleSuccessorPower a 2 j) ∧
      ∀ f : O→O, AddCopy R 1 Q f → (∀ x∈Q,x<a→f x=x) → (ω:O)^(f a)=f a → floor<f a →
        (∀ i≤D,nestedPower (f a) i≤f (nestedPower a i)) →
        (∀ i≤N,higherOmegaPower (f a) i≤f (higherOmegaPower a i)) →
        (∀ i<j,multipleSuccessorPower (f a) 2 i≤f (multipleSuccessorPower a 2 i)) →
        V (f a)≤f (V a)

theorem ProtectedPreNextTail.toTower {N D : ℕ} {floor : O} {V : O→O}
    (T : ProtectedPreNextTail R N D floor V) : ProtectedSuccessorTowerTail R N D 2 floor V := by
  refine ⟨T.small,T.term,?_⟩
  intro a ea fa
  obtain ⟨Q,m,b,F⟩ := T.trace ea fa
  exact ⟨Q,m,b,fun f C fix e fl nested higher K=>F f C fix e fl nested higher
    (by simpa only [multipleSuccessorPower_zero] using K 0 (by decide)) (K 1 (by decide))⟩

theorem ProtectedSuccessorTowerTail.weaken {N D j k : ℕ} {floor : O} {V : O→O}
    (T : ProtectedSuccessorTowerTail R N D j floor V) (jk : j≤k) :
    ProtectedSuccessorTowerTail R N D k floor V := by
  refine ⟨fun ea fa ra=>(T.small ea fa ra).trans_le (next_held_power_mono ea jk),T.term,?_⟩
  intro a ea fa
  obtain ⟨Q,m,b,F⟩ := T.trace ea fa
  exact ⟨Q,m,fun x hx=>(b x hx).trans (next_held_power_mono ea jk),
    fun f C fix e fl n h K=>F f C fix e fl n h (fun i ij=>K i (ij.trans_le jk))⟩

private theorem scalar_short_below_later {j : ℕ} {a c t : O}
    (ca : c<a) (tA : t<multipleSuccessorPower a 2 j) :
    nextExponentScalar j c a+t<multipleSuccessorPower a 2 (j+1) := by
  let K := multipleSuccessorPower a 2 j
  calc
    K*c+t<K*c+K := (isNormal_add_right _).strictMono tA
    _=K*Order.succ c := by rw [Order.succ_eq_add_one,mul_add,mul_one]
    _≤K*a := mul_le_mul_right (Order.succ_le_of_lt ca) _
    _=multipleSuccessorPower a 2 (j+1) := nextExponentScalar_diagonal j a

theorem ProtectedSuccessorTowerTail.prepend (hR : presents (·≤1) true R)
    {N D j : ℕ} (ji : 2≤j) {floor : O} {V : O→O} (T : ProtectedSuccessorTowerTail R N D j floor V)
    (c : O) : ProtectedSuccessorTowerTail R N D (j+1) (max c floor) (fun a=>nextExponentScalar j c a+V a) := by
  classical
  by_cases z : c=0
  · subst c
    simpa only [nextExponentScalar,mul_zero,zero_add,max_eq_right zero_le] using T.weaken (Nat.le_succ j)
  have cp := pos_of_ne_zero z
  refine ⟨?_,?_,?_⟩
  · intro a r ea fa ra
    rw [add_assoc]
    exact scalar_short_below_later ((le_max_left _ _).trans_lt fa)
      (T.small ea ((le_max_right _ _).trans_lt fa) ra)
  · obtain ⟨U,_,VT⟩ := nextExponentScalar_term ji floor (fun a r=>V a+r) T.small T.term c cp
    exact ⟨U,fun ea fa ra=>by
      simpa only [add_assoc] using
        VT ea ((le_max_left _ _).trans_lt fa) ((le_max_right _ _).trans_lt fa) ra⟩
  · intro a ea fa
    have ca := (le_max_left _ _).trans_lt fa
    obtain ⟨P,mp,bp,fp⟩ := finite_nextExponentScalar_trace (j:=j) hR ea cp ca
    obtain ⟨S,ms,bs,fs⟩ := T.trace ea ((le_max_right _ _).trans_lt fa)
    let Q := insert (nextExponentScalar j c a+V a) (P∪S)
    have iP : P⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    have iS : S⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    refine ⟨Q,Finset.mem_insert_self _ _,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact (scalar_short_below_later ca (by
          simpa only [add_zero] using T.small ea ((le_max_right _ _).trans_lt fa) (epsilon_pos ea))).le
      rcases Finset.mem_union.mp hx with hp|hs
      · exact (bp _ hp).trans (scalar_short_below_later ca
          (((scaleTail_le c).trans_lt ca).trans
            (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j))).le
      · exact (bs _ hs).trans (next_held_power_mono ea (Nat.le_succ j))
    · intro f C keep ef cf n h K
      have head := fp f (C.restrict iP) (fun x hx=>keep x (iP hx)) ef
        ((le_max_left _ _).trans_lt cf) (K j (Nat.lt_succ_self j))
      have low := fs f (C.restrict iS) (fun x hx=>keep x (iS hx)) ef
        ((le_max_right _ _).trans_lt cf) n h (fun i ij=>K i (ij.trans_le (Nat.le_succ _)))
      exact (add_le_add head low).trans_eq (C.add _ (iP mp) _ (iS ms) _ (Finset.mem_insert_self _ _) rfl)

theorem ProtectedSuccessorTowerTail.fixed_atom (R : Rows) {j : ℕ} (ji : 2≤j) (b : O) :
    ProtectedSuccessorTowerTail R 0 0 j b (fun _=>b) :=
  (ProtectedPreNextTail.fixed_atom R b).toTower.weaken ji

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.ProtectedSuccessorTowerTail.prepend

import LogicUnity.CrossRepo.ReflectionTransfiniteNames

/-! One exact boundary-grid argument for ordinary and macro roofs. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.IndexedRoofGrid

open Ordinal Order
abbrev O := Ordinal.{0}

def Cof (P : O → Prop) (z : O) : Prop :=
  ∀ q < z, ∃ y, q < y ∧ y < z ∧ P y

def Closure (P : O → Prop) (z : O) : Prop := P z ∨ Cof P z

theorem locate {E : O → O} (zero : E 0=0) (normal : IsNormal E)
    {c a : O} (pos : 0 < c) (bound : c ≤ E a) :
    (∃ j < a, E j < c ∧ c ≤ E (j+1)) ∨
      (∃ j ≤ a, IsSuccLimit j ∧ c=E j) := by
  let S : Set O := {j | j ≤ a ∧ c ≤ E j}
  obtain ⟨i,⟨ia,ci⟩,minimal⟩ := (wellFounded_lt (α:=O)).has_min S ⟨a,le_rfl,bound⟩
  have inz : i≠0 := by
    intro e
    rw [e,zero] at ci
    exact (not_lt_of_ge ci) pos
  rcases mem_range_succ_or_isSuccPrelimit i with ⟨j,eq⟩|pre
  · rw [succ_eq_add_one] at eq
    subst i
    have ja : j < a := (lt_add_one j).trans_le ia
    have e : E j < c := by
      by_contra! no
      exact minimal j ⟨ja.le,no⟩ (lt_add_one j)
    exact Or.inl ⟨j,ja,e,ci⟩
  · have lim : IsSuccLimit i := isSuccLimit_iff.mpr ⟨inz,pre⟩
    have eq : c=E i := by
      apply le_antisymm ci
      by_contra! no
      obtain ⟨j,ji,cj⟩ := (normal.lt_iff_exists_lt lim).mp no
      exact minimal j ⟨ji.le.trans ia,cj.le⟩ ji
    exact Or.inr ⟨i,ia,lim,eq⟩

theorem cofinal_at_limit {E : O → O} (normal : IsNormal E) {P : O → Prop}
    {i : O} (lim : IsSuccLimit i) (successors : ∀ j, E (j+1) < E i → P (E (j+1))) :
    Cof P (E i) := by
  intro q qi
  obtain ⟨j,ji,qj⟩ := (normal.lt_iff_exists_lt lim).mp qi
  have sj : j+1 < i := by rw [←succ_eq_add_one]; exact lim.isSuccPrelimit.succ_lt ji
  have below := normal.strictMono sj
  exact ⟨E (j+1),qj.trans (normal.strictMono (lt_add_one j)),below,successors j below⟩

theorem grid_closed {E : O → O} (zero : E 0=0) (normal : IsNormal E)
    {P : O → Prop} {a c : O} (ac : E a < c)
    (succRoof : ∀ j, E (j+1) < c → P (E (j+1))) : Closure P (E a) := by
  rcases eq_or_ne a 0 with rfl|ne
  · rw [zero]
    exact Or.inr (fun q h => (not_lt_of_ge (zero_le : 0 ≤ q) h).elim)
  · rcases mem_range_succ_or_isSuccPrelimit a with ⟨j,eq⟩|pre
    · rw [succ_eq_add_one] at eq
      subst a
      exact Or.inl (succRoof _ ac)
    · exact Or.inr (cofinal_at_limit normal (isSuccLimit_iff.mpr ⟨ne,pre⟩)
        (fun j h => succRoof j (h.trans ac)))

theorem enum {E : O → O} (zero : E 0=0) (normal : IsNormal E) {P : O → Prop}
    {a c : O} (ac : E a < c)
    (succRoof : ∀ j, E (j+1) < c → P (E (j+1)))
    (onGrid : ∀ z < c, P z → ∃ j, E j=z) :
    ∀ z ≤ E a, Closure P z ↔ ∃ j ≤ a, E j=z := by
  intro z za
  constructor
  · intro h
    by_cases zz : z=0
    · exact ⟨0,zero_le,zero.trans zz.symm⟩
    · rcases locate zero normal (lt_of_le_of_ne zero_le (Ne.symm zz)) za with
        ⟨j,ja,jz,zs⟩|⟨j,ja,_,eq⟩
      · have terminal : z=E (j+1) := by
          by_contra! no
          have gap (q : O) (jq : E j < q) (qz : q ≤ z) (pos : P q) : False := by
            obtain ⟨k,rfl⟩ := onGrid q (qz.trans_lt (za.trans_lt ac)) pos
            have jlt := normal.strictMono.lt_iff_lt.mp jq
            have kl := normal.strictMono.lt_iff_lt.mp (qz.trans_lt (lt_of_le_of_ne zs no))
            exact (not_lt_of_ge (add_one_le_iff.mpr jlt)) kl
          rcases h with roof|lim
          · exact gap z jz le_rfl roof
          · obtain ⟨q,jq,qz,roof⟩ := lim (E j) jz
            exact gap q jq qz.le roof
        exact ⟨j+1,add_one_le_iff.mpr ja,terminal.symm⟩
      · exact ⟨j,ja,eq.symm⟩
  · rintro ⟨j,ja,rfl⟩
    exact grid_closed zero normal ((normal.strictMono.monotone ja).trans_lt ac) succRoof

theorem enum_at_limit {E : O → O} (zero : E 0=0) (normal : IsNormal E) {P : O → Prop}
    {a : O} (lim : IsSuccLimit a)
    (succRoof : ∀ j, E (j+1) < E a → P (E (j+1)))
    (onGrid : ∀ z < E a, P z → ∃ j, E j=z) :
    ∀ z ≤ E a, Closure P z ↔ ∃ j ≤ a, E j=z := by
  intro z za
  rcases lt_or_eq_of_le za with lt|rfl
  · obtain ⟨j,ja,zj⟩ := (normal.lt_iff_exists_lt lim).mp lt
    have nearby := enum zero normal (normal.strictMono ja) succRoof onGrid z zj.le
    constructor
    · intro h
      obtain ⟨i,ij,eq⟩ := nearby.mp h
      exact ⟨i,ij.trans ja.le,eq⟩
    · rintro ⟨i,_,rfl⟩
      exact nearby.mpr ⟨i,(normal.strictMono.lt_iff_lt.mp zj).le,rfl⟩
  · exact iff_of_true (Or.inr (cofinal_at_limit normal lim succRoof)) ⟨a,le_rfl,rfl⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.IndexedRoofGrid

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.IndexedRoofGrid.enum
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.IndexedRoofGrid.enum_at_limit

import LogicUnity.CrossRepo.ReflectionTwoScaleAllocator

/-! Comparison with arbitrary ordinal placements of the same forest,
not only alternative finite-coordinate codes. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleMinimum

open Ordinal Order LeastFiniteCoords LeastSelectors TwoScaleCore TwoScaleAllocator
open TransfiniteWaveInduction (rho cutoff)
abbrev O := Ordinal.{0}

def Pointwise (xs : List Coord) (ys : List O) : Prop :=
  List.Forall₂ (fun x y => ordinal x ≤ y) xs ys

theorem append_le {xs ys : List Coord} {us vs : List O}
    (xu : Pointwise xs us) (yv : Pointwise ys vs) : Pointwise (xs++ys) (us++vs) := by
  induction xu with
  | nil => exact yv
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem passive_lower {a b : O} (ba : b ≤ a) {ps : List O}
    (inc : (a::ps).Pairwise (· < ·)) (n : ℕ) (hn : n < ps.length) :
    b+((n+1:ℕ):O) ≤ ps[n] := by
  induction n with
  | zero =>
    have q : a < ps[0] := (List.pairwise_cons.mp inc).1 _
      (List.getElem_mem hn)
    simpa only [Nat.zero_add,Nat.cast_one] using
      (add_le_add_left ba (1:O)).trans (add_one_le_iff.mpr q)
  | succ n ih =>
    have prev : n < ps.length := (Nat.lt_succ_self n).trans hn
    have step : ps[n] < ps[n+1] :=
      List.pairwise_iff_getElem.mp (List.pairwise_cons.mp inc).2 n (n+1) prev hn (Nat.lt_succ_self _)
    have h := (add_le_add_left (ih prev) (1:O)).trans (add_one_le_iff.mpr step)
    simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,add_assoc] using h

inductive AltAtom (t : O) : Flat → List O → O → Prop
  | free {x} : t < x → AltAtom t .free [x] x
  | pair {a z ps n} : t < a → Ends a z → ps.length=n+1 →
      (a::ps).Pairwise (· < ·) → (∀ p∈ps, p < z) →
      AltAtom t (.pair n) ((a::ps)++[z]) z

inductive AltFlat : O → List Flat → List O → O → Prop
  | nil (t) : AltFlat t [] [] t
  | cons {t a as xs ys u v} : AltAtom t a xs u → AltFlat u as ys v →
      AltFlat t (a::as) (xs++ys) v

theorem atom_le {t : Coord} {u : O} (tu : ordinal t ≤ u)
    {a : Flat} {xs : List O} {v : O} (alt : AltAtom u a xs v) :
    Pointwise (flatAtom t a).pts xs ∧ ordinal (flatAtom t a).last ≤ v := by
  cases alt with
  | free e =>
    have bound : ordinal (nextFree t) ≤ v := by
      rw [nextFree_val]
      exact add_one_le_iff.mpr (tu.trans_lt e)
    exact ⟨List.Forall₂.cons bound List.Forall₂.nil,bound⟩
  | @pair a z ps n ta ends sz inc upper =>
    let h := nextSmall t
    let r := endSmall t
    let body := (List.range (n+1)).map (fun i => { h with offset:=i+1 })
    have p := place_small_le (tu.trans_lt ta) ends
    have left : ordinal h ≤ a := by change ordinal (nextSmall t) ≤ a; rw [nextSmall_val]; exact p.1
    have right : ordinal r ≤ v := by change ordinal (endSmall t) ≤ v; rw [endSmall_val]; exact p.2
    have body_le : Pointwise body ps := by
      apply List.forall₂_iff_get.mpr
      refine ⟨by simp [body,sz],?_⟩
      intro i ih ip
      change ordinal (body[i]) ≤ ps[i]
      rw [show body[i]={ h with offset:=i+1 } by simp [body]]
      rw [show ordinal { h with offset:=i+1 }=ordinal h+((i+1:ℕ):O) by simp [h,nextSmall,ordinal]]
      exact passive_lower left inc i ip
    exact ⟨append_le (List.Forall₂.cons left body_le) (List.Forall₂.cons right List.Forall₂.nil),right⟩

theorem flat_le {t : Coord} {u : O} (tu : ordinal t ≤ u)
    {plan : List Flat} {xs : List O} {v : O} (alt : AltFlat u plan xs v) :
    Pointwise (flatPack t plan).pts xs ∧ ordinal (flatPack t plan).last ≤ v := by
  induction alt generalizing t with
  | nil => exact ⟨List.Forall₂.nil,tu⟩
  | cons a _ ih =>
    obtain ⟨left,cursor⟩ := atom_le tu a
    obtain ⟨right,last⟩ := ih cursor
    exact ⟨append_le left right,last⟩

theorem witnessed_pair {t : O} {plan : List Flat} {xs : List O} {u : O}
    (alt : AltFlat t plan xs u) (contains : ∃ n, Flat.pair n∈plan) :
    ∃ a z, a∈xs ∧ z∈xs ∧ a < z ∧ Ends a z := by
  induction alt with
  | nil => simp at contains
  | @cons t q qs p ps u v one rest ih =>
    obtain ⟨n,nm⟩ := contains
    rcases List.mem_cons.mp nm with rfl|tail
    · cases one with
      | @pair a z body n _ ends _ inc upper =>
        have az : a < u := by
          rcases ends with ⟨j,c,h⟩|⟨j,c,h⟩
          · rw [c,h]; exact TransfiniteWaveInduction.H_lt_next j
          · rw [c,h]; exact TransfiniteWaveInduction.D_mono (center_before_stop j)
        exact ⟨a,u,by simp,by simp,az,ends⟩
    · obtain ⟨a,z,am,zm,az,ends⟩ := ih ⟨n,tail⟩
      exact ⟨a,z,List.mem_append_right _ am,List.mem_append_right _ zm,az,ends⟩

inductive AltBlock (t : O) : Block → List O → O → Prop
  | flat {p xs u} : AltAtom t p xs u → AltBlock t (.flat p) xs u
  | long {body ps a z u} : t < a → Ends a z → AltFlat a body ps u →
      (∃ n, Flat.pair n∈body) → (∀ p∈ps, a < p ∧ p < z) →
      AltBlock t (.long body) ((a::ps)++[z]) z

inductive AltPack : O → List Block → List O → O → Prop
  | nil (t) : AltPack t [] [] t
  | cons {t a as xs ys u v} : AltBlock t a xs u → AltPack u as ys v →
      AltPack t (a::as) (xs++ys) v

theorem block_le {t : Coord} {u : O} (tu : ordinal t ≤ u)
    {a : Block} {xs : List O} {v : O} (alt : AltBlock u a xs v) :
    Pointwise (atom t a).pts xs ∧ ordinal (atom t a).last ≤ v := by
  cases alt with
  | flat h => exact atom_le tu h
  | @long body ps a z v' ta outer mid positive edges =>
    obtain ⟨b,d,bp,dp,bd,inside⟩ := witnessed_pair mid positive
    have forced := TwoScaleLeast.ordinary_end_not_nested (edges b bp).1 (edges d dp).2 bd outer inside
    obtain ⟨lower,upper⟩ := place_large_le (tu.trans_lt ta) forced
    have left : ordinal (nextLarge t) ≤ a := by rw [nextLarge_val]; exact lower
    have right : ordinal (endLarge t) ≤ v := by rw [endLarge_val]; exact upper
    have middle := (flat_le left mid).1
    exact ⟨append_le (List.Forall₂.cons left middle) (List.Forall₂.cons right List.Forall₂.nil),right⟩

/-- Pointwise minimum for an ordered structured forest after a
given pin. Every planned long block must contain a required pair;
an unforced long block need not be least in the native diagram. -/
theorem pack_le {t : Coord} {u : O} (tu : ordinal t ≤ u)
    {plan : List Block} {xs : List O} {v : O} (alt : AltPack u plan xs v) :
    Pointwise (pack t plan).pts xs ∧ ordinal (pack t plan).last ≤ v := by
  induction alt generalizing t with
  | nil => exact ⟨List.Forall₂.nil,tu⟩
  | cons a _ ih =>
    obtain ⟨left,cursor⟩ := block_le tu a
    obtain ⟨right,last⟩ := ih cursor
    exact ⟨append_le left right,last⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleMinimum

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleMinimum.flat_le

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleMinimum.pack_le

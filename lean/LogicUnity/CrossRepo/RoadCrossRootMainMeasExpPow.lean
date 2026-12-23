import LogicUnity.CrossRepo.RoadCrossRootMainMeasPatProg

/-!
# Low exponents

`low_pow`: finitely many ordinals below ω^ω, given by their lists of powers, can be replaced by smaller ones with bounded lists,
so that the order, the value 0 and all facts δ + ω^j = δ' with j < N stay the same. The bounds depend only on the number of
the ordinals and on N.

Proof: the table method of `MainMeasPatTab` a second time, now for the exponents: a row belongs to a power ω^k. The ordinals ω^j,
j < N, are added as further columns. Rows with k < N stay where they are, the rows with k ≥ N are thinned out and moved down.
-/

namespace LogicUnity.CrossRepo.MainMeasExp
open Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_of_dec)
open LogicUnity.CrossRepo.MainMeasPat

set_option autoImplicit false

universe u

variable {n : ℕ}

/-- A row for a power of ω. -/
abbrev Rw (n : ℕ) := ℕ × (Fin n → ℕ)

/-- The power as an exponent. -/
noncomputable def ct (k : ℕ) : Ordinal.{u} := (k : Ordinal.{u})

theorem ct_lt {j k : ℕ} : ct.{u} j < ct k ↔ j < k := Nat.cast_lt

/-- The list of powers of a column. -/
def pw (U : List (Rw n)) (i : Fin n) : List ℕ := U.flatMap fun r => List.replicate (r.2 i) r.1

theorem pw_append (U U' : List (Rw n)) (i : Fin n) : pw (U ++ U') i = pw U i ++ pw U' i := List.flatMap_append

theorem mem_pw {U : List (Rw n)} {i : Fin n} {k : ℕ} (h : k ∈ pw U i) : ∃ r ∈ U, r.1 = k ∧ r.2 i ≠ 0 := by
  obtain ⟨r, hr, m⟩ := List.mem_flatMap.mp h
  exact ⟨r, hr, (List.eq_of_mem_replicate m).symm, fun z => by rw [z] at m; exact absurd m List.not_mem_nil⟩

theorem val_pw (i : Fin n) : ∀ U : List (Rw n), val.{u} (pw U i) = vl ct U i
  | [] => rfl
  | r :: U => by
    have e : pw (r :: U) i = List.replicate (r.2 i) r.1 ++ pw U i := List.flatMap_cons
    have rep : ∀ c : ℕ, val.{u} (List.replicate c r.1) = ω ^ ct.{u} r.1 * c := by
      intro c
      induction c with
      | zero => simp [val]
      | succ c ih =>
        rw [List.replicate_succ, val, ih, Nat.add_comm c 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        congr 1
        rw [ct, opow_natCast, MainCoitPart.W]
    rw [e, MainMeasSum.val_append, rep, val_pw i U, vl]

/-- The powers of the rows decrease. -/
def Desc (U : List (Rw n)) : Prop := U.Pairwise fun x y => y.1 < x.1

theorem Desc.dec {U : List (Rw n)} (d : Desc U) : Dec ct.{u} U := d.imp fun l => ct_lt.mpr l

theorem Desc.norm {U : List (Rw n)} (d : Desc U) (i : Fin n) : norm (pw U i) = pw U i := by
  refine norm_of_dec ?_
  induction U with
  | nil => exact List.Pairwise.nil
  | cons r U ih =>
    have d := List.pairwise_cons.mp d
    have e : pw (r :: U) i = List.replicate (r.2 i) r.1 ++ pw U i := List.flatMap_cons
    rw [e]
    refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl), ih d.2, fun a ha b hb => ?_⟩
    rw [List.eq_of_mem_replicate ha]
    obtain ⟨x, hx, rfl, -⟩ := mem_pw hb
    exact (d.1 x hx).le

theorem lt_run_iff (a b : Fin n) {U : List (Rw n)} (d : Dec ct.{u} U) : run (.inl (a, b)) 0 U = 1 ↔ vl ct.{u} U a < vl ct U b := by
  rw [lt_run a b d]
  split_ifs with h h' <;> simp [h]

theorem run_append (p : Pl n) (q : ℕ) (U U' : List (Rw n)) : run p q (U ++ U') = run p (run p q U) U' := List.foldl_append

/-- Rows moved down to the powers from N on. -/
def mv (N : ℕ) : List (Rw n) → List (Rw n)
  | [] => []
  | r :: U => (N + U.length, r.2) :: mv N U

theorem mv_spec (N : ℕ) : ∀ U : List (Rw n), Desc U → (∀ r ∈ U, N ≤ r.1) →
    List.Forall₂ (fun y x : Rw n => y.1 ≤ x.1 ∧ y.2 = x.2) (mv N U) U ∧ (∀ y ∈ mv N U, N ≤ y.1 ∧ y.1 < N + U.length) ∧ Desc (mv N U) ∧
      ∀ r ∈ U.head?, N + U.length ≤ r.1 + 1
  | [], _, _ => ⟨List.Forall₂.nil, fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, fun _ h => absurd h (by simp)⟩
  | r :: U, d, hN => by
    have d := List.pairwise_cons.mp d
    obtain ⟨h1, h2, h3, h4⟩ := mv_spec N U d.2 fun x hx => hN x (List.mem_cons_of_mem _ hx)
    have top : N + U.length ≤ r.1 := by
      cases U with
      | nil => exact hN r List.mem_cons_self
      | cons x U =>
        have := h4 x (by simp)
        have := d.1 x List.mem_cons_self
        omega
    refine ⟨List.Forall₂.cons ⟨top, rfl⟩ h1, fun y hy => ?_, List.pairwise_cons.mpr ⟨fun y hy => (h2 y hy).2, h3⟩, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · simp only [List.length_cons]; omega
      · have := h2 y hy; simp only [List.length_cons]; omega
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx; simp only [List.length_cons]; omega

/-- The bound for the powers. -/
def pb (M N : ℕ) : ℕ := N + rb (M + N)

/-- The bound for the lengths. -/
def lb (M N : ℕ) : ℕ := pb M N * vb (M + N)

theorem W_eq (j : ℕ) : MainCoitPart.W.{u} j = ω ^ ct.{u} j := by rw [MainCoitPart.W, ct, opow_natCast]

/-- **Low exponents.** -/
theorem low_pow (M N : ℕ) (l : Fin M → List ℕ) (hl : ∀ i, norm (l i) = l i) : ∃ l' : Fin M → List ℕ, (∀ i, norm (l' i) = l' i) ∧
    (∀ i, val.{u} (l' i) ≤ val (l i)) ∧ (∀ i k, val.{u} (l i) < val (l k) ↔ val.{u} (l' i) < val (l' k)) ∧
    (∀ i k, ∀ j < N, val.{u} (l i) + MainCoitPart.W j = val (l k) ↔ val.{u} (l' i) + MainCoitPart.W j = val (l' k)) ∧
    (∀ i, l i = [] ↔ l' i = []) ∧ ∀ i, (l' i).length ≤ lb M N ∧ ∀ k ∈ l' i, k < pb M N := by
  classical
  let L : Fin (M + N) → List ℕ := Fin.addCases l fun j => [j.val]
  have L1 (i : Fin M) : L (Fin.castAdd N i) = l i := Fin.addCases_left i
  have L2 (j : Fin N) : L (Fin.natAdd M j) = [j.val] := Fin.addCases_right j
  have decL (i) : (L i).Pairwise (· ≥ ·) := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [L1, ← hl i]; exact MainMeasCalc.norm_dec _
    · rw [L2]; exact List.pairwise_singleton _ _
  -- all powers lie below N + K
  obtain ⟨K, hK⟩ : ∃ K, ∀ i, ∀ k ∈ L i, k < N + K := by
    refine ⟨(Finset.univ.biUnion fun i => (L i).toFinset).sup id + 1, fun i k hk => ?_⟩
    have := Finset.le_sup (s := Finset.univ.biUnion fun i => (L i).toFinset) (f := id) (b := k)
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hk⟩)
    simp only [id] at this
    omega
  let c : ℕ → Rw (M + N) := fun k => (k, fun i => (L i).count k)
  let H : List ℕ := ((List.range K).map (N + ·)).reverse
  let D : List ℕ := (List.range N).reverse
  have mH {k} : k ∈ H ↔ N ≤ k ∧ k < N + K := by
    simp only [H, List.mem_reverse, List.mem_map, List.mem_range]
    exact ⟨fun ⟨a, ha, e⟩ => by omega, fun h => ⟨k - N, by omega, by omega⟩⟩
  have mD {k} : k ∈ D ↔ k < N := by simp [D]
  have dH : H.Pairwise (· > ·) := by
    simp only [H, List.pairwise_reverse, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by omega
  have dD : D.Pairwise (· > ·) := List.pairwise_reverse.mpr List.pairwise_lt_range
  have dHD : (H ++ D).Pairwise (· > ·) := List.pairwise_append.mpr ⟨dH, dD, fun a ha b hb => by
    have := mH.mp ha; have := mD.mp hb; omega⟩
  have down {E : List ℕ} (d : E.Pairwise (· > ·)) : Desc (E.map c) := List.pairwise_map.mpr d
  have eU (i) : pw ((H ++ D).map c) i = L i := by
    have := rebuild (fun k : ℕ => ct.{u} k) (H ++ D) (dHD.imp fun h => ct_lt.mpr h) (L i) ((decL i).imp fun h => Nat.cast_le.mpr h)
      fun k hk => List.mem_append.mpr (by
        have := hK i k hk
        by_cases c : N ≤ k
        · exact .inl (mH.mpr ⟨c, this⟩)
        · exact .inr (mD.mpr (by omega)))
    unfold pw
    rw [List.flatMap_map]
    exact this
  -- thin the upper rows, make the vectors small, move down
  obtain ⟨A, sub, runA, lenA⟩ := thin_zero (H.map c)
  choose f f1 f2 f3 using fun v : Fin (M + N) → ℕ => small_vec v
  let sm : List (Rw (M + N)) → List (Rw (M + N)) := fun U => U.map fun r => (r.1, f r.2)
  have dA : Desc A := List.Pairwise.sublist sub (down dH)
  have mA {r} (hr : r ∈ A) : N ≤ r.1 ∧ ∃ k, r = c k := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (sub.subset hr)
    exact ⟨(mH.mp hk).1, k, rfl⟩
  have dsA : Desc (sm A) := List.pairwise_map.mpr dA
  obtain ⟨F, bF, dF, -⟩ := mv_spec N (sm A) dsA fun r hr => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact (mA hx).1
  have lsm : (sm A).length = A.length := List.length_map _
  let U' := mv N (sm A) ++ sm (D.map c)
  have dU' : Desc U' := List.pairwise_append.mpr ⟨dF, List.pairwise_map.mpr (down dD), fun a ha b hb => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have := (bF a ha).1
    exact lt_of_lt_of_le (mD.mp hk) this⟩
  have alikeSm (U : List (Rw (M + N))) : List.Forall₂ (fun y x : Rw (M + N) => Alike (ext0 y.2) (ext0 x.2)) (sm U) U := by
    rw [List.forall₂_map_left_iff]
    exact List.forall₂_same.mpr fun x _ a b c => ⟨(f2 x.2 a b c).1.symm, (f2 x.2 a b c).2.symm⟩
  have runU (p) : run p 0 U' = run p 0 ((H ++ D).map c) := by
    rw [List.map_append, run_append, run_append, ← runA p, run_forall₂ p (alikeSm _)]
    congr 1
    rw [← run_forall₂ p (alikeSm A)]
    exact run_forall₂ p (F.imp fun y x h => by rw [h.2]; exact alike_refl _) 0
  have dU := down dHD
  have v' (i) : val.{u} (pw U' i) = vl ct U' i := val_pw i U'
  have v (i) : val.{u} (L i) = vl ct ((H ++ D).map c) i := by rw [← eU i, val_pw]
  have low (i) : val.{u} (pw U' i) ≤ val (L i) := by
    rw [v', v]
    refine le_trans (b := vl ct (A ++ D.map c) i) ?_ (vl_sublist i (by rw [List.map_append]; exact sub.append (List.Sublist.refl _)))
    refine vl_forall₂ i (List.rel_append ?_ ?_)
    · have : List.Forall₂ (fun y x : Rw (M + N) => y = (x.1, f x.2)) (sm A) A := by
        rw [List.forall₂_map_left_iff]; exact List.forall₂_same.mpr fun _ _ => rfl
      have F2 := F
      clear F bF dF dU' runU v' lsm dsA alikeSm
      revert F2 this
      generalize mv N (sm A) = B
      generalize sm A = C
      intro h1 h2
      clear lenA runA sub dA mA
      induction h1 generalizing B with
      | nil => cases h2; exact List.Forall₂.nil
      | cons e _ ih =>
        cases h2 with
        | cons e' t' =>
          refine List.Forall₂.cons ⟨?_, ?_⟩ (ih _ t')
          · rw [e] at e'; exact Nat.cast_le.mpr e'.1
          · rw [e'.2, e]; exact f1 _ i
    · rw [List.forall₂_map_left_iff]
      exact List.forall₂_same.mpr fun x _ => ⟨le_rfl, f1 _ i⟩
  -- order and sums
  have lt' (i k) : val.{u} (L i) < val (L k) ↔ val.{u} (pw U' i) < val (pw U' k) := by
    rw [v, v, v', v', ← lt_run_iff i k dU.dec, ← lt_run_iff i k dU'.dec, runU]
  have sum' (i k m) : val.{u} (L i) + val (L k) = val (L m) ↔ val.{u} (pw U' i) + val (pw U' k) = val (pw U' m) := by
    rw [v, v, v, v', v', v', ← (sum_run i k m dU.dec).1, ← (sum_run i k m dU'.dec).1, runU]
  have zero' (i) : val.{u} (L i) = 0 ↔ val.{u} (pw U' i) = 0 := by
    rw [v, v', ← (size_run i dU.dec).1, ← (size_run i dU'.dec).1, runU]
  -- the added columns are unchanged
  have fixed (j : Fin N) : val.{u} (pw U' (Fin.natAdd M j)) = MainCoitPart.W j := by
    set i := Fin.natAdd M j
    have h1 : run (.inr (.inr i)) 0 U' = 1 := by
      have nz : run (.inr (.inr i)) 0 ((H ++ D).map c) ≠ 0 := fun z => by
        have := (size_run (φ := ct.{u}) i dU.dec).1.mp z
        rw [← v, L2, val, val, add_zero] at this
        exact (MainCoitPart.W_ne _) this
      have nt : run (.inr (.inr i)) 0 ((H ++ D).map c) ≠ 2 := fun z => by
        refine (size_run (φ := ct.{u}) i dU.dec).2.2 z (ct j) ?_
        rw [← v, L2, val, val, add_zero, W_eq]
      have := run_le (.inr (.inr i)) ((H ++ D).map c) 0 (by omega)
      rw [runU]; omega
    obtain ⟨r, hr, nz, -, e⟩ := (size_run (φ := ct.{u}) i dU'.dec).2.1 h1
    have pos {w : Fin (M + N) → ℕ} (z : f w i ≠ 0) : w i ≠ 0 := fun h => z (Nat.le_zero.mp (h ▸ f1 w i))
    have cnt {k : ℕ} (z : (L i).count k ≠ 0) : k = j := by
      have := List.count_pos_iff.mp (Nat.pos_of_ne_zero z)
      rw [L2] at this
      exact List.mem_singleton.mp this
    rw [v', e, W_eq]
    congr 2
    rcases List.mem_append.mp hr with hr | hr
    · exfalso
      obtain ⟨y, hy, -, e2⟩ := forall₂_exists F r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hN, k, rfl⟩ := mA hx
      rw [e2] at nz
      have : k = j := cnt (pos nz)
      have hN : N ≤ k := hN
      omega
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact cnt (pos nz)
  have empty (l : List ℕ) : val.{u} l = 0 ↔ l = [] := by
    cases l with
    | nil => simp [val]
    | cons k l => exact iff_of_false (fun e => absurd (le_self_add.trans e.le) (not_le.mpr (MainCoitPart.W_pos k))) (by simp)
  refine ⟨fun i => pw U' (Fin.castAdd N i), fun i => dU'.norm _, fun i => ?_, fun i k => ?_, fun i k j hj => ?_, fun i => ?_, fun i => ⟨?_, fun k hk => ?_⟩⟩
  · rw [← L1 i]; exact low _
  · rw [← L1 i, ← L1 k]; exact lt' _ _
  · have := sum' (Fin.castAdd N i) (Fin.natAdd M ⟨j, hj⟩) (Fin.castAdd N k)
    rw [fixed ⟨j, hj⟩, L2, L1, L1, val, val, add_zero] at this
    exact this
  · rw [← empty (l i), ← empty (pw U' _), ← L1 i]; exact zero' _
  · have len : ∀ U : List (Rw (M + N)), (∀ r ∈ U, ∀ i, r.2 i ≤ vb (M + N)) → ∀ i, (pw U i).length ≤ U.length * vb (M + N) := by
      intro U
      induction U with
      | nil => intro _ i; simp [pw]
      | cons r U ih =>
        intro h i
        have e : pw (r :: U) i = List.replicate (r.2 i) r.1 ++ pw U i := List.flatMap_cons
        have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) i
        have := h r List.mem_cons_self i
        rw [e, List.length_append, List.length_replicate, List.length_cons, Nat.add_mul]
        omega
    refine (len U' (fun r hr i => ?_) _).trans (Nat.mul_le_mul_right _ ?_)
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨y, hy, -, e2⟩ := forall₂_exists F r hr
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        rw [e2]; exact f3 _ _
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        exact f3 _ _
    · simp only [U', List.length_append, F.length_eq, lsm, sm, List.length_map, D, List.length_reverse, List.length_range, pb]
      omega
  · obtain ⟨r, hr, rfl, -⟩ := mem_pw hk
    unfold pb
    rcases List.mem_append.mp hr with hr | hr
    · have := (bF r hr).2; omega
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hx
      have hk' : k < N := mD.mp hk'
      change k < _
      omega

end LogicUnity.CrossRepo.MainMeasExp

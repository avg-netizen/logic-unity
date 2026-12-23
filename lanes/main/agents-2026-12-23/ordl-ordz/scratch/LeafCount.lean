import LogicUnity.CrossRepo.RoadCrossRootDigitsHalt

/-!
# CROSS-ROOT: the number of valid tapes of bounded length

The count below (`validBound`, `nodup_valid_length_le`) is taken from Gemini's
`GeminiCrossRootNavFuelBounds` (22 December 2026, claim
`2026-12-22-2329-gemini-cross-root-nav-fuel-bounds`), section 1, with its proof. It is repeated
here because that file is not a library module. New here: `validBound_mono`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal

/-! ## 1. Explicit cardinality bound on valid tapes of length `≤ L` -/

/-- Explicit primitive-recursive upper bound on the number of `Valid` tapes of length `≤ L`. -/
def validBound (L : ℕ) : ℕ :=
  (L + 1) * (2 ^ (L + 3) * (L + 4)) ^ L

private theorem increasing_getElem_ge (s : List ℕ) (h : Increasing s) :
    ∀ (j : ℕ) (hj : j < s.length), j ≤ s[j]
  | 0, _ => Nat.zero_le _
  | j + 1, hj => by
    have hj' : j < s.length := Nat.lt_of_succ_lt hj
    have ih := increasing_getElem_ge s h j hj'
    have hlt : s[j] < s[j + 1] :=
      List.pairwise_iff_getElem.mp h j (j + 1) hj' hj (Nat.lt_succ_self j)
    omega

private theorem increasing_mem_le_last {s : List ℕ} (h : Increasing s) (hne : 0 < s.length)
    {x : ℕ} (hx : x ∈ s) : x ≤ fromEnd s 1 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hlast : s.length - 1 < s.length := by omega
  unfold fromEnd
  rw [List.getD_eq_getElem _ _ hlast]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp h j (s.length - 1) hj hlast hlt).le

private theorem rowAt_mem_lt {i : ℕ} {r : Row × ℕ} (hr : RowAt (i + 1) r)
    {x : ℕ} (hx : x ∈ r.1) : x < i + 3 := by
  have hpos : 0 < r.1.length := by have := hr.nontrivial; omega
  have hle := increasing_mem_le_last hr.increasing hpos hx
  rw [hr.next] at hle
  omega

private theorem rowAt_length_le {i : ℕ} {r : Row × ℕ} (hr : RowAt (i + 1) r) :
    r.1.length ≤ i + 3 := by
  have hpos : 0 < r.1.length := by have := hr.nontrivial; omega
  have hlast : r.1.length - 1 < r.1.length := by omega
  have hge := increasing_getElem_ge r.1 hr.increasing (r.1.length - 1) hlast
  have hnext : r.1[r.1.length - 1] = i + 2 := by
    have := hr.next
    unfold fromEnd at this
    rwa [List.getD_eq_getElem _ _ hlast] at this
  omega

private theorem stepAllowed_le {len l : ℕ} (h : StepAllowed len l) : l ≤ len := by
  rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩ | ⟨_, _, h | h⟩ <;> omega

private theorem rowAt_step_lt {i : ℕ} {r : Row × ℕ} (hr : RowAt (i + 1) r) :
    r.2 < i + 4 := by
  have h1 := stepAllowed_le hr.step
  have h2 := rowAt_length_le hr
  omega

private theorem increasing_eq_of_mem_iff : ∀ {s t : List ℕ},
    Increasing s → Increasing t → (∀ x, x ∈ s ↔ x ∈ t) → s = t
  | [], [], _, _, _ => rfl
  | [], b :: t, _, _, h => by
    have := (h b).mpr (List.mem_cons_self ..)
    simp at this
  | a :: s, [], _, _, h => by
    have := (h a).mp (List.mem_cons_self ..)
    simp at this
  | a :: s, b :: t, hs, ht, h => by
    obtain ⟨ha, hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨hb, ht'⟩ := List.pairwise_cons.mp ht
    have hab : a = b := by
      have ha_in : a ∈ b :: t := (h a).mp (List.mem_cons_self ..)
      have hb_in : b ∈ a :: s := (h b).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha_in with rfl | hat
      · rfl
      · rcases List.mem_cons.mp hb_in with rfl | hbs
        · rfl
        · exact absurd ((hb a hat).trans (ha b hbs)) (lt_irrefl b)
    subst hab
    congr 1
    refine increasing_eq_of_mem_iff hs' ht' fun x => ?_
    constructor
    · intro hxs
      have hxne : x ≠ a := (ha x hxs).ne'
      rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hxs)) with rfl | hxt
      · exact (hxne rfl).elim
      · exact hxt
    · intro hxt
      have hxne : x ≠ a := (hb x hxt).ne'
      rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hxt)) with rfl | hxs
      · exact (hxne rfl).elim
      · exact hxs

private abbrev ValidCode (L : ℕ) :=
  Fin (L + 1) × (Fin L → Finset (Fin (L + 3)) × Fin (L + 4))

private theorem card_validCode (L : ℕ) : Fintype.card (ValidCode L) = validBound L := by
  simp [ValidCode, validBound]

private def encodeRowFinset (L : ℕ) (s : Row) : Finset (Fin (L + 3)) :=
  Finset.univ.filter fun x => x.1 ∈ s

private def encodePat (L : ℕ) (P : { P : Pat // Valid P ∧ P.length ≤ L }) : ValidCode L :=
  (⟨P.1.length, Nat.lt_succ_of_le P.2.2⟩,
   fun k =>
     if hk : k.1 < P.1.length then
       (encodeRowFinset L P.1[k.1].1,
        ⟨P.1[k.1].2, lt_of_lt_of_le (rowAt_step_lt (P.2.1.rows k.1 hk)) (by omega)⟩)
     else
       (∅, ⟨0, Nat.zero_lt_succ _⟩))

private theorem encodePat_injective (L : ℕ) : Function.Injective (encodePat L) := by
  rintro ⟨P, hPv, hPl⟩ ⟨Q, hQv, hQl⟩ heq
  apply Subtype.ext
  have hlen : P.length = Q.length := by
    have := congrArg (fun x => x.1.1) heq
    simpa [encodePat] using this
  refine List.ext_getElem hlen fun i hi hi' => ?_
  have hk : i < L := lt_of_lt_of_le hi hPl
  have hrow := congrArg (fun x => x.2 ⟨i, hk⟩) heq
  simp only [encodePat, dif_pos hi, dif_pos hi', Prod.mk.injEq, Fin.mk.injEq] at hrow
  have h1 : P[i].1 = Q[i].1 := by
    refine increasing_eq_of_mem_iff (hPv.rows i hi).increasing (hQv.rows i hi').increasing fun x => ?_
    constructor
    · intro hx
      have hxlt : x < L + 3 := lt_of_lt_of_le (rowAt_mem_lt (hPv.rows i hi) hx) (by omega)
      have hmem : (⟨x, hxlt⟩ : Fin (L + 3)) ∈ encodeRowFinset L P[i].1 := by
        simp [encodeRowFinset, hx]
      rw [hrow.1] at hmem
      simpa [encodeRowFinset] using hmem
    · intro hx
      have hxlt : x < L + 3 := lt_of_lt_of_le (rowAt_mem_lt (hQv.rows i hi') hx) (by omega)
      have hmem : (⟨x, hxlt⟩ : Fin (L + 3)) ∈ encodeRowFinset L Q[i].1 := by
        simp [encodeRowFinset, hx]
      rw [← hrow.1] at hmem
      simpa [encodeRowFinset] using hmem
  exact Prod.ext h1 hrow.2

/-- Any duplicate-free list of `Valid` tapes of length `≤ L` has at most `validBound L` elements. -/
theorem nodup_valid_length_le {L : ℕ} {ps : List Pat} (hnd : ps.Nodup)
    (hmem : ∀ P ∈ ps, Valid P ∧ P.length ≤ L) : ps.length ≤ validBound L := by
  let f : { P : Pat // P ∈ ps } → ValidCode L := fun x => encodePat L ⟨x.1, hmem x.1 x.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have := encodePat_injective L hab
    exact congrArg (fun x : { P : Pat // Valid P ∧ P.length ≤ L } => x.1) this
  have hnd' : (ps.attach.map f).Nodup :=
    (List.nodup_attach.mpr hnd).map hf
  have hcard : (ps.attach.map f).length ≤ Fintype.card (ValidCode L) := by
    rw [← List.toFinset_card_of_nodup hnd']
    exact Finset.card_le_univ _
  rw [card_validCode, List.length_map, List.length_attach] at hcard
  exact hcard

theorem validBound_mono {L M : ℕ} (h : L ≤ M) : validBound L ≤ validBound M := by
  unfold validBound
  have a : 2 ^ (L+3) * (L+4) ≤ 2 ^ (M+3) * (M+4) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)
  exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left a L).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) h))

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

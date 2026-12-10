import LogicUnity.Lanes.OpusA2.PhiCommutes

/-!
# LogicUnity.Lanes.OpusA2.GadgetDynamics

Ranks along the dynamics of `ArcDynamics.lean`: what `E` and `M` do to the rank, for the
single-arc fragment (top exponent 1) and the gadget family (notes A-R36 §5).

* `Phi_E_one_rank` — for `es` with a nonzero exponent, `m ≥ 1`: `E(m) (Φ (es ++ [1]))` has
  Qi's rank `φ(1 + shapeOrd (es ++ [0]^(2^m-1)), 0)`.
* `rank_arcUnits` (in `ArcDynamics`) / `rank_gadgetUnits` — the `2^m` units produced by `E`
  on a closing limit row have rank `ω^ω^(D^(2^m) 0)`, `D` the operator of the markers.
* `gadget_E_one` — gadget family, top exponent 1: `E(m)` then `M` lands on
  `gadgetTermSucc n (es ++ [0]^(2^m-1))`.
* `gadget_pending_rank` — `n+1` pending markers without the closing limit row: rank
  `veblenWith (scale n) ω 0` (by `M`, a pending marker unfolds to a marker with one leaf).
* `gadget_pending_E_rank` — and `E(m)` after that unfolding, then `M`, has rank
  `veblenWith (scale n) (2^m) 0`.
-/

namespace LogicUnity.Lanes.OpusA2

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA U5

theorem not_limit_snoc_zero (es : List ℕ) : ¬ IsSuccLimit (shapeOrd (es ++ [0])) := by
  rw [shapeOrd_append, Nat.cast_zero, opow_zero]
  exact fun h => absurd (h.add_one_lt (lt_add_one _)) (lt_irrefl _)

/-- **Single arc, top exponent 1: the rank of the `m`-th member.** -/
theorem Phi_E_one_rank (es : List ℕ) (h : ∃ x ∈ es, x ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    ∃ p, E (pat4 (Phi (es ++ [1]))) m = some p ∧
      HasRankRaw p (veblen (1 + shapeOrd (es ++ List.replicate (2 ^ m - 1) 0)) 0) := by
  obtain ⟨p, hE, _, _, hr⟩ := Phi_E_one es h m hm
  have hk : 1 ≤ 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  refine ⟨p, hE, hr _ ?_⟩
  rw [Phi_rep_zero es h _ hk, replicate_snoc _ 0 hk, ← List.append_assoc]
  exact bridge_succ _ (not_limit_snoc_zero _)

/-! ### The gadget family -/

theorem t5_repUnit5 (L : U5) : ∀ k : ℕ, t5 (U5.repUnit5 k .nil L) = (op5 L)^[k] 0
  | 0 => rfl
  | k + 1 => by
    show op5 L (t5 (U5.repUnit5 k .nil L)) = _
    rw [t5_repUnit5 L k, Function.iterate_succ_apply']

/-- The `2^m` units produced by `gadgetSucc_E`, and in general `k` of them: rank
`ω^ω^(D^k 0)` with `D = MH (action n) (shapeOrd es)` the operator of `n` pending markers
followed by the ordinary markers `es`. -/
theorem rank_gadgetUnits (n : ℕ) (es : List ℕ) (k : ℕ) :
    HasRankRaw (pat5 (place5 (U5.repUnit5 k .nil (markersOf5 es (markers n)))))
      (ω ^ ω ^ ((MH (action n) (shapeOrd es))^[k] 0)) := by
  rw [raw_rank5 (top_place5 (wf5_repUnit5 Wf5.nil (wfF5_markersOf5 es (wf_markers n)) k)),
    t5_place5, t5_repUnit5, op_markersOf5, op_markers]

theorem case_gadget_zero (n : ℕ) (es : List ℕ) :
    case (pat5 (place5 (gadgetTerm n (es ++ [0])))) = .M := by
  have h1 : place5 (gadgetTerm n (es ++ [0]))
      = .child .nil (.child .nil (.unit .nil (.tr (markersOf5 es (markers n)) .nil))) := by
    rw [place5, gadgetTerm, markersOf5_snoc]; rfl
  have hs : U5.steps5 (place5 (gadgetTerm n (es ++ [0]))) ≠ 0 := by
    rw [h1]; exact Nat.one_ne_zero
  exact case_pat5_trans (top_gadget n _) hs

/-- **Gadget family, top exponent 1.**  `E(m)` of `n` pending markers and the ordinary
markers `es ++ [1]` is a pattern of transient type whose `M` has `n` pending markers, the
markers `es ++ [0]^(2^m - 1)` and the closing limit row; for `m ≥ 1` its rank is
`veblenWith (scale n) (1 + shapeOrd (es ++ [0]^(2^m-1))) 0`. -/
theorem gadget_E_one (n : ℕ) (es : List ℕ) (m : ℕ) :
    ∃ p, E (pat5 (place5 (gadgetTerm n (es ++ [1])))) m = some p ∧ case p = .M ∧
      M p = some (pat5 (place5 (gadgetTermSucc n (es ++ List.replicate (2 ^ m - 1) 0)))) ∧
      (1 ≤ m → HasRankRaw p
        (veblenWith (scale n) (1 + shapeOrd (es ++ List.replicate (2 ^ m - 1) 0)) 0)) := by
  have e1 : es ++ List.replicate (2 ^ m) 0 = (es ++ List.replicate (2 ^ m - 1) 0) ++ [0] := by
    rw [List.append_assoc, ← replicate_snoc _ _ Nat.one_le_two_pow]
  have hc := case_gadget_zero n (es ++ List.replicate (2 ^ m - 1) 0)
  have hM := gadget_M n (es ++ List.replicate (2 ^ m - 1) 0)
  rw [← e1] at hc hM
  refine ⟨_, gadget_E n es 0 m, hc, hM, fun hm => HasRankRaw.trans hc hM ?_⟩
  have hk : 1 ≤ 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  apply bridge_gadget_succ
  rw [replicate_snoc _ 0 hk, ← List.append_assoc]
  exact not_limit_snoc_zero _

theorem case_gadget_pending (n : ℕ) : case (pat5 (place5 (gadgetTerm (n + 1) []))) = .M :=
  case_pat5_trans (top_gadget (n + 1) []) Nat.one_ne_zero

/-- **`n+1` pending markers without the closing limit row** (`M` unfolds the last pending
marker into an ordinary marker with one leaf child): rank `veblenWith (scale n) ω 0`. -/
theorem gadget_pending_rank (n : ℕ) :
    HasRankRaw (pat5 (place5 (gadgetTerm (n + 1) []))) (veblenWith (scale n) ω 0) := by
  refine HasRankRaw.trans (case_gadget_pending n) (gadget_pending_M n) ?_
  have hω : shapeOrd [1] = ω := by simp [shapeOrd]
  have h := bridge_gadget_limit n [1] (by rw [hω]; exact isSuccLimit_omega0)
  rwa [hω] at h

/-- After the unfolding, `E(m)` and one more `M`: rank `veblenWith (scale n) (2^m) 0`
(`m ≥ 1`), cofinal in `veblenWith (scale n) ω 0`. -/
theorem gadget_pending_E_rank (n m : ℕ) (hm : 1 ≤ m) :
    ∃ p, E (pat5 (place5 (gadgetTerm n [1]))) m = some p ∧
      HasRankRaw p (veblenWith (scale n) ((2 ^ m : ℕ) : Ordinal.{0}) 0) := by
  obtain ⟨p, hE, _, _, hr⟩ := gadget_E_one n [] m
  refine ⟨p, hE, ?_⟩
  have h := hr hm
  have e : (1 : Ordinal.{0}) + shapeOrd ([] ++ List.replicate (2 ^ m - 1) 0)
      = ((2 ^ m : ℕ) : Ordinal.{0}) := by
    rw [List.nil_append, shapeOrd_replicate, Nat.cast_zero, opow_zero, one_mul]
    rw [← Nat.cast_one, ← Nat.cast_add]
    congr 1
    have := @Nat.one_le_two_pow m
    omega
  rwa [e] at h

end LogicUnity.Lanes.OpusA2

#print axioms LogicUnity.Lanes.OpusA2.Phi_E_one_rank
#print axioms LogicUnity.Lanes.OpusA2.rank_gadgetUnits
#print axioms LogicUnity.Lanes.OpusA2.gadget_E_one
#print axioms LogicUnity.Lanes.OpusA2.gadget_pending_rank
#print axioms LogicUnity.Lanes.OpusA2.gadget_pending_E_rank

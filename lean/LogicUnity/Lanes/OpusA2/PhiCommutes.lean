import LogicUnity.Lanes.OpusA2.ArcDynamics

/-!
# LogicUnity.Lanes.OpusA2.PhiCommutes

"`Φ` commutes with fundamental sequences" on the single-arc fragment (notes A-R36 §4, last
line), from Qi's literal rows.

`Phi sh` is the translation of A-R36 §1 (`bridge_arc.translate`): a shape (exponent list of
`top`) goes to the rows of `arcTerm sh` if it ends in a positive exponent, of
`arcTermSucc sh` if it ends in `0` and is not finite, and of `arcTermSucc (0^(k-2))` for the
finite shape `0^k`.

The shape `es ++ [e+1]` (ordinal `ξ + ω^(e+1)`) has the fundamental sequence
`es ++ [e]^(2^m)` (ordinal `ξ + ω^e·2^m`, `shapeOrd_fs`, `iSup_shapeOrd_fs`).

* `Phi_E_pos` — top exponent `e+2 ≥ 2`: `E(m) ∘ Φ = Φ ∘ fs_m` exactly, on rows.
* `Phi_E_one` — top exponent `1`, `es` not all zero, `m ≥ 1`: `E(m)` of `Φ` is a pattern of
  transient type whose `M` is `Φ (es ++ [0]^(2^m - 1))` (one bare transfer row of the
  `2^m` is absorbed into the closing limit row); same rank.
* `Phi_E_one_nil` — shape `[1]` (`a <₁ b`): `M (E(m) Φ[1]) = Φ (0^(2^m+1))` (finite shape
  `a·(2^m+1)`, level `2^m`).
-/

namespace LogicUnity.Lanes.OpusA2

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- The translation `Φ` of A-R36 §1 on shapes. -/
def Phi (sh : List ℕ) : U4 :=
  if sh.all (· == 0) then place4 (arcTermSucc (sh.drop 2))
  else if sh.getLast? = some 0 then place4 (arcTermSucc sh) else place4 (arcTerm sh)

theorem Phi_pos (es : List ℕ) (e : ℕ) :
    Phi (es ++ [e + 1]) = place4 (arcTerm (es ++ [e + 1])) := by
  unfold Phi
  rw [if_neg (by simp), if_neg (by simp)]

theorem replicate_snoc (k e : ℕ) (h : 1 ≤ k) :
    List.replicate k e = List.replicate (k - 1) e ++ [e] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [List.replicate_succ']; simp

theorem Phi_rep_pos (es : List ℕ) (e k : ℕ) (hk : 1 ≤ k) :
    Phi (es ++ List.replicate k (e + 1)) = place4 (arcTerm (es ++ List.replicate k (e + 1))) := by
  rw [replicate_snoc k (e + 1) hk, ← List.append_assoc, Phi_pos]

theorem Phi_rep_zero (es : List ℕ) (h : ∃ x ∈ es, x ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    Phi (es ++ List.replicate k 0) = place4 (arcTermSucc (es ++ List.replicate k 0)) := by
  obtain ⟨x, hx, hx0⟩ := h
  have hall : (es ++ List.replicate k 0).all (· == 0) = false := by
    rw [List.all_eq_false]
    exact ⟨x, List.mem_append_left _ hx, by simpa using hx0⟩
  have hlast : (es ++ List.replicate k 0).getLast? = some 0 := by
    rw [replicate_snoc k 0 hk, ← List.append_assoc]; simp
  unfold Phi
  rw [hall, if_neg (by simp), if_pos hlast]

theorem Phi_finite (k : ℕ) :
    Phi (List.replicate (k + 2) 0) = place4 (arcTermSucc (List.replicate k 0)) := by
  unfold Phi
  rw [if_pos (by simp)]
  simp [List.replicate_succ]

/-! ### The shape side -/

theorem shapeOrd_append' : ∀ (es fs : List ℕ), shapeOrd (es ++ fs) = shapeOrd es + shapeOrd fs
  | [], fs => by simp [shapeOrd]
  | e :: es, fs => by
    rw [List.cons_append, shapeOrd, shapeOrd_append' es fs, shapeOrd, add_assoc]

theorem shapeOrd_replicate (e : ℕ) : ∀ k : ℕ,
    shapeOrd (List.replicate k e) = ω ^ (e : Ordinal.{0}) * k
  | 0 => by simp [shapeOrd]
  | k + 1 => by
    rw [List.replicate_succ', shapeOrd_append, shapeOrd_replicate e k, Nat.cast_succ, mul_add,
      mul_one]

/-- The `m`-th member of the fundamental sequence of the shape `es ++ [e+1]`. -/
def fs (es : List ℕ) (e m : ℕ) : List ℕ := es ++ List.replicate (2 ^ m) e

theorem shapeOrd_fs (es : List ℕ) (e m : ℕ) :
    shapeOrd (fs es e m) = shapeOrd es + ω ^ (e : Ordinal.{0}) * (2 ^ m : ℕ) := by
  rw [fs, shapeOrd_append', shapeOrd_replicate]


theorem iSup_two_pow : ⨆ m : ℕ, ((2 ^ m : ℕ) : Ordinal.{0}) = ω := by
  refine (Ordinal.iSup_le fun m => (natCast_lt_omega0 _).le).antisymm (omega0_le.2 fun n => ?_)
  exact (Nat.cast_le.2 Nat.lt_two_pow_self.le).trans (Ordinal.le_iSup _ n)

/-- **The shape side: `es ++ [e]^(2^m)` is a fundamental sequence of `es ++ [e+1]`.**
`⨆ₘ (ξ + ω^e·2^m) = ξ + ω^(e+1)`. -/
theorem iSup_shapeOrd_fs (es : List ℕ) (e : ℕ) :
    ⨆ m : ℕ, shapeOrd (fs es e m) = shapeOrd (es ++ [e + 1]) := by
  have hf : Ordinal.IsNormal (fun x => shapeOrd es + ω ^ (e : Ordinal.{0}) * x) :=
    (isNormal_add_right _).comp (isNormal_mul_right (opow_pos _ omega0_pos))
  have H := hf.map_iSup (fun m : ℕ => ((2 ^ m : ℕ) : Ordinal.{0}))
  rw [iSup_two_pow] at H
  simp_rw [shapeOrd_fs]
  rw [← H, shapeOrd_append, Nat.cast_succ, opow_add, opow_one]

theorem shapeOrd_fs_lt (es : List ℕ) (e m : ℕ) :
    shapeOrd (fs es e m) < shapeOrd (es ++ [e + 1]) := by
  rw [shapeOrd_fs, shapeOrd_append, Nat.cast_succ, opow_add, opow_one]
  exact (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2
    (natCast_lt_omega0 _))

/-! ### The commuting square on rows -/

/-- **`Φ` commutes with `E(m)`, top exponent at least 2.**  For every exponent list `es`,
every `e` and `m`, Qi's `E(m)` of the rows of `Φ (es ++ [e+2])` are the rows of
`Φ (es ++ [e+1]^(2^m))`. -/
theorem Phi_E_pos (es : List ℕ) (e m : ℕ) :
    E (pat4 (Phi (es ++ [e + 2]))) m = some (pat4 (Phi (fs es (e + 1) m))) := by
  rw [Phi_pos, arc_E, fs, Phi_rep_pos es e _ Nat.one_le_two_pow]

/-- **`Φ` commutes with `E(m)` up to one transient step, top exponent 1.**  For `es` with a
nonzero exponent and `m ≥ 1`: `E(m)` of `Φ (es ++ [1])` is a pattern `p` of transient type,
`M p = Φ (es ++ [0]^(2^m - 1))`, and `p` has every rank that this has. -/
theorem Phi_E_one (es : List ℕ) (h : ∃ x ∈ es, x ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    ∃ p, E (pat4 (Phi (es ++ [1]))) m = some p ∧ case p = .M ∧
      M p = some (pat4 (Phi (es ++ List.replicate (2 ^ m - 1) 0))) ∧
      ∀ α, HasRankRaw (pat4 (Phi (es ++ List.replicate (2 ^ m - 1) 0))) α → HasRankRaw p α := by
  have hk : 1 ≤ 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have e1 : es ++ List.replicate (2 ^ m) 0 = (es ++ List.replicate (2 ^ m - 1) 0) ++ [0] := by
    rw [List.append_assoc, ← replicate_snoc _ _ Nat.one_le_two_pow]
  have hM : M (pat4 (place4 (arcTerm (es ++ List.replicate (2 ^ m) 0))))
      = some (pat4 (Phi (es ++ List.replicate (2 ^ m - 1) 0))) := by
    rw [e1, arc_M, Phi_rep_zero es h _ hk]
  have hc : case (pat4 (place4 (arcTerm (es ++ List.replicate (2 ^ m) 0)))) = .M := by
    rw [e1]; exact case_arc_zero _
  refine ⟨_, ?_, hc, hM, fun α hα => HasRankRaw.trans hc hM hα⟩
  rw [Phi_pos, arc_E]

/-- **The shape `[1]` (`a <₁ b`, rank `φ(ω,0)`).**  `M (E(m) Φ[1]) = Φ (0^(2^m + 1))`, the
finite shape `a·(2^m+1)` of level `2^m`; for every `m`. -/
theorem Phi_E_one_nil (m : ℕ) :
    ∃ p, E (pat4 (Phi [1])) m = some p ∧ case p = .M ∧
      M p = some (pat4 (Phi (List.replicate (2 ^ m + 1) 0))) := by
  have e1 : List.replicate (2 ^ m) 0 = List.replicate (2 ^ m - 1) 0 ++ [0] :=
    replicate_snoc _ _ Nat.one_le_two_pow
  have e2 : 2 ^ m + 1 = (2 ^ m - 1) + 2 := by have := @Nat.one_le_two_pow m; omega
  have hM : M (pat4 (place4 (arcTerm ([] ++ List.replicate (2 ^ m) 0))))
      = some (pat4 (Phi (List.replicate (2 ^ m + 1) 0))) := by
    rw [List.nil_append, e1, arc_M, e2, Phi_finite]
  have hc : case (pat4 (place4 (arcTerm ([] ++ List.replicate (2 ^ m) 0)))) = .M := by
    rw [List.nil_append, e1]; exact case_arc_zero _
  refine ⟨_, ?_, hc, hM⟩
  have := arc_E [] 0 m
  rw [List.nil_append] at this
  show E (pat4 (Phi ([] ++ [0 + 1]))) m = _
  rw [Phi_pos, List.nil_append, this, List.nil_append]


/-- **The commuting square, top exponent at least 2, with ranks.**  For the shape
`τ = es ++ [e+2]`: (i) `E(m) (Φ τ) = Φ (fs τ m)` on Qi's rows; (ii) Qi's rank of `Φ τ` is
`φ(⨆ₘ shapeOrd (fs τ m), 0)`; (iii) Qi's rank of `Φ (fs τ m)` is `φ(shapeOrd (fs τ m), 0)`
with `shapeOrd (fs τ m) < shapeOrd τ`. -/
theorem Phi_square_pos (es : List ℕ) (e : ℕ) :
    (∀ m, E (pat4 (Phi (es ++ [e + 2]))) m = some (pat4 (Phi (fs es (e + 1) m)))) ∧
    HasRankRaw (pat4 (Phi (es ++ [e + 2]))) (veblen (⨆ m : ℕ, shapeOrd (fs es (e + 1) m)) 0) ∧
    (∀ m, HasRankRaw (pat4 (Phi (fs es (e + 1) m))) (veblen (shapeOrd (fs es (e + 1) m)) 0) ∧
      shapeOrd (fs es (e + 1) m) < shapeOrd (es ++ [e + 2])) := by
  refine ⟨Phi_E_pos es e, ?_, fun m => ⟨?_, shapeOrd_fs_lt es (e + 1) m⟩⟩
  · rw [iSup_shapeOrd_fs, Phi_pos]; exact bridge_append_pos es (e + 1)
  · rw [fs, Phi_rep_pos es e _ Nat.one_le_two_pow, replicate_snoc _ _ Nat.one_le_two_pow,
      ← List.append_assoc]
    exact bridge_append_pos _ e

end LogicUnity.Lanes.OpusA2

#print axioms LogicUnity.Lanes.OpusA2.Phi_E_pos
#print axioms LogicUnity.Lanes.OpusA2.Phi_E_one
#print axioms LogicUnity.Lanes.OpusA2.Phi_E_one_nil
#print axioms LogicUnity.Lanes.OpusA2.shapeOrd_fs
#print axioms LogicUnity.Lanes.OpusA2.iSup_shapeOrd_fs
#print axioms LogicUnity.Lanes.OpusA2.Phi_square_pos

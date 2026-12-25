import LogicUnity.CrossRepo.RoadPatMatAddCore

/-!
# All pure patterns of order n+1 in the structure of order n with addition

`RoadPatMatAddCore` treats matrices. Here a pattern `c` of order `N = n+1` is any one, and a *realization* of `c` is a
strictly increasing map of its points to ordinals `≠ 0` that sends `≤ₖ` to `T R k` (`Rl`). `av c` is the least last value.

* `av_mem`: realizations exist, and `av c` lies in the core of the structure with addition.
* `type_le_core`: let `S` be a set of values of pure patterns. If for `α < β` in `S` and each pattern `Q` of value `≥ β`
  there is a pattern of value `≥ α` with a smaller `av`, then the order type of `S` is at most `canonicalCoreType n true`.
  For the set of all values this is half of Carlson's compensation conjecture (`half_of_descent`); the condition says
  that `low α`, the least `av Q` over all patterns `Q` of value `≥ α`, is strictly increasing (`descent_iff`).
* `RoadPatMatAddMono.av_not_monotone`: the simpler condition "smaller value, smaller `av`" is false for every `n ≥ 1`.
-/

namespace LogicUnity.CrossRepo.PatMat.Add

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push

variable {R : Rows} {N n c : ℕ}

/-- Realizations of a pattern. -/
def Rl (R : Rows) (N c : ℕ) (f : Fin (size c) → Ord) : Prop :=
  (∀ i, f i ≠ 0) ∧ StrictMono f ∧ ∀ k, 1 ≤ k → k ≤ N → ∀ i j : Fin (size c), i < j → rel c k i j → T R k (f i) (f j)

/-- The last values of realizations. -/
def Tops (R : Rows) (N c : ℕ) : Set Ord := {β | ∃ f, Rl R N c f ∧ IsGreatest (Set.range f) β}

/-- The least last value of a realization. -/
noncomputable def av (R : Rows) (N c : ℕ) : Ord := sInf (Tops R N c)

theorem exists_rl (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) (hN : N ≤ n + 1) (c : ℕ) : ∃ f, Rl R N c f := by
  choose u u1 u2 using exists_reflecting_above R (· ≤ n) true
  let e : ℕ → Ord := fun i => Nat.rec (u 0) (fun _ x => u x) i
  have lt : StrictMono e := strictMono_nat_of_lt_succ fun i => u1 (e i)
  have cl : ∀ i, WitnessClosed R (· ≤ n) true (e i) := fun i => by cases i <;> exact u2 _
  have row : ∀ k, 1 ≤ k → k ≤ n → ∀ i j, i < j → R k (e i) (e j) := fun k hk hA i j h =>
    presenting_row_of_closed hR (lt h).le (cl i) (cl j) hk hA
  have ne : ∀ i, e i ≠ 0 := fun i => by
    cases i
    · exact (u1 0).ne'
    · exact (zero_le.trans_lt (u1 _)).ne'
  have la : ∀ i, last (e i) = e i := fun i =>
    last_of_principal (ne i) (row_principal hR h1 (lt (Nat.lt_succ_self i)) (row 1 le_rfl h1 _ _ (Nat.lt_succ_self i)))
  refine ⟨fun i => e i, fun i => ne i, fun i j h => lt h, fun k k1 k2 i j h _ =>
    T_intro k1 ⟨lt h, ?_⟩ (fun _ => ?_) fun h3 => ?_⟩
  · rw [la, Ordinal.add_sub_cancel_of_le (lt h).le]; exact row 1 le_rfl h1 _ _ h
  · rw [la, la]; exact lt h
  · rw [la, la]; exact row _ (by omega) (by omega) _ _ h

theorem top_isGreatest {m : ℕ} {f : Fin m → Ord} (hf : StrictMono f) (h : 0 < m) :
    IsGreatest (Set.range f) (f ⟨m - 1, by omega⟩) :=
  ⟨⟨_, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hf.monotone (Fin.le_def.2 (by have := i.2; simp only; omega))⟩

theorem tops_nonempty (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) (hN : N ≤ n + 1) (hc : 0 < size c) :
    (Tops R N c).Nonempty := by
  obtain ⟨f, hf⟩ := exists_rl hR h1 hN c
  exact ⟨_, f, hf, top_isGreatest hf.2.1 hc⟩

/-- Each realization has one below it, with values in the core. -/
theorem core_rl {f : Fin (size c) → Ord} (hN : N ≤ n + 1) (h1 : 1 ≤ n) (hf : Rl R N c f) :
    ∃ f', Rl R N c f' ∧ ∀ i, f' i ≤ f i ∧ f' i ∈ sourceCore n true R := by
  choose d hd using fun i => last_split (hf.1 i)
  let v : Fin (size c) → Fin (size c) → Ord := fun i j => last (f i) + (f j - f i)
  let S : Finset Ord := Finset.univ.image f ∪ Finset.univ.image d ∪ Finset.univ.image (fun i => last (f i)) ∪
    (Finset.univ ×ˢ Finset.univ).image fun q => v q.1 q.2
  have sf : ∀ i, f i ∈ S := fun i => by simp [S]
  have sd : ∀ i, d i ∈ S := fun i => by simp [S]
  have sl : ∀ i, last (f i) ∈ S := fun i => by simp [S]
  have sv : ∀ i j, v i j ∈ S := fun i j => by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    exact .inr ⟨(i, j), ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  obtain ⟨g, cp, -⟩ := signed_core_copy R n S
  have l0 : ∀ i, g (last (f i)) ≠ 0 := fun i h => last_ne (hf.1 i) ((cp.zero _ (sl i)).2 h)
  have ga : ∀ i, g (d i) + g (last (f i)) = g (f i) := fun i => (cp.add _ (sd i) _ (sl i) _ (sf i)).1 (hd i)
  have gl' : ∀ i, last (g (f i)) = g (last (f i)) := fun i => by
    rw [← ga i, last_add (l0 i)]
    exact last_of_principal (l0 i) (copy_principal cp (sl i) (last_principal (hf.1 i)))
  refine ⟨fun i => g (f i), ⟨fun i h => hf.1 i ((cp.zero _ (sf i)).2 h),
    fun i j h => cp.mono (sf i) (sf j) (hf.2.1 h), fun k k1 k2 i j h r => ?_⟩,
    fun i => ⟨cp.down _ (sf i), cp.mem _ (sf i)⟩⟩
  have t := hf.2.2 k k1 k2 i j h r
  have lt := cp.mono (sf i) (sf j) (T_lt t)
  refine T_intro k1 ⟨lt, ?_⟩ (fun h2 => ?_) fun h3 => ?_
  · have e1 : d i + v i j = f j := by
      simp only [v]; rw [← add_assoc, hd i, Ordinal.add_sub_cancel_of_le (T_lt t).le]
    have e2 := (cp.add _ (sd i) _ (sv i j) _ (sf j)).1 e1
    have e3 : g (last (f i)) + (g (f j) - g (f i)) = g (v i j) := by
      rw [← add_right_inj (g (d i)), ← add_assoc, ga i, Ordinal.add_sub_cancel_of_le lt.le, e2]
    rw [gl' i, e3]
    exact (cp.row 1 h1 _ (sl i) _ (sv i j)).1 (T_one k1 t).2
  · rw [gl' i, gl' j]; exact cp.mono (sl i) (sl j) (T_last h2 t)
  · rw [gl' i, gl' j]
    exact (cp.row (k - 1) (by omega) _ (sl i) _ (sl j)).1 (T_row h3 t)

/-- **The least last value lies in the core.** -/
theorem av_mem (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) (hN : N ≤ n + 1) (hc : 0 < size c) :
    av R N c ∈ sourceCore n true R := by
  obtain ⟨f, hf, hg⟩ := csInf_mem (tops_nonempty hR h1 hN hc)
  obtain ⟨f', hf', H⟩ := core_rl hN h1 hf
  have e := hg.unique (top_isGreatest hf.2.1 hc)
  have : av R N c = f' ⟨size c - 1, by omega⟩ :=
    le_antisymm (csInf_le' ⟨f', hf', top_isGreatest hf'.2.1 hc⟩) ((H _).1.trans_eq e.symm)
  rw [this]; exact (H _).2

/-! ### From the values of pure patterns to the core with addition -/

/-- The least `av Q` over the patterns `Q` of value at least `α`. -/
noncomputable def low (R : Rows) (N : ℕ) (α : Ord) : Ord := sInf {β | ∃ Q, pattern N Q ∧ α ≤ canonicalValue N Q ∧ av R N Q = β}

/-- For `α < β` in `S`, each pattern of value `≥ β` has below it, for `av`, a pattern of value `≥ α`. -/
def Descent (R : Rows) (N : ℕ) (S : Set Ord) : Prop :=
  ∀ α ∈ S, ∀ β ∈ S, α < β → ∀ Q, pattern N Q → β ≤ canonicalValue N Q →
    ∃ Q', pattern N Q' ∧ α ≤ canonicalValue N Q' ∧ av R N Q' < av R N Q

theorem low_le {Q : ℕ} {β : Ord} (h1 : pattern N Q) (h2 : β ≤ canonicalValue N Q) : low R N β ≤ av R N Q :=
  csInf_le' (s := {γ | ∃ Q, pattern N Q ∧ β ≤ canonicalValue N Q ∧ av R N Q = γ}) ⟨Q, h1, h2, rfl⟩

theorem low_spec {S : Set Ord} (hS : S ⊆ canonicalRange N) {β : Ord} (hβ : β ∈ S) :
    ∃ Q, pattern N Q ∧ β ≤ canonicalValue N Q ∧ av R N Q = low R N β := by
  obtain ⟨Q, hQ, e⟩ := hS hβ
  have ne : {γ | ∃ Q, pattern N Q ∧ β ≤ canonicalValue N Q ∧ av R N Q = γ}.Nonempty := ⟨av R N Q, Q, hQ, e.ge, rfl⟩
  exact csInf_mem ne

/-- The condition says exactly that `low` is strictly increasing on `S`. -/
theorem descent_iff {S : Set Ord} (hS : S ⊆ canonicalRange N) : Descent R N S ↔ StrictMonoOn (low R N) S := by
  constructor
  · intro H α hα β hβ h
    obtain ⟨Q, h1, h2, h3⟩ := low_spec (R := R) hS hβ
    obtain ⟨Q', g1, g2, g3⟩ := H α hα β hβ h Q h1 h2
    rw [← h3]; exact (low_le g1 g2).trans_lt g3
  · intro H α hα β hβ h Q h1 h2
    obtain ⟨Q', g1, g2, g3⟩ := low_spec (R := R) hS hα
    exact ⟨Q', g1, g2, g3.trans_lt ((H hα hβ h).trans_le (low_le h1 h2))⟩

/-- **A set of values of pure patterns of order `n+1` with the condition is no longer than the core of order `n` with
addition.** -/
theorem type_le_core (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) {S : Set Ord} (hS : S ⊆ canonicalRange (n + 1))
    (H : Descent R (n + 1) S) {θ : Ord} (e : Set.Iio θ ≃o S) : θ ≤ canonicalCoreType n true := by
  have hm := (descent_iff hS).1 H
  have mem : ∀ β ∈ S, low R (n + 1) β ∈ canonicalCore n true := fun β hβ => by
    obtain ⟨Q, hQ, -, h⟩ := low_spec (R := R) hS hβ
    rw [← h]
    have := av_mem (N := n + 1) hR h1 le_rfl hQ.1
    rwa [sourceCore_canonical hR] at this
  obtain ⟨u⟩ := canonicalCore_orderIso n true
  rw [← Ordinal.type_toType θ, ← Ordinal.type_toType (canonicalCoreType n true)]
  refine Ordinal.type_le_iff'.2 ⟨RelEmbedding.ofMonotone (fun x =>
    Ordinal.ToType.mk (u ⟨low R (n + 1) (e (Ordinal.ToType.mk.symm x)), mem _ (e _).2⟩)) fun x y h => ?_⟩
  refine Ordinal.ToType.mk.strictMono (u.strictMono (hm (e _).2 (e _).2 ?_))
  exact e.strictMono (Ordinal.ToType.mk.symm.strictMono h)

/-- **Half of the compensation conjecture from the condition for all values.** -/
theorem half_of_descent (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) (H : Descent R (n + 1) (canonicalRange (n + 1))) :
    canonicalAnswer (n + 1) ≤ canonicalCoreType n true :=
  type_le_core hR h1 subset_rfl H (canonicalAnswer_iso (n + 1)).symm

/-- The same up to a value: if the condition holds for the values below `γ`, these are no longer than the core. -/
theorem half_below (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) (γ : Ord)
    (H : Descent R (n + 1) (canonicalRange (n + 1) ∩ Set.Iio γ)) {θ : Ord}
    (e : Set.Iio θ ≃o (canonicalRange (n + 1) ∩ Set.Iio γ : Set Ord)) : θ ≤ canonicalCoreType n true :=
  type_le_core hR h1 Set.inter_subset_left H e

#print axioms av_mem
#print axioms half_of_descent

end LogicUnity.CrossRepo.PatMat.Add

import LogicUnity.CrossRepo.RoadPatMatAddStep
import LogicUnity.CrossRepo.LevelCore

/-!
# Standard matrices with n+1 rows and the core of the additive patterns of order n

`type_std_le_core`: for `n ≥ 1` the standard Bashicu matrices with `n+1` rows have order type at most
`canonicalCoreType n true`, the order type of the core of the relations `≤₁, …, ≤ₙ` with addition.
The value of a matrix is the least last value of its realizations; `signed_core_copy` puts it into the core.
-/

namespace LogicUnity.CrossRepo.PatMat.Add

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push

variable {R : Rows} {A : ℕ → Prop} {N n : ℕ}

/-! ### Realizations exist -/

theorem T_intro {k : ℕ} (k1 : 1 ≤ k) {x y : Ord} (h : T R 1 x y) (h2 : 2 ≤ k → last x < last y)
    (h3 : 3 ≤ k → R (k - 1) (last x) (last y)) : T R k x y := by
  rcases Nat.lt_or_ge k 2 with c | c
  · obtain rfl : k = 1 := by omega
    exact h
  have t2 : T R 2 x y := ⟨h, h2 c⟩
  rcases Nat.lt_or_ge k 3 with c' | c'
  · obtain rfl : k = 2 := by omega
    exact t2
  · exact T_mk c' t2 (h3 c')

theorem exists_rz (hR : presents A true R) (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k) (a : ℕ → ℕ → ℕ) (L : ℕ) :
    ∃ f, Rz R N a L f := by
  choose u u1 u2 using exists_reflecting_above R A true
  let e : ℕ → Ord := fun i => Nat.rec (u 0) (fun _ x => u x) i
  have lt : StrictMono e := strictMono_nat_of_lt_succ fun i => u1 (e i)
  have cl : ∀ i, WitnessClosed R A true (e i) := fun i => by cases i <;> exact u2 _
  have row : ∀ k, 1 ≤ k → A k → ∀ i j, i < j → R k (e i) (e j) := fun k hk hA i j h =>
    presenting_row_of_closed hR (lt h).le (cl i) (cl j) hk hA
  have ne : ∀ i, e i ≠ 0 := fun i => by
    cases i
    · exact (u1 0).ne'
    · exact (zero_le.trans_lt (u1 _)).ne'
  have la : ∀ i, last (e i) = e i := fun i =>
    last_of_principal (ne i) (row_principal hR h1 (lt (Nat.lt_succ_self i)) (row 1 le_rfl h1 _ _ (Nat.lt_succ_self i)))
  refine ⟨e, fun i _ => ne i, fun i j h _ => lt h, fun k k1 k2 i j _ h => T_intro k1 ⟨lt h.lt, ?_⟩ (fun _ => ?_) fun h3 => ?_⟩
  · rw [la, Ordinal.add_sub_cancel_of_le (lt h.lt).le]; exact row 1 le_rfl h1 _ _ h.lt
  · rw [la, la]; exact lt h.lt
  · rw [la, la]; exact row _ (by omega) (hA _ (by omega) (by omega)) _ _ h.lt

/-! ### Copies into the core -/

theorem copy_principal {S : Finset Ord} {g : Ord → Ord} (cp : CoreCopy R n S g) {s : Ord} (hs : s ∈ S)
    (p : IsPrincipal (· + ·) s) : IsPrincipal (· + ·) (g s) := by
  intro x y hx hy
  by_contra c
  have c' : g s ≤ x + y := not_lt.1 c
  obtain ⟨u, v, hu, hv, e⟩ := cp.split s hs ⟨x, g s - x, hx, (Ordinal.sub_le.2 c').trans_lt hy,
    Ordinal.add_sub_cancel_of_le hx.le⟩
  have := p hu hv
  simp only [e, lt_self_iff_false] at this

theorem core_rz {a : ℕ → ℕ → ℕ} {L : ℕ} {f : ℕ → Ord} (hN : N ≤ n + 1) (h1 : 1 ≤ n) (hf : Rz R N a L f) :
    ∃ f', Rz R N a L f' ∧ ∀ i < L, f' i ≤ f i ∧ f' i ∈ sourceCore n true R := by
  have sp : ∀ i, ∃ d, i < L → d + last (f i) = f i := fun i => by
    by_cases h : i < L
    · obtain ⟨d, hd⟩ := last_split (hf.1 i h); exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose d hd using sp
  let v : ℕ → ℕ → Ord := fun i j => last (f i) + (f j - f i)
  let S : Finset Ord := (Finset.range L).image f ∪ (Finset.range L).image d ∪
    (Finset.range L).image (fun i => last (f i)) ∪
    (Finset.range L ×ˢ Finset.range L).image fun q => v q.1 q.2
  have sf : ∀ i < L, f i ∈ S := fun i hi => by simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact .inl (.inl (.inl ⟨i, hi, rfl⟩))
  have sd : ∀ i < L, d i ∈ S := fun i hi => by simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact .inl (.inl (.inr ⟨i, hi, rfl⟩))
  have sl : ∀ i < L, last (f i) ∈ S := fun i hi => by simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact .inl (.inr ⟨i, hi, rfl⟩)
  have sv : ∀ i < L, ∀ j < L, v i j ∈ S := fun i hi j hj => by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact .inr ⟨(i, j), ⟨hi, hj⟩, rfl⟩
  obtain ⟨g, cp, -⟩ := signed_core_copy R n S
  have l0 : ∀ i < L, g (last (f i)) ≠ 0 := fun i hi h => last_ne (hf.1 i hi) ((cp.zero _ (sl i hi)).2 h)
  have ga : ∀ i < L, g (d i) + g (last (f i)) = g (f i) := fun i hi =>
    (cp.add _ (sd i hi) _ (sl i hi) _ (sf i hi)).1 (hd i hi)
  have gl' : ∀ i < L, last (g (f i)) = g (last (f i)) := fun i hi => by
    rw [← ga i hi, last_add (l0 i hi)]
    exact last_of_principal (l0 i hi) (copy_principal cp (sl i hi) (last_principal (hf.1 i hi)))
  refine ⟨fun i => g (f i), ⟨fun i hi h => hf.1 i hi ((cp.zero _ (sf i hi)).2 h),
    fun i j h hj => cp.mono (sf i (h.trans hj)) (sf j hj) (hf.2.1 i j h hj), fun k k1 k2 i j hj h => ?_⟩,
    fun i hi => ⟨cp.down _ (sf i hi), cp.mem _ (sf i hi)⟩⟩
  have hi := h.lt.trans hj
  have t := hf.2.2 k k1 k2 i j hj h
  have lt := cp.mono (sf i hi) (sf j hj) (T_lt t)
  refine T_intro k1 ⟨lt, ?_⟩ (fun h2 => ?_) fun h3 => ?_
  · have e1 : d i + v i j = f j := by
      simp only [v]; rw [← add_assoc, hd i hi, Ordinal.add_sub_cancel_of_le (T_lt t).le]
    have e2 := (cp.add _ (sd i hi) _ (sv i hi j hj) _ (sf j hj)).1 e1
    have e3 : g (last (f i)) + (g (f j) - g (f i)) = g (v i j) := by
      rw [← add_right_inj (g (d i)), ← add_assoc, ga i hi, Ordinal.add_sub_cancel_of_le lt.le, e2]
    rw [gl' i hi, e3]
    exact (cp.row 1 h1 _ (sl i hi) _ (sv i hi j hj)).1 (T_one k1 t).2
  · rw [gl' i hi, gl' j hj]; exact cp.mono (sl i hi) (sl j hj) (T_last h2 t)
  · rw [gl' i hi, gl' j hj]
    exact (cp.row (k - 1) (by omega) _ (sl i hi) _ (sl j hj)).1 (T_row h3 t)

/-! ### Expansion -/

/-- **A realization of a matrix gives realizations of its expansions below its last value.** -/
theorem rz_expand (hR : presents A true R) (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k) (M : Mx N) (hM : M ≠ [])
    {f : ℕ → Ord} (hf : Rz R N (ent M) M.length f) (n : ℕ) :
    ∃ g, Rz R N (ent (expand M n)) (expand M n).length g ∧ ∀ i < (expand M n).length, g i < f (M.length - 1) := by
  obtain ⟨L, hL⟩ : ∃ L, M.length = L + 1 := ⟨M.length - 1, by have := List.length_pos_iff.2 hM; omega⟩
  have hL' : M.length - 1 = L := by omega
  rcases c : root (ent M) (M.length - 1) N with _ | q
  · rw [expand_none c, hL', List.length_dropLast, hL']
    refine ⟨f, (hf.mono (by omega : L ≤ M.length)).congr fun p hp m hm => ?_, fun i hi => hf.2.1 i L hi (by omega)⟩
    have h1 : p < M.length := by omega
    have h2 : p < M.dropLast.length := by rw [List.length_dropLast]; omega
    rw [ent_eq h1 ⟨m, hm⟩, ent_eq h2 ⟨m, hm⟩, List.getElem_dropLast]
  · obtain ⟨c1, c2, c3, -⟩ := root_some c
    rw [hL'] at c2 c3
    rw [hL] at hf
    obtain ⟨g, hg, hgf⟩ := add_step hR h1 hA c2 c3.anc c1 hf n
    have hlen : (expand M n).length = ps q.2 L n (L - q.2) := by
      rw [expand_some c, hL']; simp only [List.length_map, List.length_range, ps, Nat.succ_mul]; omega
    rw [hlen, hL']
    refine ⟨g, hg.congr fun p hp m hm => ?_, hgf⟩
    have h2 : p < (expand M n).length := by rw [hlen]; exact hp
    rw [ent_eq h2 ⟨m, hm⟩]
    rw [List.getElem_of_eq (expand_some c n) h2, List.getElem_map, List.getElem_range, hL']

/-! ### The value -/

/-- The least last value of a realization; 0 for the empty matrix. -/
noncomputable def addVal (R : Rows) (M : Mx N) : Ord :=
  if M = [] then 0 else sInf {β | ∃ f, Rz R N (ent M) M.length f ∧ f (M.length - 1) = β}

theorem addVal_spec (hR : presents A true R) (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k) (M : Mx N) (hM : M ≠ []) :
    ∃ f, Rz R N (ent M) M.length f ∧ f (M.length - 1) = addVal R M := by
  obtain ⟨f, hf⟩ := exists_rz (N := N) hR h1 hA (ent M) M.length
  simp only [addVal, if_neg hM]
  exact csInf_mem (s := {β | ∃ f, Rz R N (ent M) M.length f ∧ f (M.length - 1) = β}) ⟨_, f, hf, rfl⟩

theorem addVal_le (M : Mx N) (hM : M ≠ []) {f : ℕ → Ord} (hf : Rz R N (ent M) M.length f) :
    addVal R M ≤ f (M.length - 1) := by
  simp only [addVal, if_neg hM]
  exact csInf_le' ⟨f, hf, rfl⟩

theorem addVal_expand (hR : presents A true R) (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k) (M : Mx N) (hM : M ≠ [])
    (n : ℕ) : addVal R (expand M n) < addVal R M := by
  obtain ⟨f, hf, e⟩ := addVal_spec hR h1 hA M hM
  have hl := List.length_pos_iff.2 hM
  rw [← e]
  by_cases hE : expand M n = []
  · rw [hE, addVal, if_pos rfl]; exact pos_iff_ne_zero.2 (hf.1 _ (by omega))
  · obtain ⟨g, hg, hgf⟩ := rz_expand hR h1 hA M hM hf n
    exact (addVal_le _ hE hg).trans_lt (hgf _ (by have := List.length_pos_iff.2 hE; omega))

theorem addVal_lt (hR : presents A true R) (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k) {M M' : Mx N} (h : Lt M M') :
    addVal R M < addVal R M' := by
  induction h with
  | single h => obtain ⟨h0, n, rfl⟩ := h; exact addVal_expand hR h1 hA _ h0 n
  | tail _ h ih => obtain ⟨h0, n, rfl⟩ := h; exact ih.trans (addVal_expand hR h1 hA _ h0 n)

theorem addVal_mem (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) (M : Mx (n + 1)) :
    addVal R M ∈ sourceCore n true R := by
  by_cases hM : M = []
  · rw [addVal, if_pos hM]; exact anchor_mem_signed_core (anchor_zero _ _)
  · have hl := List.length_pos_iff.2 hM
    obtain ⟨f, hf, e⟩ := addVal_spec hR h1 (fun k _ h => Nat.le_of_lt_succ h) M hM
    obtain ⟨f', hf', H⟩ := core_rz le_rfl h1 hf
    obtain ⟨h2, h3⟩ := H (M.length - 1) (by omega)
    rwa [le_antisymm (h2.trans_eq e) (addVal_le M hM hf')] at h3

/-- **For `n ≥ 1`, the standard Bashicu matrices with `n+1` rows are at most as long as the core of the patterns of
resemblance of order `n` with addition.** -/
theorem type_std_le_core (n : ℕ) (h1 : 1 ≤ n) : Ordinal.type (StdLt (n + 1)) ≤ canonicalCoreType n true := by
  have hR := presents_canon (· ≤ n) true
  obtain ⟨e⟩ := canonicalCore_orderIso n true
  rw [← Ordinal.type_toType (canonicalCoreType n true)]
  refine Ordinal.type_le_iff'.2 ⟨RelEmbedding.ofMonotone
    (fun M => Ordinal.ToType.mk (e ⟨addVal (canon (· ≤ n) true) M.1, addVal_mem hR h1 M.1⟩)) ?_⟩
  intro M M' h
  exact Ordinal.ToType.mk.strictMono (e.strictMono (addVal_lt hR h1 (fun k _ h => Nat.le_of_lt_succ h) h))

/-- Two rows: patterns of order one with addition. -/
theorem type_two_rows : Ordinal.type (StdLt 2) ≤ canonicalCoreType 1 true := type_std_le_core 1 le_rfl

/-- Three rows: patterns of order two with addition. -/
theorem type_three_rows : Ordinal.type (StdLt 3) ≤ canonicalCoreType 2 true := type_std_le_core 2 (by decide)

#print axioms type_std_le_core
#print axioms type_two_rows
#print axioms type_three_rows

end LogicUnity.CrossRepo.PatMat.Add

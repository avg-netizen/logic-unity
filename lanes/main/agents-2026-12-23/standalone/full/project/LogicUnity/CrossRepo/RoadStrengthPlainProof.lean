-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadStrengthPlainProof; 286 of 374 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadChainsTwo
import LogicUnity.CrossRepo.RoadOrderThreePlainSets
import LogicUnity.CrossRepo.RoadStrengthPlainMat
import LogicUnity.CrossRepo.RoadTwoEnd

/-! # RoadStrengthPlainProof

36 of the 36 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.Strength:
`hasType_type`, `hasType_le`, `hasType_unique`, `mat_type`, `exists_enum`, `core_eq`, `core_type`,
`exists_closed`, `twoRows`, `strength`.
-/

namespace LogicUnity.Strength

open OriginalProblems.Patterns hiding Ord

open Ordinal Proofs.N27 Proofs.N61 LogicUnity.OrderThree LogicUnity.CrossRepo

open RoadWallsAddHat (Ind ACov AMin)

open PatMat (Mx ent)

open PatMat.Add (last addVal Rz T_intro)

set_option autoImplicit false

local notation "Rw" => fun n => canon (· ≤ n) true

/-! ### Order types -/

section Types

variable {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {σ κ : Ord}

lemma isoToType (σ : Ord) : Nonempty ((fun x y : Set.Iio σ => x < y) ≃r (fun x y : σ.ToType => x < y)) := ⟨(Ordinal.ToType.mk (o := σ)).toRelIsoLT⟩

lemma hasType_type {α : Type} (r : α → α → Prop) [IsWellOrder α r] : HasType r (type r) := by
  obtain ⟨e⟩ := isoToType (type r)
  obtain ⟨f⟩ := Ordinal.type_eq.1 (Ordinal.type_toType (type r))
  exact ⟨(e.trans f).symm⟩

/-- A map that keeps the order gives an inequality of the types. -/
lemma hasType_le (hσ : HasType r σ) (hκ : HasType s κ) (f : α → β) (hf : ∀ a b, r a b → s (f a) (f b)) : σ ≤ κ := by
  obtain ⟨e⟩ := hσ
  obtain ⟨u⟩ := hκ
  obtain ⟨i⟩ := isoToType σ
  obtain ⟨j⟩ := isoToType κ
  rw [← Ordinal.type_toType σ, ← Ordinal.type_toType κ]
  refine Ordinal.type_le_iff'.2 ⟨RelEmbedding.ofMonotone (fun x => j (u (f (e.symm (i.symm x))))) fun x y h => ?_⟩
  exact j.map_rel_iff.2 (u.map_rel_iff.2 (hf _ _ (e.symm.map_rel_iff.2 (i.symm.map_rel_iff.2 h))))

lemma hasType_unique (h : HasType r σ) (h' : HasType r κ) : σ = κ := le_antisymm (hasType_le h h' id fun _ _ h => h) (hasType_le h' h id fun _ _ h => h)

/-- A subset of a set of ordinals that has a type has a type. -/
lemma hasType_sub {C D : Set Ord} (h : C ⊆ D) (hD : HasType (fun x y : D => x < y) κ) : ∃ θ, HasType (fun x y : C => x < y) θ := by
  obtain ⟨u⟩ := hD
  obtain ⟨j⟩ := isoToType κ
  let f : C → κ.ToType := fun x => j (u ⟨x.1, h x.2⟩)
  have hf : StrictMono f := fun x y l => j.map_rel_iff.2 (u.map_rel_iff.2 l)
  obtain ⟨e⟩ := hasType_type (fun x y : Set.range f => x < y)
  exact ⟨_, ⟨(hf.orderIso f).toRelIsoLT.trans e⟩⟩

end Types

lemma mat_type (N : ℕ) : HasType (MatLt N) (type (PatMat.StdLt N)) := let ⟨e⟩ := hasType_type (PatMat.StdLt N); ⟨(matIso N).symm.trans e⟩

/-! ### The core of Carlson 2009 is the canonical core, for every order -/

section Core

variable {n m : ℕ} {f g : Fin m → Ord}

lemma diag_iff : signedDiagram (Rw n) n true f = signedDiagram (Rw n) n true g ↔ (∀ i j, f i ≤ f j ↔ g i ≤ g j) ∧ (∀ i j l, f i + f j = f l ↔ g i + g j = g l) ∧
    ∀ k, 1 ≤ k → k ≤ n → ∀ i j, Le n true k (f i) (f j) ↔ Le n true k (g i) (g j) := by
  have hR := hQ n true
  rw [signedDiagram_exact]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => ?_, (h2 rfl).2, fun k k1 kn i j => ?_⟩
    · rw [← hR.1, ← hR.1]; exact h1 0 i j
    · rw [le_canon k1 kn, le_canon k1 kn]; exact h1 ⟨k, Nat.lt_succ_of_le kn⟩ i j
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun k i j => ?_, fun _ => ⟨fun i => ?_, h1⟩⟩
    · obtain ⟨k, kn⟩ := k
      rcases Nat.eq_zero_or_pos k with rfl | k1
      · exact (hR.1 _ _).trans ((h0 i j).trans (hR.1 _ _).symm)
      · exact (le_canon k1 (Nat.le_of_lt_succ kn) _ _).symm.trans ((h2 k k1 (Nat.le_of_lt_succ kn) i j).trans (le_canon k1 (Nat.le_of_lt_succ kn) _ _))
    · have z : ∀ x : Ord, x + x = x ↔ x = 0 := fun x => ⟨fun h => add_left_cancel (h.trans (add_zero x).symm), fun h => by rw [h, add_zero]⟩
      rw [← z, ← z]; exact h1 i i i

lemma exists_enum (U : Finset Ord) : ∃ (m : ℕ) (f : Fin m → Ord), StrictMono f ∧ Set.range f = (U : Set Ord) :=
  ⟨_, U.orderEmbOfFin rfl, (U.orderEmbOfFin rfl).strictMono, U.range_orderEmbOfFin rfl⟩

theorem core_eq (n : ℕ) : Core n true = canonicalCore n true := by
  ext x
  constructor
  · rintro ⟨U, ⟨hU, h⟩, xU⟩
    obtain ⟨m, f, hf, rf⟩ := exists_enum U
    have mem : ∀ i, f i ∈ U := fun i => Finset.mem_coe.1 (rf ▸ Set.mem_range_self i)
    have sur : ∀ x ∈ U, ∃ i, f i = x := fun x hx => by rw [← Set.mem_range, rf]; exact hx
    refine ⟨m, _, f, ⟨⟨hf, fun _ => rf ▸ (closed_iff U).1 hU, rfl⟩, fun g hg le => ?_⟩, sur x xU⟩
    obtain ⟨g1, g2, g3⟩ := hg
    obtain ⟨-, e1, e2⟩ := diag_iff.1 g3
    let F : Ord → Ord := Function.extend f g id
    have eF : ∀ i, F (f i) = g i := fun i => hf.injective.extend_apply g id i
    have im : ((U.image F : Finset Ord) : Set Ord) = Set.range g := by
      rw [Finset.coe_image, ← rf, ← Set.range_comp]
      exact congrArg Set.range (funext eF)
    refine funext fun i => ?_
    rw [← eF]
    refine h F ⟨⟨?_, fun _ => ?_, (closed_iff _).2 (im ▸ g2 rfl)⟩, ?_⟩ ?_ _ (mem i)
    · intro x hx y hy l
      obtain ⟨i, rfl⟩ := sur x hx
      obtain ⟨j, rfl⟩ := sur y hy
      rw [eF, eF]; exact g1 (hf.lt_iff_lt.1 l)
    · intro x hx y hy z hz
      obtain ⟨i, rfl⟩ := sur x hx
      obtain ⟨j, rfl⟩ := sur y hy
      obtain ⟨l, rfl⟩ := sur z hz
      rw [eF, eF, eF]; exact (e1 i j l).symm
    · intro x hx y hy k k1 kn
      obtain ⟨i, rfl⟩ := sur x hx
      obtain ⟨j, rfl⟩ := sur y hy
      rw [eF, eF]; exact (e2 k k1 kn i j).symm
    · intro x hx
      obtain ⟨i, rfl⟩ := sur x hx
      rw [eF]; exact le i
  · rintro ⟨m, d, f, ⟨⟨hf, hc, hd⟩, h⟩, i, rfl⟩
    have mem : ∀ i, f i ∈ Finset.univ.image f := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
    have rf : ((Finset.univ.image f : Finset Ord) : Set Ord) = Set.range f := by simp
    refine ⟨Finset.univ.image f, ⟨(closed_iff _).2 (rf ▸ hc rfl), fun F hF le x hx => ?_⟩, mem i⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    have sm : StrictMono (F ∘ f) := fun i j l => hF.mono _ (mem i) _ (mem j) (hf l)
    refine congrFun (h (F ∘ f) ⟨sm, fun _ => ?_, hd ▸ diag_iff.2 ⟨fun i j => ?_, fun i j l => ?_, fun k k1 kn i j => ?_⟩⟩ fun i => le _ (mem i)) j
    · have := (closed_iff _).1 hF.closed
      rwa [Finset.coe_image, rf, ← Set.range_comp] at this
    · rw [sm.le_iff_le, hf.le_iff_le]
    · exact (hF.sums rfl _ (mem i) _ (mem j) _ (mem l)).symm
    · exact (hF.rel _ (mem i) _ (mem j) k k1 kn).symm

lemma core_type (n : ℕ) : HasType (fun x y : Core n true => x < y) (canonicalCoreType n true) := by
  obtain ⟨e⟩ := canonicalCore_orderIso n true
  rw [core_eq]
  exact ⟨e.toRelIsoLT⟩

lemma leastCore_sub (n : ℕ) (plus : Bool) : LeastCore n plus ⊆ Core n plus := fun _ ⟨U, h, ha⟩ => ⟨U, ⟨h.1, fun f hf le x hx => le_antisymm (le x hx) (h.2 f hf x hx)⟩, ha⟩

lemma leastCore_eq {n : ℕ} (hn : n = 2 ∨ n = 3) : LeastCore n true = Core n true :=
  Set.ext fun _ => exists_congr fun U => and_congr_left fun _ => (sameNotion n true (hn.symm.imp_right fun h => ⟨h, rfl⟩) U).symm

theorem types : Types := by
  refine ⟨fun N => ⟨_, mat_type N, fun _ h => hasType_unique h (mat_type N)⟩, fun n C hC => ?_⟩
  have sub : C ⊆ Core n true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · exact subset_rfl
    · exact covCore_sub
    · exact leastCore_sub n true
  obtain ⟨θ, h⟩ := hasType_sub sub (core_type n)
  exact ⟨θ, h, fun _ h' => hasType_unique h' h⟩

end Core

/-! ### The value of a matrix lies in the core by coverings -/

lemma exists_closed (S : Finset Ord) : ∃ T : Finset Ord, S ⊆ T ∧ AddClosed (T : Set Ord) := by
  have pt : ∀ a : Ord, ∃ T : Finset Ord, a ∈ T ∧ AddClosed (T : Set Ord) := fun a => by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      by_cases h : ∃ x y, x < a ∧ y < a ∧ x + y = a
      · obtain ⟨x, y, hx, hy, eq⟩ := h
        obtain ⟨X, mx, C⟩ := ih x hx
        obtain ⟨Y, my, D⟩ := ih y hy
        exact ⟨insert (x + y) (X ∪ Y), eq ▸ Finset.mem_insert_self _ _, addClosed_insert_sum (addClosed_union C D) (Finset.mem_union_left _ mx) (Finset.mem_union_right _ my)⟩
      · refine ⟨{a}, by simp, fun x hx hd => ?_⟩
        exact (h ((Finset.mem_singleton.mp hx) ▸ hd)).elim
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp [AddClosed]⟩
  | @insert a S _ ih =>
    obtain ⟨T, st, C⟩ := ih
    obtain ⟨A, ma, D⟩ := pt a
    exact ⟨A ∪ T, Finset.insert_subset (Finset.mem_union_left _ ma) (st.trans Finset.subset_union_right), addClosed_union D C⟩

/-- Below each finite set there is a covering into the core by coverings. -/
lemma exists_cov_core (n : ℕ) (S : Finset Ord) : ∃ g, ACov (Rw n) n S g ∧ ∀ x ∈ S, g x ≤ x ∧ g x ∈ CovCore n true := by
  obtain ⟨T, st, hT⟩ := exists_closed S
  obtain ⟨g, hg, le⟩ := RoadWallsAddHat.exists_min_below (RoadWallsAddCore.cov_id (R := Rw n) (n := n) T)
  exact ⟨g, RoadWallsAddCore.cov_sub hg.1 st, fun x hx => ⟨le x (st hx), (covCore_add _).2 ⟨_, RoadWallsAddCore.image_minSet hT hg, Finset.mem_image_of_mem g (st hx)⟩⟩⟩

theorem cov_rz {n N L : ℕ} {a : ℕ → ℕ → ℕ} {f : ℕ → Ord} (hN : N ≤ n + 1) (h1 : 1 ≤ n) (hf : Rz (Rw n) N a L f) :
    ∃ f', Rz (Rw n) N a L f' ∧ ∀ i < L, f' i ≤ f i ∧ f' i ∈ CovCore n true := by
  classical
  have sp : ∀ i, ∃ d, i < L → d + last (f i) = f i := fun i => by
    by_cases h : i < L
    · obtain ⟨d, hd⟩ := PatMat.Add.last_split (hf.1 i h); exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose d hd using sp
  let v : ℕ → ℕ → Ord := fun i j => last (f i) + (f j - f i)
  let S : Finset Ord := (Finset.range L).image f ∪ (Finset.range L).image d ∪ (Finset.range L).image (fun i => last (f i)) ∪ (Finset.range L ×ˢ Finset.range L).image fun q => v q.1 q.2
  have sf : ∀ i < L, f i ∈ S := fun i hi => by simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact .inl (.inl (.inl ⟨i, hi, rfl⟩))
  have sd : ∀ i < L, d i ∈ S := fun i hi => by simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact .inl (.inl (.inr ⟨i, hi, rfl⟩))
  have sl : ∀ i < L, last (f i) ∈ S := fun i hi => by simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact .inl (.inr ⟨i, hi, rfl⟩)
  have sv : ∀ i < L, ∀ j < L, v i j ∈ S := fun i hi j hj => by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact .inr ⟨(i, j), ⟨hi, hj⟩, rfl⟩
  obtain ⟨g, cp, low⟩ := exists_cov_core n S
  have li : ∀ i < L, Ind (g (last (f i))) := fun i hi => cp.ind _ (sl i hi) ⟨PatMat.Add.last_ne (hf.1 i hi), PatMat.Add.last_principal (hf.1 i hi)⟩
  have ga : ∀ i < L, g (d i) + g (last (f i)) = g (f i) := fun i hi => cp.add _ (sd i hi) _ (sl i hi) _ (sf i hi) (hd i hi)
  have gl : ∀ i < L, last (g (f i)) = g (last (f i)) := fun i hi => by rw [← ga i hi, PatMat.Add.last_add (li i hi).1]; exact PatMat.Add.last_of_principal (li i hi).1 (li i hi).2
  refine ⟨fun i => g (f i), ⟨fun i hi h => (li i hi).1 ?_, fun i j h hj => cp.mono _ (sf i (h.trans hj)) _ (sf j hj) (hf.2.1 i j h hj), fun k k1 k2 i j hj h => ?_⟩, fun i hi => low _ (sf i hi)⟩
  · have e := ga i hi
    have l : g (last (f i)) ≤ g (d i) + g (last (f i)) := le_add_self
    rw [e] at l
    exact le_antisymm (l.trans h.le) zero_le
  have hi := h.lt.trans hj
  have t := hf.2.2 k k1 k2 i j hj h
  have lt := cp.mono _ (sf i hi) _ (sf j hj) (PatMat.Add.T_lt t)
  refine T_intro k1 ⟨lt, ?_⟩ (fun h2 => ?_) fun h3 => ?_
  · have e1 : d i + v i j = f j := by simp only [v]; rw [← add_assoc, hd i hi, Ordinal.add_sub_cancel_of_le (PatMat.Add.T_lt t).le]
    have e2 := cp.add _ (sd i hi) _ (sv i hi j hj) _ (sf j hj) e1
    have e3 : g (last (f i)) + (g (f j) - g (f i)) = g (v i j) := by rw [← add_right_inj (g (d i)), ← add_assoc, ga i hi, Ordinal.add_sub_cancel_of_le lt.le, e2]
    rw [gl i hi, e3]
    exact cp.row _ (sl i hi) _ (sv i hi j hj) 1 le_rfl h1 (PatMat.Add.T_one k1 t).2
  · rw [gl i hi, gl j hj]; exact cp.mono _ (sl i hi) _ (sl j hj) (PatMat.Add.T_last h2 t)
  · rw [gl i hi, gl j hj]; exact cp.row _ (sl i hi) _ (sl j hj) (k - 1) (by omega) (by omega) (PatMat.Add.T_row h3 t)

theorem addVal_mem_cov {n : ℕ} (h1 : 1 ≤ n) (M : Mx (n + 1)) : addVal (Rw n) M ∈ CovCore n true := by
  by_cases hM : M = []
  · rw [addVal, if_pos hM]
    obtain ⟨g, -, h⟩ := exists_cov_core n {0}
    obtain ⟨h2, h3⟩ := h 0 (by simp)
    rwa [le_antisymm h2 zero_le] at h3
  · have hl := List.length_pos_iff.2 hM
    obtain ⟨f, hf, e⟩ := PatMat.Add.addVal_spec (hQ n true) h1 (fun k _ h => Nat.le_of_lt_succ h) M hM
    obtain ⟨f', hf', H⟩ := cov_rz le_rfl h1 hf
    obtain ⟨h2, h3⟩ := H (M.length - 1) (by omega)
    rwa [le_antisymm (h2.trans_eq e) (PatMat.Add.addVal_le M hM hf')] at h3

/-! ### The bounds -/

theorem atMost_of {n : ℕ} (h1 : 1 ≤ n) {C : Set Ord} (sub : C ⊆ Core n true) (cov : CovCore n true ⊆ C) : AtMost (n + 1) C := by
  obtain ⟨κ, hκ⟩ := hasType_sub sub (core_type n)
  refine ⟨_, κ, mat_type _, hκ, hasType_le (hasType_type (PatMat.StdLt (n + 1))) hκ (fun M => ⟨addVal (Rw n) M.1, cov (addVal_mem_cov h1 M.1)⟩) fun M M' h => ?_⟩
  exact PatMat.Add.addVal_lt (hQ n true) h1 (fun k _ h => Nat.le_of_lt_succ h) h

theorem bound : Bound := fun _ h => atMost_of h subset_rfl covCore_sub

theorem boundCov : BoundCov := fun _ h => atMost_of h covCore_sub subset_rfl

theorem boundLeast : BoundLeast := fun n hn => leastCore_eq hn ▸ bound n (by omega)

/-! ### Chains -/

lemma chain_iff {n L : ℕ} {g : ℕ → Ord} : Chain n L g ↔ PatMat.Add.Chain (Rw n) n L g :=
  forall₄_congr fun _ _ _ _ => and_congr_right fun _ => forall_congr' fun _ => forall₂_congr fun k1 kn => le_canon k1 kn _ _

theorem boundChains : BoundChains := fun n h1 C Λ hC hΛ =>
  ⟨_, mat_type _, PatMat.Add.type_std_le_of_chains (hQ n true) h1 (fun L => let ⟨g, hg, hm⟩ := hC L; ⟨g, chain_iff.1 hg, hm⟩) hΛ⟩

lemma openCore_sub (n : ℕ) : PatMat.Add.openCore n (Rw n) ⊆ OpenCore n := by
  rintro x ⟨m, f, hf, h, i, rfl⟩
  have mem : ∀ i, f i ∈ Finset.univ.image f := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  refine ⟨Finset.univ.image f, mem i, fun F h1 h2 h3 le x hx => ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  have sm : StrictMono (F ∘ f) := fun i j l => h1 _ (mem i) _ (mem j) (hf l)
  exact congrFun (h (F ∘ f) sm (diag_iff.2 ⟨fun i j => by rw [sm.le_iff_le, hf.le_iff_le], fun i j l => (h2 _ (mem i) _ (mem j) _ (mem l)).symm,
    fun k k1 kn i j => (h3 _ (mem i) _ (mem j) k k1 kn).symm⟩) fun i => le _ (mem i)) j

lemma cov_chains (n : ℕ) (h1 : 1 ≤ n) (L : ℕ) : ∃ g, Chain n L g ∧ ∀ i ≤ L, g i ∈ CovCore n true := by
  obtain ⟨e, he⟩ := PatMat.Add.exists_chain (hQ n true) L
  obtain ⟨g, cg, h⟩ := exists_cov_core n ((Finset.range (L + 1)).image e)
  have mem : ∀ i ≤ L, e i ∈ (Finset.range (L + 1)).image e := fun i hi => Finset.mem_image_of_mem e (Finset.mem_range.2 (by omega))
  refine ⟨g ∘ e, chain_iff.2 fun i j ij jL => ?_, fun i hi => (h _ (mem i hi)).2⟩
  have hi := mem i (by omega)
  exact ⟨cg.mono _ hi _ (mem j jL) (he i j ij jL).1, fun k k1 kn => cg.row _ hi _ (mem j jL) k k1 kn ((he i j ij jL).2 k k1 kn)⟩

theorem chainsInCores : ChainsInCores := by
  have c : ∀ n, 1 ≤ n → ∀ L, ∃ g, Chain n L g ∧ ∀ i ≤ L, g i ∈ Core n true := fun n h1 L => let ⟨g, hg, hm⟩ := cov_chains n h1 L; ⟨g, hg, fun i hi => covCore_sub (hm i hi)⟩
  refine ⟨fun n h1 C hC => ?_, fun n hn => leastCore_eq hn ▸ c n (by omega)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · exact c n h1
  · exact cov_chains n h1
  · exact fun L => let ⟨g, hg, hm⟩ := PatMat.Add.openCore_chains (hQ n true) L; ⟨g, chain_iff.2 hg, fun i hi => openCore_sub n (hm i hi)⟩

theorem coreBelowChains : CoreBelowChains := by
  intro n hn
  have low : ∀ x ∈ Core n true, ∃ L, ∀ g, Chain n (L + 1) g → x < g L := by
    intro x hx
    have hx' : x ∈ CovCore n true := let ⟨U, h, hU⟩ := hx; ⟨U, (isominimal_iff (hn.symm.imp_right fun h => ⟨h, rfl⟩)).1 h, hU⟩
    obtain ⟨L, h⟩ := RoadChainsTwo.core_lt_chain (hQ n true) (by omega) (by omega) ((covCore_add x).1 hx')
    exact ⟨L - 1, fun g hg => h g fun i j ij jL => chain_iff.1 hg i j ij (by omega)⟩
  refine ⟨low, fun Λ => ⟨fun h L => ?_, fun h x hx => ?_⟩⟩
  · obtain ⟨g, hg, hm⟩ := chainsInCores.1 n (by omega) (Core n true) (by simp) L
    exact ⟨g, hg, fun i hi => h _ (hm i hi)⟩
  · obtain ⟨L, hL⟩ := low x hx
    obtain ⟨g, hg, hm⟩ := h (L + 1)
    exact (hL g hg).trans (hm L (Nat.le_succ L))

/-! ### Two rows -/

section Theta

open Wilken2021 (stdΩ theta bigTheta)

lemma om_eq (k : ℕ) : Om k = stdΩ k := by cases k <;> rfl

lemma hull_iff {ϑ τ : ℕ → Ord → Ord} {n m : ℕ} {α β x : Ord} (mn : m < n) (h1 : ∀ k, m < k → k < n → ϑ k = τ k) (h2 : ∀ ξ < α, ϑ m ξ = τ m ξ) :
    Hull ϑ n m α β x ↔ Wilken2021.Hull stdΩ n m τ (τ m) α β x := by
  constructor
  · intro h
    induction h with
    | small h => exact .lowΩ (om_eq m ▸ h)
    | low h => exact .lowβ h
    | add _ _ i j => exact .add i j
    | high a b c _ i => rw [h1 _ a b]; exact .high a b (om_eq _ ▸ c) i
    | self a _ i => rw [h2 _ a]; exact .self a i
  · intro h
    induction h with
    | lowΩ h => exact .small (om_eq m ▸ h)
    | lowβ h => exact .low h
    | add _ _ i j => exact .add i j
    | high a b c _ i => rw [← h1 _ a b]; exact .high a b (om_eq _ ▸ c) i
    | self a _ i => rw [← h2 _ a]; exact .self a i

lemma theta_set {ϑ : ℕ → Ord → Ord} {n m : ℕ} {α : Ord} (mn : m < n) (h1 : ∀ k, m < k → k < n → ϑ k = theta stdΩ n k) (h2 : ∀ ξ < α, ϑ m ξ = theta stdΩ n m ξ) :
    IsLeast ({ξ | ξ < Om (m + 1) ∧ (∀ x, Hull ϑ n m α ξ x → x < Om (m + 1) → x < ξ) ∧ Hull ϑ n m α ξ α} ∪ {Om (m + 1)}) (theta stdΩ n m α) := by
  have e : ({ξ | ξ < Om (m + 1) ∧ (∀ x, Hull ϑ n m α ξ x → x < Om (m + 1) → x < ξ) ∧ Hull ϑ n m α ξ α} ∪ {Om (m + 1)}) =
      {ξ | Wilken2021.Candidate stdΩ n m (theta stdΩ n) (theta stdΩ n m) α ξ} ∪ {stdΩ (m + 1)} := by
    simp only [Wilken2021.Candidate, hull_iff mn h1 h2, om_eq]
  rw [e, Wilken2021.theta_eq_step mn]
  exact ⟨csInf_mem ⟨_, .inr rfl⟩, fun _ h => csInf_le' h⟩

lemma isTheta_theta (n : ℕ) : IsTheta n (theta stdΩ n) := fun _ mn _ => theta_set mn (fun _ _ _ => rfl) fun _ _ => rfl

lemma IsTheta.eq {n : ℕ} {ϑ : ℕ → Ord → Ord} (h : IsTheta n ϑ) : ∀ d m, n - m = d → m < n → ϑ m = theta stdΩ n m := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m e mn
    funext α
    induction α using WellFoundedLT.induction with
    | ind α ia => exact (h m mn α).unique (theta_set mn (fun k mk kn => ih (n - k) (by omega) k rfl kn) ia)

lemma nest_congr {ϑ τ : ℕ → Ord → Ord} (m : ℕ) (h : ∀ k < m, ϑ k = τ k) (x : Ord) : nest ϑ m x = nest τ m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [nest, nest, h m (Nat.lt_succ_self m), ih fun k hk => h k (by omega)]

lemma nest_big (n k : ℕ) : nest (theta stdΩ (n + 1)) n ((theta stdΩ (n + 1) n)^[k] 0) = bigTheta stdΩ (n + 1) k 0 := by
  have key : ∀ j ≤ n, nest (theta stdΩ (n + 1)) j (bigTheta stdΩ (n + 1) k j) = bigTheta stdΩ (n + 1) k 0 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [nest, ← ih (by omega)]
      congr 1
      conv_rhs => rw [bigTheta, dif_pos (by omega)]
  rw [← key n le_rfl]
  congr 1
  rw [bigTheta, dif_neg (by omega)]

theorem twoRows : TwoRows := by
  refine ⟨_, mat_type 2, ⟨_, isTheta_theta⟩, fun ϑ h => ?_⟩
  rw [RoadTwo.type_two_oneInf]
  have e : ∀ n k, nest (ϑ (n + 1)) n ((ϑ (n + 1) n)^[k] 0) = bigTheta stdΩ (n + 1) k 0 := fun n k => by
    rw [← nest_big, (h (n + 1)).eq _ n rfl (Nat.lt_succ_self n)]
    exact nest_congr n (fun j hj => (h (n + 1)).eq _ j rfl (by omega)) _
  constructor
  · rintro x ⟨n, k, rfl⟩
    rw [e]
    exact (Ordinal.le_iSup (fun k => bigTheta stdΩ (n + 1) k 0) k).trans (Ordinal.le_iSup (fun n => Wilken2021.thetaSup stdΩ (n + 1) 0) n)
  · intro b hb
    exact Ordinal.iSup_le fun n => Ordinal.iSup_le fun k => e n k ▸ hb ⟨n, k, rfl⟩

end Theta

/-- **All statements of `RoadStrengthPlain`.** -/
theorem strength : Results := ⟨expansionUnique, fromStairs, types, bound, boundCov, boundLeast, boundChains, chainsInCores, coreBelowChains, twoRows⟩

end LogicUnity.Strength

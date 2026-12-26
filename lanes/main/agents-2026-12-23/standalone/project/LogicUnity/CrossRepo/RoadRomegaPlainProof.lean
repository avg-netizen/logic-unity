-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadRomegaPlainProof; 271 of 358 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadPatMatHunWo
import LogicUnity.CrossRepo.RoadRomegaBase
import LogicUnity.CrossRepo.RoadStrengthPlainProof

/-! (Text of the whole file in the library; not everything it names is kept here.)

# All Bashicu matrices and the core of R_ω: proofs

`romega : Results` proves all statements of `RoadRomegaPlain`.

The value of a matrix is the least last value of its realizations by finite sets of ordinals. Realizations are kept by isomorphisms, and each finite set has an isominimal copy pointwise
below it (`exists_copy`), so the values lie in the core (`addVal_mem`, `val_mem`). An expansion has a smaller value. The matrices (0…0)(1…1), with any number of rows, are realized by the
first points of one and the same set x < y < z with x ≤ₖ y ≤ₖ z for all k (`triple`); so one point of the core is above all values.
-/

namespace LogicUnity.Romega

open Ordinal Relation OriginalProblems.Patterns Proofs.N27 LogicUnity.CrossRepo

open Proofs.N61 hiding push

open LogicUnity.OrderThree (Closed SetMap)

open LogicUnity.Strength (HasType hasType_type hasType_le hasType_unique hasType_sub)

open PatMat (Mx ent expand CovF Arr Hun HunAll HLt HRed strip seed)

open PatMat.Add (Rz addVal T_intro)

set_option autoImplicit false

/-- The rows of R_ω. -/
noncomputable abbrev Q (plus : Bool) : Rows := canon (fun _ => True) plus

lemma hQ (plus : Bool) : presents (fun _ => True) plus (Q plus) := presents_canon _ _

variable {plus : Bool} {K : Set ℕ} {U V S : Finset Ord} {f g : Ord → Ord}

/-! ### Isominimal copies -/

lemma SetCopies.comp (hf : SetCopies plus K U f) (hg : SetCopies plus K (U.image f) g) : SetCopies plus K U (g ∘ f) := by
  have m : ∀ x ∈ U, f x ∈ U.image f := fun x hx => Finset.mem_image_of_mem f hx
  refine ⟨⟨fun x hx y hy l => hg.mono _ (m x hx) _ (m y hy) (hf.mono x hx y hy l),
    fun p x hx y hy z hz => (hf.sums p x hx y hy z hz).trans (hg.sums p _ (m x hx) _ (m y hy) _ (m z hz)), ?_⟩,
    fun x hx y hy k hk k1 => (hf.rel x hx y hy k hk k1).trans (hg.rel _ (m x hx) _ (m y hy) k hk k1)⟩
  rw [← Finset.image_image]; exact hg.closed

lemma copies_id (h : Closed plus U) : SetCopies plus K U id :=
  ⟨⟨fun _ _ _ _ l => l, fun _ _ _ _ _ _ _ => Iff.rfl, by rwa [Finset.image_id]⟩, fun _ _ _ _ _ _ _ => Iff.rfl⟩

/-- Each finite closed set has an isominimal copy pointwise below it. -/
theorem exists_min (h : Closed plus U) : ∃ f, SetCopies plus K U f ∧ (∀ x ∈ U, f x ≤ x) ∧ Isominimal plus K (U.image f) := by
  let A : Set (U → Ord) := {h | ∃ f, SetCopies plus K U f ∧ (∀ x ∈ U, f x ≤ x) ∧ ∀ x : U, h x = f x}
  haveI : WellFoundedLT (U → Ord) := WellQuasiOrderedLE.to_wellFoundedLT
  obtain ⟨_, ⟨f, h1, h2, e⟩, hm⟩ := wellFounded_lt.has_min A ⟨fun x => x.1, id, copies_id h, fun _ _ => le_rfl, fun _ => rfl⟩
  refine ⟨f, h1, h2, h1.closed, fun g hg le x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  have m : ∀ x ∈ U, f x ∈ U.image f := fun x hx => Finset.mem_image_of_mem f hx
  by_contra c
  refine hm (fun x => g (f x)) ⟨g ∘ f, h1.comp hg, fun x hx => (le _ (m x hx)).trans (h2 x hx), fun _ => rfl⟩ (Pi.lt_def.2 ⟨fun x => ?_, ⟨y, hy⟩, ?_⟩)
  · rw [e]; exact le _ (m x x.2)
  · rw [e]; exact lt_of_le_of_ne (le _ (m y hy)) c

/-- What is needed of a copy of a finite set into the core. -/
structure Copy (plus : Bool) (K : Set ℕ) (S : Finset Ord) (g : Ord → Ord) : Prop where
  mono : ∀ x ∈ S, ∀ y ∈ S, x < y → g x < g y
  add : plus = true → ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y = z → g x + g y = g z
  split : plus = true → ∀ x ∈ S, (∃ a b, a < g x ∧ b < g x ∧ a + b = g x) → ∃ a b, a < x ∧ b < x ∧ a + b = x
  row : ∀ x ∈ S, ∀ y ∈ S, ∀ k ∈ K, 1 ≤ k → Q plus k x y → Q plus k (g x) (g y)
  down : ∀ x ∈ S, g x ≤ x
  mem : ∀ x ∈ S, g x ∈ CoreK plus K

theorem exists_copy (plus : Bool) (K : Set ℕ) (S : Finset Ord) : ∃ g, Copy plus K S g := by
  obtain ⟨T, st, hT⟩ := Strength.exists_closed S
  obtain ⟨g, h, le, m⟩ := exists_min (plus := plus) (K := K) (U := T) fun _ => hT
  have back : ∀ x ∈ T, ∀ y ∈ T, g x < g y → x < y := fun x hx y hy l => by
    rcases lt_trichotomy x y with c | rfl | c
    · exact c
    · exact absurd l (lt_irrefl _)
    · exact absurd (h.mono y hy x hx c) l.not_gt
  refine ⟨g, fun x hx y hy => h.mono x (st hx) y (st hy), fun p x hx y hy z hz => (h.sums p x (st hx) y (st hy) z (st hz)).1, fun p x hx d => ?_,
    fun x hx y hy k hk k1 r => (le_canon k1 _ _).1 ((h.rel x (st hx) y (st hy) k hk k1).1 ((le_canon k1 _ _).2 r)), fun x hx => le x (st hx),
    fun x hx => ⟨_, m, Finset.mem_image_of_mem g (st hx)⟩⟩
  obtain ⟨a, ha, b, hb, l1, l2, e⟩ := h.closed p _ (Finset.mem_image_of_mem g (st hx)) d
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨u, v, back u hu x (st hx) l1, back v hv x (st hx) l2, (h.sums p u hu v hv x (st hx)).2 e⟩

/-! ### The core has an order type -/

/-- The relations of m points, as a member of a small type. -/
def diag (plus : Bool) {m : ℕ} (f : Fin m → Ord) : (ℕ → Fin m → Fin m → Prop) × (Fin m → Fin m → Fin m → Prop) :=
  (fun k i j => Le plus k (f i) (f j), fun i j l => f i + f j = f l)

theorem finite_diag (plus : Bool) (K : Set ℕ) {m : ℕ} (d) : {f : Fin m → Ord | StrictMono f ∧ Isominimal plus K (Finset.univ.image f) ∧ diag plus f = d}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  rintro f ⟨f1, f2, f3⟩ g ⟨g1, g2, g3⟩ ne le
  refine ne (funext fun i => ?_)
  let F : Ord → Ord := Function.extend g f id
  have eF : ∀ i, F (g i) = f i := fun i => g1.injective.extend_apply f id i
  have mem : ∀ i, g i ∈ Finset.univ.image g := fun i => Finset.mem_image_of_mem g (Finset.mem_univ i)
  have im : (Finset.univ.image g).image F = Finset.univ.image f := by rw [Finset.image_image]; exact congrArg (Finset.image · _) (funext eF)
  have e := f3.trans g3.symm
  rw [← eF]
  refine g2.2 F ⟨⟨?_, fun _ => ?_, by rw [im]; exact f2.1⟩, ?_⟩ ?_ _ (mem i) <;> simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, eF]
  · exact fun i j l => f1 (g1.lt_iff_lt.1 l)
  · exact fun i j l => Iff.of_eq (congrFun (congrFun (congrFun (congrArg Prod.snd e) i) j) l).symm
  · exact fun i j k _ _ => Iff.of_eq (congrFun (congrFun (congrFun (congrArg Prod.fst e) k) i) j).symm
  · exact fun i => le i

instance small_coreK (plus : Bool) (K : Set ℕ) : Small.{0} (CoreK plus K) := by
  have sub : CoreK plus K ⊆ ⋃ m : ℕ, ⋃ d : (ℕ → Fin m → Fin m → Prop) × (Fin m → Fin m → Fin m → Prop),
      ⋃ f : {f : Fin m → Ord | StrictMono f ∧ Isominimal plus K (Finset.univ.image f) ∧ diag plus f = d}, Set.range f.1 := by
    rintro x ⟨U, hU, xU⟩
    obtain ⟨m, f, hf, rf⟩ := Strength.exists_enum U
    have e : Finset.univ.image f = U := by apply Finset.coe_injective; rw [← rf]; simp
    simp only [Set.mem_iUnion]
    exact ⟨m, _, ⟨f, hf, e.symm ▸ hU, rfl⟩, rf.symm ▸ xU⟩
  haveI : ∀ (m : ℕ) (d), Finite {f : Fin m → Ord | StrictMono f ∧ Isominimal plus K (Finset.univ.image f) ∧ diag plus f = d} := fun m d => (finite_diag plus K d).to_subtype
  exact small_subset sub

instance small_coreFin (plus : Bool) : Small.{0} (CoreFin plus) := by
  have e : CoreFin plus = ⋃ n : ℕ, CoreK plus {k | k ≤ n} := by ext x; simp [CoreFin]
  rw [e]; infer_instance

lemma type_of_small (C : Set Ord) [Small.{0} C] : ∃ κ : Ord, HasType (fun x y : C => x < y) κ := let ⟨κ, ⟨e⟩⟩ := ordSet_has_orderType C; ⟨κ, ⟨e.toRelIsoLT⟩⟩

/-! ### The matrices -/

/-- **All standard matrices are Hunter's set**, with the order. -/
noncomputable def matAllIso : HunAll ≃r MatAllLt where
  toEquiv := Equiv.ofBijective (fun X => ⟨Strength.up X.1.2, Strength.standard_up X.2.std⟩)
    ⟨fun X Y h => Subtype.ext (by
      have := PatMat.strip_eq.2 (Strength.up_eq_iff.1 (congrArg Subtype.val h))
      rwa [X.2.strip, Y.2.strip] at this), fun A => by
      obtain ⟨N, B, hB, e⟩ := Strength.standard_down A.2
      exact ⟨⟨strip B, hB.hun⟩, Subtype.ext ((Strength.up_eq_iff.2 (PatMat.strip_sm B)).trans e)⟩⟩
  map_rel_iff' := by
    intro X Y
    obtain ⟨N, l1, l2⟩ : ∃ N, X.1.1 ≤ N ∧ Y.1.1 ≤ N := ⟨_, le_max_left _ _, le_max_right _ _⟩
    obtain ⟨A, -, a⟩ := PatMat.hun_rows.1 ⟨X.2, l1⟩
    obtain ⟨B, -, b⟩ := PatMat.hun_rows.1 ⟨Y.2, l2⟩
    change Strength.Below (Strength.up X.1.2) (Strength.up Y.1.2) ↔ HLt X.1 Y.1
    rw [← a, ← b, Strength.up_eq_iff.2 (PatMat.strip_sm A), Strength.up_eq_iff.2 (PatMat.strip_sm B), Strength.below_up, PatMat.hlt_strip]

lemma matAll_type : HasType MatAllLt (type HunAll) := let ⟨e⟩ := hasType_type HunAll; ⟨matAllIso.symm.trans e⟩

section Values

variable {v : ∀ N, Mx N → Ord}

/-- A value that falls under expansions, and does not rise when zero rows are removed, keeps Hunter's order. -/
lemma value_lt (h1 : ∀ N (M : Mx N), M ≠ [] → ∀ n, v N (expand M n) < v N M) (h2 : ∀ N (M : Mx N), v _ (strip M).2 ≤ v N M) {X Y : Arr} (h : HLt X Y) : v _ X.2 < v _ Y.2 := by
  have one : ∀ {X Y : Arr}, HRed X Y → v _ X.2 < v _ Y.2 := by rintro X Y ⟨h0, n, rfl⟩; exact (h2 _ _).trans_lt (h1 _ _ h0 n)
  induction h with
  | single h => exact one h
  | tail _ h ih => exact ih.trans (one h)

lemma type_le_of_values {C : Set Ord} {κ : Ord} (hκ : HasType (fun x y : C => x < y) κ) (lt : ∀ {X Y : Arr}, HLt X Y → v _ X.2 < v _ Y.2) (mem : ∀ X : Arr, v _ X.2 ∈ C) :
    type HunAll ≤ κ := hasType_le (hasType_type HunAll) hκ (fun X => ⟨v _ X.1.2, mem X.1⟩) fun _ _ h => lt h

lemma below_seeds (lt : ∀ {X Y : Arr}, HLt X Y → v _ X.2 < v _ Y.2) {y : Ord} (hy : ∀ N, v N (seed N) ≤ y) {X : Arr} (hX : Hun X) : v _ X.2 < y :=
  (lt ((PatMat.hun_le_iff hX).1 le_rfl)).trans_le (hy _)

lemma type_lt_of_values {C : Set Ord} {κ : Ord} (hκ : HasType (fun x y : C => x < y) κ) (lt : ∀ {X Y : Arr}, HLt X Y → v _ X.2 < v _ Y.2) (mem : ∀ X : Arr, v _ X.2 ∈ C)
    {y : Ord} (yC : y ∈ C) (hy : ∀ N, v N (seed N) ≤ y) : type HunAll < κ := by
  have e : type (Sum.Lex HunAll (emptyRelation : PUnit.{1} → PUnit.{1} → Prop)) = type HunAll + 1 :=
    (type_sum_lex _ _).trans (congrArg (type HunAll + ·) (type_eq_one_of_unique _))
  let u : {X : Arr // Hun X} ⊕ PUnit.{1} → C := Sum.elim (fun X => ⟨v _ X.1.2, mem X.1⟩) fun _ => ⟨y, yC⟩
  refine (lt_add_one _).trans_le (e ▸ hasType_le (hasType_type (Sum.Lex HunAll emptyRelation)) hκ u fun a b h => ?_)
  cases h with
  | inl h => exact lt h
  | inr h => exact h.elim
  | sep X _ => exact below_seeds lt hy X.2

end Values

/-! ### Values with addition -/

/-- The proof of `PatMat.Add.core_rz`, for the core of R_ω. -/
theorem copy_rz {N L : ℕ} {a : ℕ → ℕ → ℕ} {f : ℕ → Ord} (K1 : 1 ∈ K) (hK : ∀ k < N, k ∈ K) (hf : Rz (Q true) N a L f) :
    ∃ f', Rz (Q true) N a L f' ∧ ∀ i < L, f' i ≤ f i ∧ f' i ∈ CoreK true K := by
  classical
  have sp : ∀ i, ∃ d, i < L → d + PatMat.Add.last (f i) = f i := fun i => by
    by_cases h : i < L
    · obtain ⟨d, hd⟩ := PatMat.Add.last_split (hf.1 i h); exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose d hd using sp
  let la : Ord → Ord := PatMat.Add.last
  let w : ℕ → ℕ → Ord := fun i j => la (f i) + (f j - f i)
  let S : Finset Ord := {0} ∪ (Finset.range L).image f ∪ (Finset.range L).image d ∪ (Finset.range L).image (fun i => la (f i)) ∪ (Finset.range L ×ˢ Finset.range L).image fun q => w q.1 q.2
  have s0 : (0 : Ord) ∈ S := by simp only [S, Finset.mem_union, Finset.mem_singleton]; exact .inl (.inl (.inl (.inl trivial)))
  have sf : ∀ i < L, f i ∈ S := fun i hi => by simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact .inl (.inl (.inl (.inr ⟨i, hi, rfl⟩)))
  have sd : ∀ i < L, d i ∈ S := fun i hi => by simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact .inl (.inl (.inr ⟨i, hi, rfl⟩))
  have sl : ∀ i < L, la (f i) ∈ S := fun i hi => by simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact .inl (.inr ⟨i, hi, rfl⟩)
  have sv : ∀ i < L, ∀ j < L, w i j ∈ S := fun i hi j hj => by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact .inr ⟨(i, j), ⟨hi, hj⟩, rfl⟩
  obtain ⟨g, cp⟩ := exists_copy true K S
  have pos : ∀ x ∈ S, x ≠ 0 → g x ≠ 0 := fun x hx h => (zero_le.trans_lt (cp.mono 0 s0 x hx (pos_iff_ne_zero.2 h))).ne'
  have l0 : ∀ i < L, g (la (f i)) ≠ 0 := fun i hi => pos _ (sl i hi) (PatMat.Add.last_ne (hf.1 i hi))
  have pr : ∀ i < L, IsPrincipal (· + ·) (g (la (f i))) := fun i hi x y hx hy => by
    by_contra c
    have c' : g (la (f i)) ≤ x + y := not_lt.1 c
    obtain ⟨u, v, hu, hv, e⟩ := cp.split rfl _ (sl i hi) ⟨x, g (la (f i)) - x, hx, (Ordinal.sub_le.2 c').trans_lt hy, Ordinal.add_sub_cancel_of_le hx.le⟩
    exact (PatMat.Add.last_principal (hf.1 i hi) hu hv).ne e
  have ga : ∀ i < L, g (d i) + g (la (f i)) = g (f i) := fun i hi => cp.add rfl _ (sd i hi) _ (sl i hi) _ (sf i hi) (hd i hi)
  have gl : ∀ i < L, PatMat.Add.last (g (f i)) = g (la (f i)) := fun i hi => by rw [← ga i hi, PatMat.Add.last_add (l0 i hi)]; exact PatMat.Add.last_of_principal (l0 i hi) (pr i hi)
  refine ⟨fun i => g (f i), ⟨fun i hi => pos _ (sf i hi) (hf.1 i hi), fun i j h hj => cp.mono _ (sf i (h.trans hj)) _ (sf j hj) (hf.2.1 i j h hj), fun k k1 k2 i j hj h => ?_⟩,
    fun i hi => ⟨cp.down _ (sf i hi), cp.mem _ (sf i hi)⟩⟩
  have hi := h.lt.trans hj
  have t := hf.2.2 k k1 k2 i j hj h
  have lt := cp.mono _ (sf i hi) _ (sf j hj) (PatMat.Add.T_lt t)
  refine T_intro k1 ⟨lt, ?_⟩ (fun h2 => ?_) fun h3 => ?_
  · have e1 : d i + w i j = f j := by
      change d i + (PatMat.Add.last (f i) + (f j - f i)) = f j
      rw [← add_assoc, hd i hi, Ordinal.add_sub_cancel_of_le (PatMat.Add.T_lt t).le]
    have e2 := cp.add rfl _ (sd i hi) _ (sv i hi j hj) _ (sf j hj) e1
    have e3 : g (la (f i)) + (g (f j) - g (f i)) = g (w i j) := by rw [← add_right_inj (g (d i)), ← add_assoc, ga i hi, Ordinal.add_sub_cancel_of_le lt.le, e2]
    rw [gl i hi, e3]
    exact cp.row _ (sl i hi) _ (sv i hi j hj) 1 K1 le_rfl (PatMat.Add.T_one k1 t).2
  · rw [gl i hi, gl j hj]; exact cp.mono _ (sl i hi) _ (sl j hj) (PatMat.Add.T_last h2 t)
  · rw [gl i hi, gl j hj]; exact cp.row _ (sl i hi) _ (sl j hj) (k - 1) (hK _ (by omega)) (by omega) (PatMat.Add.T_row h3 t)

lemma addVal_mem {N : ℕ} (K1 : 1 ∈ K) (hK : ∀ k < N, k ∈ K) (M : Mx N) : addVal (Q true) M ∈ CoreK true K := by
  by_cases hM : M = []
  · rw [addVal, if_pos hM]
    obtain ⟨g, cp⟩ := exists_copy true K {0}
    have h := cp.mem 0 (by simp)
    rwa [le_antisymm (cp.down 0 (by simp)) zero_le] at h
  · have hl := List.length_pos_iff.2 hM
    obtain ⟨f, hf, e⟩ := PatMat.Add.addVal_spec (hQ true) trivial (fun _ _ _ => trivial) M hM
    obtain ⟨f', hf', H⟩ := copy_rz K1 hK hf
    obtain ⟨h2, h3⟩ := H (M.length - 1) (by omega)
    rwa [le_antisymm (h2.trans_eq e) (PatMat.Add.addVal_le M hM hf')] at h3

lemma addVal_strip {N : ℕ} (M : Mx N) : addVal (Q true) (strip M).2 ≤ addVal (Q true) M := by
  have s := PatMat.strip_sm M
  by_cases hM : M = []
  · rw [addVal, if_pos (by by_contra c; exact s.ne c hM)]; exact zero_le
  · have hM' : (strip M).2 ≠ [] := s.symm.ne hM
    obtain ⟨f, hf, e⟩ := PatMat.Add.addVal_spec (hQ true) trivial (fun _ _ _ => trivial) M hM
    rw [← e, ← s.1]
    refine PatMat.Add.addVal_le _ hM' ?_
    have en : ent (strip M).2 = ent M := funext fun p => funext fun m => s.2 p m
    rw [en, s.1]
    exact ⟨hf.1, hf.2.1, fun k k1 k2 => hf.2.2 k k1 (k2.trans (PatMat.rows_le M))⟩

lemma addVal_hlt {X Y : Arr} : HLt X Y → addVal (Q true) X.2 < addVal (Q true) Y.2 :=
  value_lt (v := fun _ M => addVal (Q true) M) (fun _ M hM n => PatMat.Add.addVal_expand (hQ true) trivial (fun _ _ _ => trivial) M hM n) fun _ M => addVal_strip M

/-! ### Values without addition -/

lemma val_mem {N : ℕ} (hK : ∀ k ≤ N, k ∈ K) (M : Mx N) : PatMat.val M ∈ CoreK false K := by
  classical
  obtain ⟨f, hf, h⟩ := PatMat.exists_cov M
  obtain ⟨g, cp⟩ := exists_copy false K (insert (PatMat.val M) ((Finset.range M.length).image f))
  have m0 : PatMat.val M ∈ insert (PatMat.val M) ((Finset.range M.length).image f) := Finset.mem_insert_self _ _
  have mf : ∀ i < M.length, f i ∈ insert (PatMat.val M) ((Finset.range M.length).image f) := fun i hi =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_range.2 hi))
  have le : PatMat.val M ≤ g (PatMat.val M) := PatMat.val_le M (f := g ∘ f) ⟨fun i j ij hj => cp.mono _ (mf i (ij.trans hj)) _ (mf j hj) (hf.1 i j ij hj),
    fun k k1 k2 i j hj a => cp.row _ (mf i (a.lt.trans hj)) _ (mf j hj) k (hK k k2) k1 (hf.2 k k1 k2 i j hj a)⟩ fun i hi => cp.mono _ (mf i hi) _ m0 (h i hi)
  have := cp.mem _ m0
  rwa [le_antisymm (cp.down _ m0) le] at this

lemma val_strip {N : ℕ} (M : Mx N) : PatMat.val (strip M).2 ≤ PatMat.val M := by
  have s := PatMat.strip_sm M
  obtain ⟨f, hf, h⟩ := PatMat.exists_cov M
  have en : ent (strip M).2 = ent M := funext fun p => funext fun m => s.2 p m
  refine PatMat.val_le _ (f := f) ?_ fun i hi => h i (s.1 ▸ hi)
  rw [en, s.1]
  exact ⟨hf.1, fun k k1 k2 => hf.2 k k1 (k2.trans (PatMat.rows_le M))⟩

lemma val_hlt {X Y : Arr} : HLt X Y → PatMat.val X.2 < PatMat.val Y.2 :=
  value_lt (v := fun _ M => PatMat.val M) (fun _ M hM n => PatMat.val_expand_lt M hM n) fun _ M => val_strip M

/-! ### One point above all values -/

/-- Three points of the core, each ≤ₖ the later ones for all k. -/
theorem triple (plus : Bool) : ∃ x ∈ Core plus, ∃ y ∈ Core plus, ∃ z ∈ Core plus, x < y ∧ y < z ∧ ∀ k, 1 ≤ k → Q plus k x y ∧ Q plus k y z := by
  obtain ⟨a, -, ha⟩ := exists_reflecting_above (Q plus) (fun _ => True) plus 0
  obtain ⟨b, ab, hb⟩ := exists_reflecting_above (Q plus) (fun _ => True) plus a
  obtain ⟨c, bc, hc⟩ := exists_reflecting_above (Q plus) (fun _ => True) plus b
  obtain ⟨g, cp⟩ := exists_copy plus Set.univ {a, b, c}
  have ma : a ∈ ({a, b, c} : Finset Ord) := by simp
  have mb : b ∈ ({a, b, c} : Finset Ord) := by simp
  have mc : c ∈ ({a, b, c} : Finset Ord) := by simp
  exact ⟨_, cp.mem a ma, _, cp.mem b mb, _, cp.mem c mc, cp.mono a ma b mb ab, cp.mono b mb c mc bc, fun k k1 =>
    ⟨cp.row a ma b mb k trivial k1 (presenting_row_of_closed (hQ plus) ab.le ha hb k1 trivial), cp.row b mb c mc k trivial k1 (presenting_row_of_closed (hQ plus) bc.le hb hc k1 trivial)⟩⟩

lemma pairs {i j : ℕ} (h : i < j) (hj : j < 2) : i = 0 ∧ j = 1 := by omega

theorem seed_add : ∃ y ∈ Core true, ∀ N, addVal (Q true) (seed N) ≤ y := by
  obtain ⟨x, -, y, hy, z, -, xy, yz, r⟩ := triple true
  have px := PatMat.Add.principal_of_row (hQ true) trivial (r 1 le_rfl).1 xy
  have py := PatMat.Add.principal_of_row (hQ true) trivial (r 1 le_rfl).2 yz
  have lx := PatMat.Add.last_of_principal px.1 px.2
  have ly := PatMat.Add.last_of_principal py.1 py.2
  refine ⟨y, hy, fun N => PatMat.Add.addVal_le (seed N) (by simp [seed]) (f := fun i => if i = 0 then x else y) ⟨fun i _ => ?_, fun i j ij hj => ?_, fun k k1 _ i j hj a => ?_⟩⟩
  · by_cases h : i = 0 <;> simp only [h, if_true, if_false] <;> first | exact px.1 | exact py.1
  · obtain ⟨rfl, rfl⟩ := pairs ij hj; exact xy
  · obtain ⟨rfl, rfl⟩ := pairs a.lt hj
    refine T_intro k1 ⟨xy, ?_⟩ (fun _ => ?_) fun h3 => ?_ <;> simp only [if_true, one_ne_zero, if_false, lx, ly]
    · rw [Ordinal.add_sub_cancel_of_le xy.le]; exact (r 1 le_rfl).1
    · exact xy
    · exact (r (k - 1) (by omega)).1

theorem seed_pure : ∃ z ∈ Core false, ∀ N, PatMat.val (seed N) ≤ z := by
  obtain ⟨x, -, y, -, z, hz, xy, yz, r⟩ := triple false
  refine ⟨z, hz, fun N => PatMat.val_le (seed N) (f := fun i => if i = 0 then x else y) ⟨fun i j ij hj => ?_, fun k k1 _ i j hj a => ?_⟩ fun i _ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := pairs ij hj; exact xy
  · obtain ⟨rfl, rfl⟩ := pairs a.lt hj; exact (r k k1).1
  · by_cases h : i = 0 <;> simp only [h, if_true, if_false] <;> first | exact xy.trans yz | exact yz

/-! ### The statements -/

/-- **The order type of Hunter's set is smaller than that of the core of R_ω.** -/
theorem type_lt_core (plus : Bool) {κ : Ord} (hκ : HasType (fun x y : Core plus => x < y) κ) : type HunAll < κ := by
  cases plus with
  | true => obtain ⟨y, hy, h⟩ := seed_add; exact type_lt_of_values (v := fun _ M => addVal (Q true) M) hκ addVal_hlt (fun X => addVal_mem (Set.mem_univ 1) (fun _ _ => Set.mem_univ _) X.2) hy h
  | false => obtain ⟨y, hy, h⟩ := seed_pure; exact type_lt_of_values (v := fun _ M => PatMat.val M) hκ val_hlt (fun X => val_mem (fun _ _ => trivial) X.2) hy h

theorem type_le_coreFin (plus : Bool) {κ : Ord} (hκ : HasType (fun x y : CoreFin plus => x < y) κ) : type HunAll ≤ κ := by
  cases plus with
  | true => exact type_le_of_values (v := fun _ M => addVal (Q true) M) hκ addVal_hlt fun X => ⟨X.1 + 1, addVal_mem (by simp) (fun k hk => by simp only [Set.mem_setOf_eq]; omega) X.2⟩
  | false => exact type_le_of_values (v := fun _ M => PatMat.val M) hκ val_hlt fun X => ⟨X.1, val_mem (fun k hk => hk) X.2⟩

/-- **The order type of Hunter's set is at most the supremum of the order types of the cores of Rₙ⁺.** -/
theorem type_le_sup_core : type HunAll ≤ ⨆ n, canonicalCoreType n true := by
  rw [PatMat.type_all]
  refine Ordinal.iSup_le fun N => ?_
  rcases Nat.lt_or_ge N 2 with h | h
  · exact (PatMat.type_mono h).le.trans ((PatMat.Add.type_std_le_core 1 le_rfl).trans (Ordinal.le_iSup (fun n => canonicalCoreType n true) 1))
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact (PatMat.Add.type_std_le_core n (by omega)).trans (Ordinal.le_iSup (fun n => canonicalCoreType n true) n)

theorem types : Types := by
  refine ⟨⟨_, matAll_type, fun _ h => hasType_unique h matAll_type⟩, fun plus => ⟨?_, ?_⟩⟩
  · obtain ⟨κ, h⟩ := type_of_small (CoreK plus Set.univ); exact ⟨κ, h, fun _ h' => hasType_unique h' h⟩
  · obtain ⟨κ, h⟩ := type_of_small (CoreFin plus); exact ⟨κ, h, fun _ h' => hasType_unique h' h⟩

theorem allRows : AllRows := fun plus => let ⟨κ, h, _⟩ := (types.2 plus).1; ⟨_, κ, matAll_type, h, type_lt_core plus h⟩

theorem finRows : FinRows := fun plus => let ⟨κ, h, _⟩ := (types.2 plus).2; ⟨_, κ, matAll_type, h, type_le_coreFin plus h⟩

theorem belowOnePoint : BelowOnePoint := by
  intro plus
  cases plus with
  | true =>
    obtain ⟨y, hy, h⟩ := seed_add
    exact ⟨y, hy, fun A => addVal (Q true) (matAllIso.symm A).1.2, fun A B l => addVal_hlt (matAllIso.symm.map_rel_iff.2 l), fun A => ⟨addVal_mem (Set.mem_univ 1) (fun _ _ => Set.mem_univ _) _,
      below_seeds (v := fun _ M => addVal (Q true) M) addVal_hlt h (matAllIso.symm A).2⟩⟩
  | false =>
    obtain ⟨y, hy, h⟩ := seed_pure
    exact ⟨y, hy, fun A => PatMat.val (matAllIso.symm A).1.2, fun A B l => val_hlt (matAllIso.symm.map_rel_iff.2 l), fun A => ⟨val_mem (fun _ _ => trivial) _,
      below_seeds (v := fun _ M => PatMat.val M) val_hlt h (matAllIso.symm A).2⟩⟩

theorem allOrders : AllOrders := ⟨_, matAll_type, fun _ h => type_le_sup_core.trans (Ordinal.iSup_le fun n => h n _ (Strength.core_type n))⟩

/-- **All statements of `RoadRomegaPlain`.** -/
theorem romega : Results := ⟨types, allRows, belowOnePoint, finRows, allOrders⟩

end LogicUnity.Romega

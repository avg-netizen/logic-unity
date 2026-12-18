import LogicUnity.CrossRepo.JointPinsLos
import LogicUnity.CrossRepo.SubtleOmegaGame

/-! Measure-one sets of sequences, and values of the elements of the iterated ultrapower.

`AE M T`: the set `T` of sequences `ℕ → Ω` contains every sequence whose first `N` values lie
in some set of `N`-tuples of measure one.  Sets with finite support are decided (`supp_dich`),
finitely many measure-one sets have a measure-one intersection, and countably many have a
common point (`fusion`).

`val p s`: the value at the sequence `s` of a fixed representative of `p`.  Order and equality
of elements are decided almost everywhere (`lt_iff_ae`, `eq_iff_ae`), so for almost every `s`
the map `val · s` keeps the order of any finite list of elements (`mono_ae`).  The clauses of
the image system that speak only about order are invariant under such maps. -/

namespace LogicUnity.CrossRepo.CompletionLos

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.JointPins (cls)

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] {M : NormalMeasure Ω}

local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ### Measure-one sets of sequences -/

/-- A finite tuple padded to a sequence. -/
def pad (d : Ω) {N : ℕ} (xs : Fin N → Ω) (i : ℕ) : Ω := if h : i < N then xs ⟨i, h⟩ else d

theorem pad_agree (d : Ω) {N : ℕ} (xs : Fin N → Ω) (i : Fin N) : pad d xs i = xs i := by
  simp [pad, i.isLt]

def AE (M : NormalMeasure Ω) (T : Set (ℕ → Ω)) : Prop :=
  ∃ N, prodMem M N {xs | ∀ s : ℕ → Ω, (∀ i : Fin N, s i = xs i) → s ∈ T}

/-- `T` depends only on the first `N` values. -/
def Supp (N : ℕ) (T : Set (ℕ → Ω)) : Prop :=
  ∀ s s' : ℕ → Ω, (∀ i < N, s i = s' i) → s ∈ T → s' ∈ T

theorem Supp.compl {N : ℕ} {T : Set (ℕ → Ω)} (h : Supp N T) : Supp N Tᶜ :=
  fun s s' a hs hs' => hs (h s' s (fun i hi => (a i hi).symm) hs')

theorem Supp.mono {N N' : ℕ} {T : Set (ℕ → Ω)} (h : Supp N T) (le : N ≤ N') : Supp N' T :=
  fun s s' a => h s s' fun i hi => a i (hi.trans_le le)

theorem AE.mono {T T' : Set (ℕ → Ω)} (h : AE M T) (sub : T ⊆ T') : AE M T' := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, prodMem_mono M ?_ hN⟩
  intro xs hx s a
  exact sub (hx s a)

theorem raise {T : Set (ℕ → Ω)} {N N' : ℕ} (le : N ≤ N')
    (h : prodMem M N {xs | ∀ s : ℕ → Ω, (∀ i : Fin N, s i = xs i) → s ∈ T}) :
    prodMem M N' {xs | ∀ s : ℕ → Ω, (∀ i : Fin N', s i = xs i) → s ∈ T} := by
  refine prodMem_mono M ?_ ((prodMem_lift_iff M le).mpr h)
  intro xs hx s a
  exact hx s fun i => a (Fin.castLE le i)

theorem AE.inter {T T' : Set (ℕ → Ω)} (h : AE M T) (h' : AE M T') : AE M (T ∩ T') := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  refine ⟨max N N', prodMem_mono M (fun xs hx s a => ⟨hx.1 s a, hx.2 s a⟩)
    (prodMem_inter M (raise (le_max_left _ _) hN) (raise (le_max_right _ _) hN'))⟩

theorem ae_univ : AE M (Set.univ : Set (ℕ → Ω)) :=
  ⟨0, prodMem_mono M (fun _ _ _ _ => trivial) (prodMem_univ M 0)⟩

theorem ae_of_forall {T : Set (ℕ → Ω)} (h : ∀ s, s ∈ T) : AE M T :=
  ae_univ.mono fun s _ => h s

theorem AE.nonempty {T : Set (ℕ → Ω)} (h : AE M T) : T.Nonempty := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨xs, hxs⟩ := prodMem_nonempty M hN
  exact ⟨pad d xs, hxs _ (pad_agree d xs)⟩

theorem AE.not_compl {T : Set (ℕ → Ω)} (h : AE M T) (h' : AE M Tᶜ) : False := by
  obtain ⟨s, hs, hs'⟩ := (h.inter h').nonempty
  exact hs' hs

theorem ae_of_at {N : ℕ} {T : Set (ℕ → Ω)} (hS : Supp N T) (d : Ω)
    (h : prodMem M N {xs | pad d xs ∈ T}) : AE M T :=
  ⟨N, prodMem_mono M (fun xs hx s a =>
    hS _ s (fun i hi => (pad_agree d xs ⟨i, hi⟩).trans (a ⟨i, hi⟩).symm) hx) h⟩

theorem AE.at {N : ℕ} {T : Set (ℕ → Ω)} (h : AE M T) (hS : Supp N T) (d : Ω) :
    prodMem M N {xs | pad d xs ∈ T} := by
  obtain ⟨N', hN'⟩ := h
  have big := raise (le_max_right N N') hN'
  refine (prodMem_lift_iff M (le_max_left N N')).mp (prodMem_mono M (fun xs hx => ?_) big)
  have m : pad d xs ∈ T := hx _ (pad_agree d xs)
  refine hS _ _ (fun i hi => ?_) m
  have e1 := pad_agree d xs (Fin.castLE (le_max_left N N') ⟨i, hi⟩)
  have e2 := pad_agree d (xs ∘ Fin.castLE (le_max_left N N')) ⟨i, hi⟩
  exact e1.trans e2.symm

/-- **A set with finite support is decided.** -/
theorem supp_dich {N : ℕ} {T : Set (ℕ → Ω)} (hS : Supp N T) : AE M T ∨ AE M Tᶜ := by
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  by_cases h : prodMem M N {xs | pad d xs ∈ T}
  · exact Or.inl (ae_of_at hS d h)
  · exact Or.inr (ae_of_at hS.compl d
      (prodMem_mono M (fun _ hx => hx) ((prodMem_compl_iff M).mpr h)))

theorem ae_of_not {N : ℕ} {T : Set (ℕ → Ω)} (hS : Supp N T) (h : ¬ AE M Tᶜ) : AE M T := by
  rcases supp_dich (M := M) hS with a | a
  · exact a
  · exact absurd a h

theorem AE.list {ι : Type*} (L : List ι) (T : ι → Set (ℕ → Ω)) (h : ∀ i ∈ L, AE M (T i)) :
    AE M {s | ∀ i ∈ L, s ∈ T i} := by
  induction L with
  | nil => exact ae_of_forall fun s i hi => by simp at hi
  | cons a L ih =>
    refine ((h a (by simp)).inter (ih fun i hi => h i (by simp [hi]))).mono ?_
    rintro s ⟨h1, h2⟩ i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h1
    · exact h2 i hi

/-- A function to `ℕ` with finite support is constant almost everywhere. -/
theorem ae_nat_const {N : ℕ} (g : (ℕ → Ω) → ℕ)
    (hg : ∀ s s' : ℕ → Ω, (∀ i < N, s i = s' i) → g s = g s') : ∃ n, AE M {s | g s = n} := by
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨n, hn⟩ := prodMem_nat_const M (n := N) fun xs => g (pad d xs)
  exact ⟨n, ae_of_at (fun s s' a (e : g s = n) => show g s' = n from (hg s s' a) ▸ e) d hn⟩

/-- **Countably many measure-one sets have a common point.** -/
theorem fusion (T : ℕ → Set (ℕ → Ω)) (h : ∀ k, AE M (T k)) : ∃ s, ∀ k, s ∈ T k := by
  classical
  choose N hN using h
  obtain ⟨x₀⟩ := nonempty_of_normalMeasure M
  let S : (k : ℕ) → Set (Fin (N k) → Ω) := fun k =>
    {xs | ∀ s : ℕ → Ω, (∀ i : Fin (N k), s i = xs i) → s ∈ T k}
  let State (m : ℕ) := {p : ℕ → Ω // ∀ k, tailMem M m p (S k)}
  let step : ∀ (m : ℕ) (s : State m), {s' : State (m + 1) // ∀ j < m, s'.1 j = s.1 j} :=
    fun m s => by
      have hcap : (⋂ k, {x : Ω | tailMem M (m + 1) (Function.update s.1 m x) (S k)}) ∈ M.U :=
        M.countable _ (fun k => tailMem_step M m s.1 (S k) (s.2 k))
      have hne := M.U.nonempty_of_mem hcap
      exact ⟨⟨Function.update s.1 m hne.choose,
        fun k => Set.mem_iInter.mp hne.choose_spec k⟩,
        fun j hj => Function.update_of_ne (ne_of_lt hj) hne.choose s.1⟩
  let seq : ∀ m : ℕ, State m := Nat.rec ⟨fun _ => x₀, hN⟩ (fun m s => (step m s).1)
  have hseq_agree : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ j < m₁, (seq m₂).1 j = (seq m₁).1 j := by
    intro m₁ m₂ hle
    induction hle with
    | refl => intro _ _; rfl
    | @step m₂ hle ih =>
      intro j hj
      exact ((step m₂ (seq m₂)).2 j (lt_of_lt_of_le hj hle)).trans (ih j hj)
  let a : ℕ → Ω := fun m => (seq (m + 1)).1 m
  have ha_agree : ∀ (m : ℕ) (j : ℕ), j < m → a j = (seq m).1 j := fun m j hj =>
    (hseq_agree (Nat.succ_le_of_lt hj) j (Nat.lt_succ_self j)).symm
  refine ⟨a, fun k => ?_⟩
  have htail : tailMem M (N k) a (S k) :=
    (tailMem_agree M (N k) (fun j hj => (ha_agree (N k) j hj).symm)).mp ((seq (N k)).2 k)
  exact (tailMem_of_le M a (S k) le_rfl).mp htail a fun _ => rfl

/-! ### Values of elements -/

noncomputable def rep (p : IterUlt M) : PreUlt Ω := (Quotient.exists_rep p).choose

theorem rep_spec (p : IterUlt M) : IterUlt.mk (M := M) (rep p) = p :=
  (Quotient.exists_rep p).choose_spec

/-- The value of `p` at a sequence. -/
noncomputable def val (p : IterUlt M) (s : ℕ → Ω) : Ω := (rep p).fn fun i => s i

theorem val_congr (p : IterUlt M) {s s' : ℕ → Ω} (a : ∀ i < (rep p).arity, s i = s' i) :
    val p s = val p s' := by
  unfold val
  congr 1
  funext i
  exact a i i.isLt

theorem fn_agree {N K : ℕ} (le : N ≤ K) (g : (Fin N → Ω) → Ω) {s : ℕ → Ω} {xs : Fin K → Ω}
    (a : ∀ i : Fin K, s i = xs i) : g (fun i : Fin N => s i) = liftFn le g xs := by
  unfold liftFn
  congr 1
  funext i
  exact a (Fin.castLE le i)

theorem lt_iff_ae (p q : IterUlt M) : p < q ↔ AE M {s | val p s < val q s} := by
  let N := max (rep p).arity (rep q).arity
  have ha : (rep p).arity ≤ N := le_max_left _ _
  have hb : (rep q).arity ≤ N := le_max_right _ _
  have key : p < q ↔ prodMem M N {xs | liftFn ha (rep p).fn xs < liftFn hb (rep q).fn xs} := by
    conv_lhs => rw [← rep_spec p, ← rep_spec q]
    exact (IterUlt.mk_lt_iff _ _).trans (PreUlt.lt_iff_at M _ _ ha hb)
  rw [key]
  constructor
  · intro h
    refine ⟨N, prodMem_mono M (fun xs hx s a => ?_) h⟩
    change val p s < val q s
    unfold val
    rw [fn_agree ha (rep p).fn a, fn_agree hb (rep q).fn a]
    exact hx
  · rintro ⟨N', hN'⟩
    have big := raise (le_max_right N N') hN'
    refine (prodMem_lift_iff M (le_max_left N N')).mp (prodMem_mono M (fun xs hx => ?_) big)
    obtain ⟨d⟩ := nonempty_of_normalMeasure M
    have m : val p (pad d xs) < val q (pad d xs) := hx _ (pad_agree d xs)
    unfold val at m
    rw [fn_agree (ha.trans (le_max_left N N')) (rep p).fn (pad_agree d xs),
      fn_agree (hb.trans (le_max_left N N')) (rep q).fn (pad_agree d xs)] at m
    exact m

theorem eq_iff_ae (p q : IterUlt M) : p = q ↔ AE M {s | val p s = val q s} := by
  let N := max (rep p).arity (rep q).arity
  have ha : (rep p).arity ≤ N := le_max_left _ _
  have hb : (rep q).arity ≤ N := le_max_right _ _
  have key : p = q ↔ prodMem M N {xs | liftFn ha (rep p).fn xs = liftFn hb (rep q).fn xs} := by
    conv_lhs => rw [← rep_spec p, ← rep_spec q]
    exact (IterUlt.mk_eq_iff _ _).trans (PreUlt.equiv_iff_at M _ _ ha hb)
  rw [key]
  constructor
  · intro h
    refine ⟨N, prodMem_mono M (fun xs hx s a => ?_) h⟩
    change val p s = val q s
    unfold val
    rw [fn_agree ha (rep p).fn a, fn_agree hb (rep q).fn a]
    exact hx
  · rintro ⟨N', hN'⟩
    have big := raise (le_max_right N N') hN'
    refine (prodMem_lift_iff M (le_max_left N N')).mp (prodMem_mono M (fun xs hx => ?_) big)
    obtain ⟨d⟩ := nonempty_of_normalMeasure M
    have m : val p (pad d xs) = val q (pad d xs) := hx _ (pad_agree d xs)
    unfold val at m
    rw [fn_agree (ha.trans (le_max_left N N')) (rep p).fn (pad_agree d xs),
      fn_agree (hb.trans (le_max_left N N')) (rep q).fn (pad_agree d xs)] at m
    exact m

theorem val_cls {N : ℕ} (g : (Fin N → Ω) → Ω) :
    AE M {s | val (cls M N g) s = g fun i => s i} := by
  let p : IterUlt M := cls M N g
  let K := max (rep p).arity N
  have ha : (rep p).arity ≤ K := le_max_left _ _
  have hb : N ≤ K := le_max_right _ _
  have e : IterUlt.mk (M := M) (rep p) = IterUlt.mk ⟨N, g⟩ := rep_spec p
  have h := (PreUlt.equiv_iff_at M (rep p) ⟨N, g⟩ ha hb).mp ((IterUlt.mk_eq_iff _ _).mp e)
  refine ⟨K, prodMem_mono M (fun xs hx s a => ?_) h⟩
  change val p s = g fun i => s i
  unfold val
  rw [fn_agree ha (rep p).fn a, fn_agree hb g a]
  exact hx

/-- The element given by a function of the first `N` values. -/
noncomputable def ofFn (M : NormalMeasure Ω) (N : ℕ) (d : Ω) (g : (ℕ → Ω) → Ω) : IterUlt M :=
  cls M N fun xs => g (pad d xs)

theorem val_ofFn {N : ℕ} (d : Ω) {g : (ℕ → Ω) → Ω}
    (hg : ∀ s s' : ℕ → Ω, (∀ i < N, s i = s' i) → g s = g s') :
    AE M {s | val (ofFn M N d g) s = g s} := by
  refine (val_cls (M := M) fun xs : Fin N → Ω => g (pad d xs)).mono fun s hs => ?_
  change val (ofFn M N d g) s = g s
  rw [show val (ofFn M N d g) s = g (pad d fun i : Fin N => s i) from hs]
  exact hg _ _ fun i hi => pad_agree d (fun i : Fin N => s i) ⟨i, hi⟩

/-! ### Maps that keep the order of a list -/

/-- `φ` keeps the order on the members of `A`. -/
def Keeps {α β : Type*} [LinearOrder α] [LinearOrder β] (A : List α) (φ : α → β) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, (p < q ↔ φ p < φ q)

theorem pair_ae (p q : IterUlt M) : AE M {s | p < q ↔ val p s < val q s} := by
  rcases lt_trichotomy p q with h | h | h
  · exact ((lt_iff_ae p q).mp h).mono fun s hs => ⟨fun _ => hs, fun _ => h⟩
  · exact ((eq_iff_ae p q).mp h).mono fun s (hs : val p s = val q s) =>
      ⟨fun l => absurd h l.ne, fun l => absurd hs l.ne⟩
  · exact ((lt_iff_ae q p).mp h).mono fun s (hs : val q s < val p s) =>
      ⟨fun l => absurd l (lt_asymm h), fun l => absurd l (lt_asymm hs)⟩

/-- **Almost every sequence keeps the order of a finite list of elements.** -/
theorem mono_ae (A : List (IterUlt M)) : AE M {s | Keeps A (val · s)} :=
  AE.list A _ fun p _ => AE.list A (fun q => {s | p < q ↔ val p s < val q s}) fun q _ => pair_ae p q

section Invariance

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {A : List α} {φ : α → β}

theorem Keeps.inj (h : Keeps A φ) {p q : α} (hp : p ∈ A) (hq : q ∈ A) (e : φ p = φ q) : p = q := by
  rcases lt_trichotomy p q with l | l | l
  · exact absurd ((h p hp q hq).mp l) e.not_lt
  · exact l
  · exact absurd ((h q hq p hp).mp l) e.not_gt

theorem Keeps.sub {B : List α} (h : Keeps A φ) (sub : ∀ x ∈ B, x ∈ A) : Keeps B φ :=
  fun p hp q hq => h p (sub p hp) q (sub q hq)

theorem Keeps.pairwise (h : Keeps A φ) {zs : List α} (sub : ∀ x ∈ zs, x ∈ A) :
    (zs.map φ).Pairwise (· < ·) ↔ zs.Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact List.Pairwise.iff_of_mem fun {a b} ha hb => (h a (sub a ha) b (sub b hb)).symm

theorem Keeps.shape (h : Keeps A φ) {zs : List α} (sub : ∀ x ∈ zs, x ∈ A) (l : ℕ) :
    Shape (zs.map φ) l ↔ Shape zs l := by
  unfold ReflectionCompletion.ShapedFacts.Shape
  rw [h.pairwise sub, List.length_map]

theorem Keeps.reqAt (h : Keeps A φ) {xs us : List α} (sx : ∀ x ∈ xs, x ∈ A)
    (su : ∀ x ∈ us, x ∈ A) (l : ℕ) : ReqAt (xs.map φ) l (us.map φ) ↔ ReqAt xs l us := by
  unfold ReqAt
  rw [h.pairwise su, ← List.map_take, ← List.map_drop]
  simp only [ne_eq, List.map_eq_nil_iff, List.forall_mem_map]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun u hu => and_congr ?_ ?_))
  · exact forall₂_congr fun x hx => (h x (sx x (List.mem_of_mem_take hx)) u (su u hu)).symm
  · exact forall₂_congr fun x hx => (h u (su u hu) x (sx x (List.mem_of_mem_drop hx))).symm

/-- The part of `Answer` that speaks about order. -/
def Place (xs : List α) (l : ℕ) (us ys : List α) : Prop :=
  ys.length = us.length ∧ ys.Pairwise (· < ·) ∧
    ∀ y ∈ ys, (∀ x ∈ xs.dropLast, x < y) ∧ (∀ x ∈ xs.drop (2 * l), y < x)

theorem answer_iff (Low : Data α) (xs : List α) (l : ℕ) (us ys : List α) :
    Answer Low xs l us ys ↔ Place xs l us ys ∧
      ∀ k, k < us.length → Low (kList xs us ys l k) (l + k + 1) :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

theorem Keeps.place (h : Keeps A φ) {xs us ys : List α} (sx : ∀ x ∈ xs, x ∈ A)
    (sy : ∀ x ∈ ys, x ∈ A) (l : ℕ) :
    Place (xs.map φ) l (us.map φ) (ys.map φ) ↔ Place xs l us ys := by
  unfold Place
  rw [h.pairwise sy, ← List.map_dropLast, ← List.map_drop]
  simp only [List.length_map, List.forall_mem_map]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun y hy => and_congr ?_ ?_))
  · exact forall₂_congr fun x hx => (h x (sx x (List.mem_of_mem_dropLast hx)) y (sy y hy)).symm
  · exact forall₂_congr fun x hx => (h y (sy y hy) x (sx x (List.mem_of_mem_drop hx))).symm

theorem kList_map (φ : α → β) (xs us ys : List α) (l k : ℕ) :
    kList (xs.map φ) (us.map φ) (ys.map φ) l k = (kList xs us ys l k).map φ := by
  simp [kList, List.map_take, List.map_drop, List.map_dropLast]

theorem fList_map (φ : α → β) (xs us ys : List α) (l : ℕ) :
    fList (xs.map φ) (us.map φ) (ys.map φ) l = (fList xs us ys l).map φ := by
  simp [fList, List.map_take, List.map_drop, List.map_dropLast]

end Invariance

end LogicUnity.CrossRepo.CompletionLos

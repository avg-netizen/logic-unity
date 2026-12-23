import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartStructure
import Mathlib.ModelTheory.Semantics

/-!
# The iterates of a structure with a measure on its own sets

* `below_seed`: an element below the seed i has a name with indices below i.
* `wellFounded`: if Ω and I are well-ordered and countably many sets of the measure have a common point, the
  iterate along I is well-ordered. `wellFounded_of_countable`: it suffices to look at countable parts of I.
* `los`: with definable choice a formula holds in the iterate exactly if it holds for almost all sample points;
  `ext_formula`, `const_formula`: the maps between the stages, and of Ω into each stage, are elementary.
* `Sect R a`, `Large R a`: the set with the name R at the indices a, and its image measure;
  `seed_mem_iff`: a later seed is in the set exactly if the set is large.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open MixedIter (srt srt_snoc Sup)
open Set FirstOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

namespace Measured
variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) {I : Type v} [LinearOrder I]

/-! ### Names of the elements below a seed -/

theorem el_congr {f g : (I → Ω) → Ω} (h : f = g) (hf : f ∈ M.names I) (hg : g ∈ M.names I) :
    M.el f hf = M.el g hg := by subst h; rfl

theorem below_aux (i : I) : ∀ (n : ℕ) (f : (Fin n → Ω) → Ω) (a : Fin n → I) (hf : f ∈ M.fn n),
    StrictMono a → M.el _ ⟨n, f, a, hf, rfl⟩ < M.seed i →
    ∃ (m : ℕ) (g : (Fin m → Ω) → Ω) (b : Fin m → I) (hg : g ∈ M.fn m), StrictMono b ∧ (∀ k, b k < i) ∧
      M.el _ ⟨n, f, a, hf, rfl⟩ = M.el _ ⟨m, g, b, hg, rfl⟩
  | 0, f, a, hf, ha, _ => ⟨0, f, a, hf, ha, fun k => k.elim0, rfl⟩
  | n+1, f, a, hf, ha, l => by
    by_cases h : a (Fin.last n) < i
    · exact ⟨n+1, f, a, hf, ha, fun k => (ha.monotone (Fin.le_last k)).trans_lt h, rfl⟩
    · obtain ⟨g, hg, press⟩ := M.press hf
      have e := M.el_eq (hf := ⟨n+1, f, a, hf, rfl⟩) (hg := ⟨n, g, a ∘ Fin.castSucc, hg, rfl⟩) |>.mpr
        (M.drop_last hf press ha (not_lt.mp h) (M.el_lt.mp l))
      obtain ⟨m, g', b, hg', hb, lt, e'⟩ := below_aux i n g (a ∘ Fin.castSucc) hg
        (ha.comp Fin.strictMono_castSucc) (e ▸ l)
      exact ⟨m, g', b, hg', hb, lt, e.trans e'⟩

/-- Every element has a name with increasing indices. -/
theorem name_increasing (p : M.Iter I) : ∃ (n : ℕ) (f : (Fin n → Ω) → Ω) (a : Fin n → I)
    (hf : f ∈ M.fn n), StrictMono a ∧ p = M.el _ ⟨n, f, a, hf, rfl⟩ := by
  obtain ⟨n, f, a, hf, e⟩ := M.nm_mem p
  let K := Finset.univ.image a
  let c := K.orderEmbOfFin rfl
  have ex (k : Fin n) : ∃ j, c j = a k := by
    have : a k ∈ range c := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem a (Finset.mem_univ k)
    exact this
  choose i hi using ex
  refine ⟨_, _, c, M.comp (g := fun k t => t (i k)) hf fun k => M.coord _, c.strictMono, ?_⟩
  refine (M.el_nm p).symm.trans (M.el_congr ?_ _ _)
  rw [e]
  funext s
  change f (s ∘ a) = f fun k => s (c (i k))
  simp only [hi]; rfl

/-- **An element below the seed i has a name with indices below i.** -/
theorem below_seed {p : M.Iter I} {i : I} (l : p < M.seed i) :
    ∃ (n : ℕ) (f : (Fin n → Ω) → Ω) (a : Fin n → I) (hf : f ∈ M.fn n), StrictMono a ∧ (∀ k, a k < i) ∧
      p = M.el _ ⟨n, f, a, hf, rfl⟩ := by
  obtain ⟨n, f, a, hf, ha, rfl⟩ := M.name_increasing p
  exact M.below_aux i n f a hf ha l

/-! ### Well-founded iterates -/

/-- **A sufficient condition.** -/
theorem wellFounded [WellFoundedLT Ω] [WellFoundedLT I] (hc : Common M.D) : WellFoundedLT (M.Iter I) := by
  refine ⟨RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun g => ?_⟩⟩
  have step (k : ℕ) : M.ae {s : I → Ω | M.nm (g (k+1)) s < M.nm (g k) s} := by
    have l : g (k+1) < g k := g.map_rel_iff.mpr (Nat.lt_succ_self k)
    rw [← M.el_nm (g (k+1)), ← M.el_nm (g k)] at l
    exact M.el_lt.mp l
  obtain ⟨s, hs⟩ := fusion (fun _ : I => M.D) (fun _ => hc) _ step
  obtain ⟨m, hm⟩ := WellFounded.has_min (r := ((· < ·) : Ω → Ω → Prop)) wellFounded_lt
    (range fun k => M.nm (g k) s) ⟨_, 0, rfl⟩
  obtain ⟨⟨k, rfl⟩, h⟩ := hm
  exact h _ ⟨k+1, rfl⟩ (hs k)

/-- Finitely many indices suffice for an element, so countably many suffice for a sequence. -/
theorem wellFounded_of_countable (h : ∀ J : Set I, J.Countable → WellFoundedLT (M.Iter J)) :
    WellFoundedLT (M.Iter I) := by
  refine ⟨RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun g => ?_⟩⟩
  choose n f a hf ha e using fun k => M.name_increasing (g k)
  let J : Set I := ⋃ k, range (a k)
  have hJ : J.Countable := countable_iUnion fun k => countable_range _
  have inc : StrictMono ((↑) : J → I) := fun _ _ l => l
  let q (k : ℕ) : M.Iter J := M.el _
    ⟨n k, f k, fun j => ⟨a k j, mem_iUnion.mpr ⟨k, j, rfl⟩⟩, hf k, rfl⟩
  have hq (k) : M.ext inc (q k) = g k := (M.ext_el inc _).trans (e k).symm
  have step (k : ℕ) : q (k+1) < q k := by
    rw [← (M.ext_strict inc).lt_iff_lt, hq, hq]
    exact g.map_rel_iff.mpr (Nat.lt_succ_self k)
  have := h J hJ
  exact (RelEmbedding.wellFounded_iff_isEmpty.mp this.wf).false (RelEmbedding.natGT q step)

/-! ### Formulas -/

/-- The language with a symbol for each function and each relation of the structure. -/
def lang : Language := ⟨fun n => M.fn n, fun n => M.rel n⟩

instance : M.lang.Structure Ω where
  funMap f x := f.1 x
  RelMap R x := x ∈ R.1

noncomputable instance : M.lang.Structure (M.Iter I) where
  funMap f p := M.el _ (M.comp_names f.2 (fun k => M.nm (p k)) fun k => M.nm_mem (p k))
  RelMap R p := M.ae {s : I → Ω | (fun k => M.nm (p k) s) ∈ R.1}

theorem rel_nonempty : ∀ n, (M.rel n).Nonempty
  | 0 => ⟨_, M.amen (M.lt (M.coord 0) (M.coord 0))⟩
  | _+1 => ⟨_, M.lt (M.coord 0) (M.coord 0)⟩

theorem empty_mem (n : ℕ) : ∅ ∈ M.rel n := by
  obtain ⟨R, h⟩ := M.rel_nonempty n
  simpa using M.inter h (M.compl h)

theorem eq_mem {n : ℕ} {f g : (Fin n → Ω) → Ω} (hf : f ∈ M.fn n) (hg : g ∈ M.fn n) :
    {s | f s = g s} ∈ M.rel n := by
  have := M.inter (M.compl (M.lt hf hg)) (M.compl (M.lt hg hf))
  convert this using 1
  ext s
  simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, not_lt]
  exact ⟨fun e => ⟨e.ge, e.le⟩, fun h => le_antisymm h.2 h.1⟩

variable {M}

theorem term_mem {n : ℕ} (t : M.lang.Term (Empty ⊕ Fin n)) :
    (fun v : Fin n → Ω => t.realize (Sum.elim default v)) ∈ M.fn n := by
  induction t with
  | var i =>
    rcases i with i | i
    · exact i.elim
    · exact M.coord i
  | func f _ ih => exact M.comp f.2 ih

/-- With definable choice the formulas define relations of the structure. -/
theorem formula_mem (ch : M.Choice) {n : ℕ} (φ : M.lang.BoundedFormula Empty n) :
    {v : Fin n → Ω | φ.Realize default v} ∈ M.rel n := by
  induction φ with
  | falsum => exact M.empty_mem _
  | equal t t' => exact M.eq_mem (term_mem t) (term_mem t')
  | rel R t => exact M.pull R.2 fun k => term_mem (t k)
  | @imp n φ ψ h h' =>
    have := M.compl (M.inter h (M.compl h'))
    convert this using 1
    ext v
    simp [Language.BoundedFormula.Realize]
  | @all n φ h =>
    obtain ⟨f, hf, c⟩ := ch (M.compl h)
    have := M.pull (n := n) (g := Fin.lastCases (motive := fun _ => (Fin n → Ω) → Ω) f fun k v => v k) h
      (fun k => by
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simpa using hf
        · simpa using M.coord j)
    convert this using 1
    ext v
    have e : (fun k : Fin (n+1) => Fin.lastCases (motive := fun _ => (Fin n → Ω) → Ω) f
        (fun k v => v k) k v) = sn v (f v) := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [sn]
    change (∀ x, φ.Realize default (sn v x)) ↔ φ.Realize default _
    rw [e]
    refine ⟨fun h => h _, fun h x => ?_⟩
    by_contra n
    exact c v x n h

theorem term_iter {n : ℕ} (t : M.lang.Term (Empty ⊕ Fin n)) (v : Fin n → M.Iter I) :
    M.ae {s : I → Ω | M.nm (t.realize (Sum.elim default v)) s =
      t.realize (Sum.elim default fun k => M.nm (v k) s)} := by
  induction t with
  | var i =>
    rcases i with i | i
    · exact i.elim
    · exact ae_of_forall _ fun _ => rfl
  | @func l f t ih =>
    have all : M.ae {s : I → Ω | ∀ k, M.nm ((t k).realize (Sum.elim default v)) s =
        (t k).realize (Sum.elim default fun k => M.nm (v k) s)} := by
      rw [← mem_prod]
      exact Filter.eventually_all.mpr ih
    refine AE.mono (AE.inter all (M.nm_el (M.comp_names f.2
      (fun k => M.nm ((t k).realize (Sum.elim default v))) fun k => M.nm_mem _))) ?_
    rintro s ⟨m, e⟩
    refine Eq.trans e ?_
    exact congrArg f.1 (funext m)

theorem snoc_names {n : ℕ} (v : Fin n → M.Iter I) (p : M.Iter I) (s : I → Ω) :
    (fun k => M.nm (Fin.snoc (α := fun _ => M.Iter I) v p k) s) = sn (fun k => M.nm (v k) s) (M.nm p s) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [sn]

/-- **The theorem of Łoś for the iterate**, for all formulas in the functions and relations of the
structure. The hypothesis is definable choice. -/
theorem los (ch : M.Choice) {n : ℕ} (φ : M.lang.BoundedFormula Empty n) (v : Fin n → M.Iter I) :
    φ.Realize default v ↔ M.ae {s : I → Ω | φ.Realize default fun k => M.nm (v k) s} := by
  induction φ with
  | falsum => exact ⟨False.elim, fun h => (M.ae_ne h).elim fun _ m => m⟩
  | equal t t' =>
    have h := term_iter t v
    have h' := term_iter t' v
    constructor
    · intro e
      have e : t.realize (Sum.elim default v) = t'.realize (Sum.elim default v) := e
      refine AE.mono (AE.inter h h') ?_
      rintro s ⟨m, m'⟩
      change t.realize _ = t'.realize _
      rw [← m, ← m', e]
    · intro e
      change t.realize (Sum.elim default v) = t'.realize (Sum.elim default v)
      rw [← M.el_nm (t.realize (Sum.elim default v)), ← M.el_nm (t'.realize (Sum.elim default v)), el_eq]
      refine AE.mono (AE.inter e (AE.inter h h')) ?_
      rintro s ⟨e, m, m'⟩
      exact Eq.trans m (Eq.trans e (Eq.symm m'))
  | @rel n l R t =>
    have all : M.ae {s : I → Ω | ∀ k, M.nm ((t k).realize (Sum.elim default v)) s =
        (t k).realize (Sum.elim default fun k => M.nm (v k) s)} := by
      rw [← mem_prod]
      exact Filter.eventually_all.mpr fun k => term_iter (t k) v
    have key : ∀ s, (∀ k, M.nm ((t k).realize (Sum.elim default v)) s =
        (t k).realize (Sum.elim default fun k => M.nm (v k) s)) →
        ((fun k => M.nm ((t k).realize (Sum.elim default v)) s) ∈ R.1 ↔
          (Language.BoundedFormula.rel R t).Realize default fun k => M.nm (v k) s) := by
      intro s m
      rw [show (fun k => M.nm ((t k).realize (Sum.elim default v)) s) = _ from funext m]
      rfl
    change M.ae {s : I → Ω | (fun k => M.nm ((t k).realize (Sum.elim default v)) s) ∈ R.1} ↔ _
    exact ⟨fun h => AE.mono (AE.inter all h) fun s m => (key s m.1).mp m.2,
      fun h => AE.mono (AE.inter all h) fun s m => (key s m.1).mpr m.2⟩
  | @imp n φ ψ h h' =>
    change (φ.Realize default v → ψ.Realize default v) ↔ _
    rw [h, h']
    constructor
    · intro i
      rcases M.dich (M.tame_names (formula_mem ch φ) (fun k => M.nm (v k)) fun k => M.nm_mem _) with m | m
      · exact AE.mono (i m) fun s x _ => x
      · exact AE.mono m fun s x y => absurd y x
    · exact fun i m => AE.mono (AE.inter i m) fun s x => x.1 x.2
  | @all n φ h =>
    change (∀ p, φ.Realize default (Fin.snoc v p)) ↔ _
    simp only [h, snoc_names]
    constructor
    · intro a
      obtain ⟨f, hf, c⟩ := ch (M.compl (formula_mem ch φ))
      have hp := M.comp_names hf (fun k => M.nm (v k)) fun k => M.nm_mem _
      refine AE.mono (AE.inter (a (M.el _ hp)) (M.nm_el hp)) ?_
      rintro s ⟨m, e⟩ x
      by_contra n
      refine c _ x n ?_
      have e : M.nm (M.el _ hp) s = f fun k => M.nm (v k) s := e
      rw [← e]; exact m
    · exact fun a p => AE.mono a fun s m => m _

/-- The maps between the stages preserve and reflect all formulas. -/
theorem ext_formula (ch : M.Choice) {J : Type v} [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) {n : ℕ}
    (φ : M.lang.BoundedFormula Empty n) (v : Fin n → M.Iter I) :
    φ.Realize default (fun k => M.ext hσ (v k)) ↔ φ.Realize default v := by
  rw [los ch, los ch]
  refine Iff.trans ?_ (M.ae_map_iff hσ
    (M.tame_names (formula_mem ch φ) (fun k => M.nm (v k)) fun k => M.nm_mem _))
  have all : M.ae {s : J → Ω | ∀ k, M.nm (M.ext hσ (v k)) s = M.nm (v k) (s ∘ σ)} := by
    rw [← mem_prod]
    exact Filter.eventually_all.mpr fun k => M.nm_el _
  have key : ∀ s : J → Ω, (∀ k, M.nm (M.ext hσ (v k)) s = M.nm (v k) (s ∘ σ)) →
      ((φ.Realize default fun k => M.nm (M.ext hσ (v k)) s) ↔
        φ.Realize default fun k => M.nm (v k) (s ∘ σ)) := by
    intro s m
    rw [show (fun k => M.nm (M.ext hσ (v k)) s) = _ from funext m]
  exact ⟨fun h => AE.mono (AE.inter all h) fun s m => (key s m.1).mp m.2,
    fun h => AE.mono (AE.inter all h) fun s m => (key s m.1).mpr m.2⟩

theorem const_names (hc : M.Constants) (c : Ω) : (fun _ => c) ∈ M.names I :=
  ⟨0, _, Fin.elim0, hc c, rfl⟩

variable (I) in
/-- The value of a constant in the iterate. -/
def const (hc : M.Constants) (c : Ω) : M.Iter I := M.el _ (const_names hc c)

/-- **Ω is an elementary part of each iterate**, if the constants belong to the structure. -/
theorem const_formula (ch : M.Choice) (hc : M.Constants) {n : ℕ} (φ : M.lang.BoundedFormula Empty n)
    (v : Fin n → Ω) : φ.Realize default (fun k => const I hc (v k)) ↔ φ.Realize default v := by
  rw [los ch]
  have all : M.ae {s : I → Ω | ∀ k, M.nm (const I hc (v k)) s = v k} := by
    rw [← mem_prod]
    exact Filter.eventually_all.mpr fun k => M.nm_el _
  constructor
  · intro h
    obtain ⟨s, m, e⟩ := M.ae_ne (AE.inter h all)
    have e : ∀ k, M.nm (const I hc (v k)) s = v k := e
    have m : φ.Realize default fun k => M.nm (const I hc (v k)) s := m
    rwa [funext e] at m
  · intro h
    refine AE.mono all fun s (e : ∀ k, _) => ?_
    change φ.Realize default fun k => M.nm (const I hc (v k)) s
    rwa [funext e]

variable (M)

/-! ### Sets of the iterate and the image measure -/

variable {n : ℕ}

/-- The set with the name R at the indices a. -/
def Sect (R : Set (Fin (n+1) → Ω)) (a : Fin n → I) : Set (M.Iter I) :=
  {p | M.ae {s : I → Ω | sn (s ∘ a) (M.nm p s) ∈ R}}

/-- The image measure of this set. -/
def Large (R : Set (Fin (n+1) → Ω)) (a : Fin n → I) : Prop :=
  M.ae {s : I → Ω | {x | sn (s ∘ a) x ∈ R} ∈ M.D}

variable {R : Set (Fin (n+1) → Ω)} (hR : R ∈ M.rel (n+1)) (a : Fin n → I)
include hR

theorem tame_sect (p : M.Iter I) : M.Tame {s : I → Ω | sn (s ∘ a) (M.nm p s) ∈ R} := by
  have := M.tame_names hR (Fin.lastCases (motive := fun _ => (I → Ω) → Ω) (M.nm p) fun k s => s (a k))
    (fun k => by
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simpa using M.nm_mem p
      · simpa using M.coord_names (a j))
  convert this using 3 with s
  refine iff_of_eq (congrArg (· ∈ R) ?_)
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [sn]

theorem sect_compl : M.Sect Rᶜ a = (M.Sect R a)ᶜ := by
  ext p
  exact M.ae_compl (M.tame_sect hR a p)

theorem large_compl : M.Large Rᶜ a ↔ ¬ M.Large R a := by
  unfold Large
  rw [← M.ae_compl (T := {s : I → Ω | {x | sn (s ∘ a) x ∈ R} ∈ M.D}) ⟨n, _, a, M.amen hR, rfl⟩]
  have e : {s : I → Ω | {x | sn (s ∘ a) x ∈ Rᶜ} ∈ M.D} = {s : I → Ω | {x | sn (s ∘ a) x ∈ R} ∈ M.D}ᶜ := by
    ext s
    refine ⟨fun h h' => ?_, fun h => (M.decide hR _).resolve_left h⟩
    obtain ⟨x, m, m'⟩ := Filter.nonempty_of_mem (Filter.inter_mem h h')
    exact m m'
  rw [e]

/-- **A later seed tests the image measure.** -/
theorem seed_mem_iff {i : I} (h : ∀ k, a k < i) : M.seed i ∈ M.Sect R a ↔ M.Large R a := by
  refine Iff.trans ?_ (M.ae_last hR h)
  have e := M.nm_el (M.coord_names i)
  constructor
  · intro m
    refine AE.mono (AE.inter m e) ?_
    rintro s ⟨m, e⟩
    have e : M.nm (M.seed i) s = s i := e
    have m : sn (s ∘ a) (M.nm (M.seed i) s) ∈ R := m
    rwa [e] at m
  · intro m
    refine AE.mono (AE.inter m e) ?_
    rintro s ⟨m, e⟩
    have e : M.nm (M.seed i) s = s i := e
    change sn (s ∘ a) (M.nm (M.seed i) s) ∈ R
    rw [e]; exact m

omit hR in
/-- A set with arbitrary elements of the iterate as parameters has a name at indices. -/
theorem sect_general {m : ℕ} {R : Set (Fin (m+1) → Ω)} (hR : R ∈ M.rel (m+1)) (q : Fin m → M.Iter I) :
    ∃ (N : ℕ) (R' : Set (Fin (N+1) → Ω)) (a : Fin N → I), R' ∈ M.rel (N+1) ∧
      {p | M.ae {s : I → Ω | sn (fun k => M.nm (q k) s) (M.nm p s) ∈ R}} = M.Sect R' a := by
  obtain ⟨N, a, f, hf, e⟩ := M.names_common (fun k => M.nm (q k)) fun k => M.nm_mem _
  refine ⟨N, {t | sn (fun k => f k (t ∘ Fin.castSucc)) (t (Fin.last N)) ∈ R}, a, ?_, ?_⟩
  · have := M.pull (n := N+1) (g := Fin.lastCases (motive := fun _ => (Fin (N+1) → Ω) → Ω)
      (fun t => t (Fin.last N)) fun k t => f k (t ∘ Fin.castSucc)) hR (fun k => by
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simpa using M.coord _
        · simpa [Function.comp_def] using M.comp (hf j) fun l => M.coord l.castSucc)
    convert this using 3 with t
    refine iff_of_eq (congrArg (· ∈ R) ?_)
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [sn]
  · ext p
    unfold Sect
    have (s : I → Ω) : (sn (fun k => M.nm (q k) s) (M.nm p s) ∈ R) ↔
        sn (fun k => f k (sn (s ∘ a) (M.nm p s) ∘ Fin.castSucc)) (sn (s ∘ a) (M.nm p s) (Fin.last N)) ∈ R := by
      have h1 : sn (s ∘ a) (M.nm p s) ∘ Fin.castSucc = s ∘ a := by funext k; simp [sn]
      have h2 : sn (s ∘ a) (M.nm p s) (Fin.last N) = M.nm p s := by simp [sn]
      have h3 : (fun k => M.nm (q k) s) = fun k => f k (s ∘ a) := funext fun k => congrFun (e k) s
      rw [h1, h2, h3]
    simp only [mem_setOf_eq, this]

end Measured
end LogicUnity.CrossRepo.MainCoitPart

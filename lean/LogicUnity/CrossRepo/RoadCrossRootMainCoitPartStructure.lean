import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartFilter
import LogicUnity.CrossRepo.MixedIterUlt
import Mathlib.Order.Filter.Germ.Basic

/-!
# A structure with a measure on its own sets, and its iterates

`Measured Ω` consists of functions Ωⁿ → Ω, relations on Ω, and a filter D on Ω. It is asked that
* the functions contain the coordinates and are closed under composition;
* the relations contain f < g and are closed under complement, intersection and substitution;
* D contains the tails and decides every section {x | R(s,x)} of a relation (`decide`);
* {s | {x | R(s,x)} ∈ D} is a relation (`amen`, amenability);
* if f(s,x) < x for almost all x, then f(s,x) = h(s) for almost all x, with one function h of the structure
  for all s (`press`, normality with amenability for functions).
Sets outside the structure need not be decided.

The iterate `Iter M I` along a linear order I has as elements the values f(seeds), named by functions of
the structure and finitely many indices, modulo the product filter.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open MixedIter (srt srt_snoc Sup)
open Set

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- A tuple with one more entry at the end. -/
abbrev sn {Ω : Type u} {n : ℕ} (s : Fin n → Ω) (x : Ω) : Fin (n+1) → Ω := Fin.snoc (α := fun _ => Ω) s x

theorem sn_comp {Ω : Type u} {I : Type v} {n : ℕ} (s : I → Ω) (a : Fin (n+1) → I) :
    sn (s ∘ a ∘ Fin.castSucc) (s (a (Fin.last n))) = s ∘ a := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [sn]

/-- A structure of functions and relations with a filter that decides its sets. -/
structure Measured (Ω : Type u) [LinearOrder Ω] where
  fn : ∀ n : ℕ, Set ((Fin n → Ω) → Ω)
  rel : ∀ n : ℕ, Set (Set (Fin n → Ω))
  D : Filter Ω
  neBot : D.NeBot
  coord : ∀ {n : ℕ} (i : Fin n), (fun s => s i) ∈ fn n
  comp : ∀ {n m : ℕ} {f : (Fin m → Ω) → Ω} {g : Fin m → (Fin n → Ω) → Ω},
    f ∈ fn m → (∀ k, g k ∈ fn n) → (fun s => f fun k => g k s) ∈ fn n
  lt : ∀ {n : ℕ} {f g : (Fin n → Ω) → Ω}, f ∈ fn n → g ∈ fn n → {s | f s < g s} ∈ rel n
  compl : ∀ {n : ℕ} {R : Set (Fin n → Ω)}, R ∈ rel n → Rᶜ ∈ rel n
  inter : ∀ {n : ℕ} {R S : Set (Fin n → Ω)}, R ∈ rel n → S ∈ rel n → R ∩ S ∈ rel n
  pull : ∀ {n m : ℕ} {R : Set (Fin m → Ω)} {g : Fin m → (Fin n → Ω) → Ω},
    R ∈ rel m → (∀ k, g k ∈ fn n) → {s | (fun k => g k s) ∈ R} ∈ rel n
  tail : ∀ a : Ω, Ioi a ∈ D
  decide : ∀ {n : ℕ} {R : Set (Fin (n+1) → Ω)}, R ∈ rel (n+1) → ∀ s : Fin n → Ω,
    {x | sn s x ∈ R} ∈ D ∨ {x | sn s x ∈ R}ᶜ ∈ D
  amen : ∀ {n : ℕ} {R : Set (Fin (n+1) → Ω)}, R ∈ rel (n+1) → {s | {x | sn s x ∈ R} ∈ D} ∈ rel n
  press : ∀ {n : ℕ} {f : (Fin (n+1) → Ω) → Ω}, f ∈ fn (n+1) → ∃ h ∈ fn n, ∀ s : Fin n → Ω,
    {x | f (sn s x) < x} ∈ D → {x | f (sn s x) = h s} ∈ D

/-- Definable choice: every nonempty section has an element given by a function of the structure. -/
def Measured.Choice {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) : Prop :=
  ∀ {n : ℕ} {R : Set (Fin (n+1) → Ω)}, R ∈ M.rel (n+1) →
    ∃ f ∈ M.fn n, ∀ s x, sn s x ∈ R → sn s (f s) ∈ R

/-- The constants are functions of the structure. -/
def Measured.Constants {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) : Prop :=
  ∀ c : Ω, (fun _ => c) ∈ M.fn 0

namespace Measured
variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) {I : Type v} [LinearOrder I]

instance : M.D.NeBot := M.neBot

/-- Large sets of sample points. -/
def ae (T : Set (I → Ω)) : Prop := AE (fun _ : I => M.D) T

variable (I) in
/-- The product filter along I. -/
def prod : Filter (I → Ω) where
  sets := {T | M.ae T}
  univ_sets := ae_univ _
  sets_of_superset h s := AE.mono h s
  inter_sets h h' := AE.inter h h'

theorem mem_prod {T : Set (I → Ω)} : T ∈ M.prod I ↔ M.ae T := Iff.rfl

instance : (M.prod I).NeBot := by
  refine Filter.neBot_iff.mpr fun e => ?_
  have h : M.ae (∅ : Set (I → Ω)) := by
    rw [← mem_prod, e]; exact Filter.mem_bot
  obtain ⟨x⟩ := Filter.nonempty_of_neBot M.D
  exact (AE.nonempty _ h fun _ => x).elim fun _ h => h

/-! ### One more index -/

variable {n : ℕ}

theorem sup_tuple (a : Fin n → I) (T : (Fin n → Ω) → Prop) :
    Sup (Finset.univ.image a) {s : I → Ω | T (s ∘ a)} := by
  intro s s' h (t : T (s ∘ a))
  have e : s ∘ a = s' ∘ a :=
    funext fun i => h (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
  change T (s' ∘ a)
  exact e ▸ t

/-- If P(s) is large for almost all s, then the value at a later index i is in P(s). -/
theorem ae_snoc {a : Fin n → I} {i : I} (h : ∀ k, a k < i) (P : (Fin n → Ω) → Set Ω)
    (l : M.ae {s : I → Ω | P (s ∘ a) ∈ M.D}) : M.ae {s : I → Ω | s i ∈ P (s ∘ a)} := by
  let F := Finset.univ.image a
  have hF : ∀ j ∈ F, j < i := by
    intro j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
    exact h k
  have hS : Sup (F ∪ {i}) {s : I → Ω | s i ∈ P (s ∘ a)} := by
    intro s s' e (m : s i ∈ P (s ∘ a))
    have e1 : s ∘ a = s' ∘ a := funext fun k => e (a k)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ k)))
    have e2 : s i = s' i := e i (Finset.mem_union_right _ (Finset.mem_singleton_self i))
    change s' i ∈ P (s' ∘ a)
    rw [← e1, ← e2]; exact m
  refine ae_of_sup hS fun b => ?_
  rw [srt_snoc hF, Q_append]
  refine Q_mono _ _ ?_ b (AE.at l (sup_tuple a fun x => P x ∈ M.D) b)
  intro s (m : P (s ∘ a) ∈ M.D)
  refine Filter.mem_of_superset m fun x hx => ?_
  change Function.update s i x i ∈ P (Function.update s i x ∘ a)
  have e : Function.update s i x ∘ a = s ∘ a :=
    funext fun k => Function.update_of_ne (h k).ne _ _
  rw [e, Function.update_self]
  exact hx

/-! ### Sets of sample points that the structure decides -/

/-- A set given by a relation of the structure at finitely many coordinates. -/
def Tame (T : Set (I → Ω)) : Prop :=
  ∃ (n : ℕ) (R : Set (Fin n → Ω)) (a : Fin n → I), R ∈ M.rel n ∧ T = {s | s ∘ a ∈ R}

/-- The coordinates can be put in increasing order without repetition. -/
theorem Tame.increasing {T : Set (I → Ω)} (h : M.Tame T) :
    ∃ (n : ℕ) (R : Set (Fin n → Ω)) (a : Fin n → I),
      R ∈ M.rel n ∧ StrictMono a ∧ T = {s | s ∘ a ∈ R} := by
  obtain ⟨n, R, a, hR, rfl⟩ := h
  let K := Finset.univ.image a
  let c := K.orderEmbOfFin rfl
  have ex (k : Fin n) : ∃ j, c j = a k := by
    have : a k ∈ range c := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem a (Finset.mem_univ k)
    exact this
  choose i hi using ex
  refine ⟨_, _, c, M.pull (g := fun k t => t (i k)) hR fun k => M.coord _, c.strictMono, ?_⟩
  ext s
  change s ∘ a ∈ R ↔ (fun k => s (c (i k))) ∈ R
  simp only [hi]; rfl

theorem dich_increasing : ∀ {n : ℕ} {R : Set (Fin n → Ω)} {a : Fin n → I}, R ∈ M.rel n → StrictMono a →
    M.ae {s : I → Ω | s ∘ a ∈ R} ∨ M.ae {s : I → Ω | s ∘ a ∈ R}ᶜ
  | 0, R, a, _, _ => by
    by_cases h : (Fin.elim0 : Fin 0 → Ω) ∈ R
    · refine .inl (ae_of_forall _ fun s => ?_)
      change s ∘ a ∈ R
      rwa [Subsingleton.elim (s ∘ a) Fin.elim0]
    · refine .inr (ae_of_forall _ fun s => ?_)
      change ¬ s ∘ a ∈ R
      rwa [Subsingleton.elim (s ∘ a) Fin.elim0]
  | n+1, R, a, hR, ha => by
    have lt : ∀ k, (a ∘ Fin.castSucc) k < a (Fin.last n) := fun k => ha (Fin.castSucc_lt_last k)
    rcases dich_increasing (a := a ∘ Fin.castSucc) (M.amen hR)
        (ha.comp Fin.strictMono_castSucc) with h | h
    · refine .inl (AE.mono (M.ae_snoc lt (fun t => {x | sn t x ∈ R}) h) fun s m => ?_)
      change s ∘ a ∈ R
      rw [← sn_comp]; exact m
    · refine .inr (AE.mono (M.ae_snoc lt (fun t => {x | sn t x ∈ R}ᶜ) (AE.mono h fun s m => ?_))
        fun s m => ?_)
      · exact (M.decide hR _).resolve_left m
      · change ¬ s ∘ a ∈ R
        rw [← sn_comp]; exact m

/-- **A set of the structure is decided by the product.** -/
theorem dich {T : Set (I → Ω)} (h : M.Tame T) : M.ae T ∨ M.ae Tᶜ := by
  obtain ⟨n, R, a, hR, ha, rfl⟩ := h.increasing
  exact M.dich_increasing hR ha

theorem ae_ne {T : Set (I → Ω)} (h : M.ae T) : T.Nonempty :=
  Filter.nonempty_of_mem (M.mem_prod.mpr h)

theorem ae_compl {T : Set (I → Ω)} (h : M.Tame T) : M.ae Tᶜ ↔ ¬ M.ae T := by
  refine ⟨fun c l => ?_, (M.dich h).resolve_left⟩
  obtain ⟨s, m, m'⟩ := M.ae_ne (AE.inter l c)
  exact m' m

/-- The measure of the section is tested by a later index. -/
theorem ae_last {R : Set (Fin (n+1) → Ω)} (hR : R ∈ M.rel (n+1)) {a : Fin n → I} {i : I}
    (h : ∀ k, a k < i) :
    M.ae {s : I → Ω | sn (s ∘ a) (s i) ∈ R} ↔ M.ae {s : I → Ω | {x | sn (s ∘ a) x ∈ R} ∈ M.D} := by
  refine ⟨fun m => ?_, M.ae_snoc h fun t => {x | sn t x ∈ R}⟩
  rcases M.dich (T := {s : I → Ω | {x | sn (s ∘ a) x ∈ R} ∈ M.D}) ⟨n, _, a, M.amen hR, rfl⟩ with l | l
  · exact l
  · have := M.ae_snoc h (fun t => {x | sn t x ∈ R}ᶜ) (AE.mono l fun s m => (M.decide hR _).resolve_left m)
    obtain ⟨s, m, m'⟩ := M.ae_ne (AE.inter m this)
    exact absurd m m'

/-! ### Names -/

variable (I) in
/-- Functions of the sample point that are given by a function of the structure. -/
def names : Set ((I → Ω) → Ω) :=
  {p | ∃ (n : ℕ) (f : (Fin n → Ω) → Ω) (a : Fin n → I), f ∈ M.fn n ∧ p = fun s => f (s ∘ a)}

/-- Finitely many names have a common tuple of indices. -/
theorem names_common {m : ℕ} (p : Fin m → (I → Ω) → Ω) (h : ∀ k, p k ∈ M.names I) :
    ∃ (N : ℕ) (a : Fin N → I) (f : Fin m → (Fin N → Ω) → Ω),
      (∀ k, f k ∈ M.fn N) ∧ ∀ k, p k = fun s => f k (s ∘ a) := by
  choose n f a hf e using h
  obtain ⟨N, ⟨E⟩⟩ : ∃ N, Nonempty ((Σ k, Fin (n k)) ≃ Fin N) := ⟨_, ⟨finSigmaFinEquiv⟩⟩
  refine ⟨N, fun j => a (E.symm j).1 (E.symm j).2, fun k t => f k fun l => t (E ⟨k, l⟩),
    fun k => M.comp (hf k) fun l => M.coord _, fun k => ?_⟩
  rw [e k]
  funext s
  congr 1
  funext l
  have e : E.symm (E ⟨k, l⟩) = ⟨k, l⟩ := E.symm_apply_apply _
  exact (congrArg (fun y : Σ k, Fin (n k) => s (a y.1 y.2)) e).symm

theorem tame_names {m : ℕ} {R : Set (Fin m → Ω)} (hR : R ∈ M.rel m) (p : Fin m → (I → Ω) → Ω)
    (h : ∀ k, p k ∈ M.names I) : M.Tame {s | (fun k => p k s) ∈ R} := by
  obtain ⟨N, a, f, hf, e⟩ := M.names_common p h
  refine ⟨N, _, a, M.pull hR hf, ?_⟩
  ext s
  simp only [e]; rfl

theorem tame_lt {p q : (I → Ω) → Ω} (hp : p ∈ M.names I) (hq : q ∈ M.names I) :
    M.Tame {s | p s < q s} := by
  have := M.tame_names (R := {t : Fin 2 → Ω | t 0 < t 1}) (M.lt (M.coord 0) (M.coord 1)) ![p, q]
    (by intro k; fin_cases k; exacts [hp, hq])
  simpa using this

theorem comp_names {m : ℕ} {f : (Fin m → Ω) → Ω} (hf : f ∈ M.fn m) (p : Fin m → (I → Ω) → Ω)
    (h : ∀ k, p k ∈ M.names I) : (fun s => f fun k => p k s) ∈ M.names I := by
  obtain ⟨N, a, g, hg, e⟩ := M.names_common p h
  refine ⟨N, _, a, M.comp hf hg, ?_⟩
  simp only [e]

theorem coord_names (i : I) : (fun s : I → Ω => s i) ∈ M.names I :=
  ⟨1, _, fun _ => i, M.coord 0, rfl⟩

/-! ### The iterate -/

variable (I) in
/-- The iterate along I: names modulo equality on a large set. -/
def Iter : Type (max u v) := {p : (M.prod I).Germ Ω // ∃ f ∈ M.names I, p = (f : (M.prod I).Germ Ω)}

/-- The element with a given name. -/
def el (f : (I → Ω) → Ω) (h : f ∈ M.names I) : M.Iter I := ⟨(f : (M.prod I).Germ Ω), f, h, rfl⟩

/-- A chosen name. -/
noncomputable def nm (p : M.Iter I) : (I → Ω) → Ω := p.2.choose

theorem nm_mem (p : M.Iter I) : M.nm p ∈ M.names I := p.2.choose_spec.1

theorem el_nm (p : M.Iter I) : M.el (M.nm p) (M.nm_mem p) = p := Subtype.ext p.2.choose_spec.2.symm

theorem el_eq {f g : (I → Ω) → Ω} {hf : f ∈ M.names I} {hg : g ∈ M.names I} :
    M.el f hf = M.el g hg ↔ M.ae {s | f s = g s} :=
  Subtype.ext_iff.trans Filter.Germ.coe_eq

theorem nm_el {f : (I → Ω) → Ω} (h : f ∈ M.names I) : M.ae {s | M.nm (M.el f h) s = f s} :=
  (M.el_eq (hf := M.nm_mem _) (hg := h)).mp (M.el_nm _)

noncomputable instance : LinearOrder (M.Iter I) where
  le p q := p.1 ≤ q.1
  le_refl p := le_refl p.1
  le_trans p q r := le_trans (a := p.1)
  le_antisymm p q h h' := Subtype.ext (le_antisymm h h')
  le_total p q := by
    obtain ⟨_, f, hf, rfl⟩ := p
    obtain ⟨_, g, hg, rfl⟩ := q
    rcases M.dich (M.tame_lt hf hg) with h | h
    · exact .inl (Filter.Germ.coe_le.mpr (AE.mono h fun s m => le_of_lt m))
    · exact .inr (Filter.Germ.coe_le.mpr (AE.mono h fun s m => not_lt.mp m))
  toDecidableLE := Classical.decRel _

theorem el_le {f g : (I → Ω) → Ω} {hf : f ∈ M.names I} {hg : g ∈ M.names I} :
    M.el f hf ≤ M.el g hg ↔ M.ae {s | f s ≤ g s} := Filter.Germ.coe_le

theorem el_lt {f g : (I → Ω) → Ω} {hf : f ∈ M.names I} {hg : g ∈ M.names I} :
    M.el f hf < M.el g hg ↔ M.ae {s | f s < g s} := by
  rw [← not_le, el_le, ← not_iff_not, not_not, ← M.ae_compl (M.tame_lt hf hg)]
  have e : {s : I → Ω | f s < g s}ᶜ = {s | g s ≤ f s} := by ext s; exact not_lt
  rw [e]

/-- The seed with index i. -/
def seed (i : I) : M.Iter I := M.el _ (M.coord_names i)

theorem ae_index {i j : I} (h : i < j) : M.ae {s : I → Ω | s i < s j} :=
  M.ae_snoc (a := fun _ : Fin 1 => i) (fun _ => h) (fun t => Ioi (t 0))
    (ae_of_forall _ fun _ => M.tail _)

theorem seed_strict : StrictMono (M.seed (I := I)) := fun _ _ h => M.el_lt.mpr (M.ae_index h)

/-- An element with a name below i is below the seed i. -/
theorem lt_seed {f : (Fin n → Ω) → Ω} (hf : f ∈ M.fn n) {a : Fin n → I} {i : I} (h : ∀ k, a k < i) :
    M.el _ ⟨n, f, a, hf, rfl⟩ < M.seed i :=
  M.el_lt.mpr (M.ae_snoc h (fun t => Ioi (f t)) (ae_of_forall _ fun _ => M.tail _))

/-- **Pressing down inside the structure.** An element below the seed i whose last index is not below i
has a name without this index. The new function depends on f only. -/
theorem drop_last {f : (Fin (n+1) → Ω) → Ω} {g : (Fin n → Ω) → Ω} (hf : f ∈ M.fn (n+1))
    (hg : ∀ s : Fin n → Ω, {x | f (sn s x) < x} ∈ M.D → {x | f (sn s x) = g s} ∈ M.D)
    {a : Fin (n+1) → I} (ha : StrictMono a) {i : I} (hi : i ≤ a (Fin.last n))
    (l : M.ae {s : I → Ω | f (s ∘ a) < s i}) :
    M.ae {s : I → Ω | f (s ∘ a) = g (s ∘ a ∘ Fin.castSucc)} := by
  have lt : ∀ k, (a ∘ Fin.castSucc) k < a (Fin.last n) := fun k => ha (Fin.castSucc_lt_last k)
  have l' : M.ae {s : I → Ω | f (s ∘ a) < s (a (Fin.last n))} := by
    rcases hi.lt_or_eq with h | h
    · exact AE.mono (AE.inter l (M.ae_index h)) fun s m => lt_trans m.1 m.2
    · rw [← h]; exact l
  have r : {t : Fin (n+1) → Ω | f t < t (Fin.last n)} ∈ M.rel (n+1) := M.lt hf (M.coord _)
  have k := (M.ae_last (a := a ∘ Fin.castSucc) r lt).mp (AE.mono l' fun s m => by
    change sn (s ∘ a ∘ Fin.castSucc) (s (a (Fin.last n))) ∈ {t : Fin (n+1) → Ω | f t < t (Fin.last n)}
    rw [sn_comp]; exact m)
  refine AE.mono (M.ae_snoc lt (fun t => {x | f (sn t x) = g t}) (AE.mono k fun s m => hg _ ?_))
    fun s m => ?_
  · refine Filter.mem_of_superset m fun x hx => ?_
    simpa [sn] using hx
  · change f (s ∘ a) = _
    rw [← sn_comp s a]; exact m

/-! ### Maps between the stages -/

section Maps
variable {J : Type v} [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)
include hσ

theorem ae_map {T : Set (I → Ω)} (h : M.ae T) : M.ae {s : J → Ω | s ∘ σ ∈ T} := by
  obtain ⟨F, T0, s0, hS, hQ⟩ := h
  have el : srt (F.image σ) = (srt F).map σ := by
    refine (MixedIter.srt_unique ?_ fun j => ?_).symm
    · exact List.pairwise_map.mpr ((MixedIter.srt_pairwise F).imp fun l => hσ l)
    · simp [MixedIter.mem_srt]
  have map : ∀ (L : List I) (T : Set (I → Ω)) (b : J → Ω),
      Q (fun _ => M.D) (L.map σ) {s | s ∘ σ ∈ T} b ↔ Q (fun _ => M.D) L T (b ∘ σ) := by
    intro L
    induction L with
    | nil => exact fun _ _ => Iff.rfl
    | cons i L ih =>
      intro T b
      have es : {x | Q (fun _ => M.D) (L.map σ) {s | s ∘ σ ∈ T} (Function.update b (σ i) x)} =
          {x | Q (fun _ => M.D) L T (Function.update (b ∘ σ) i x)} := by
        ext x
        have e : Function.update b (σ i) x ∘ σ = Function.update (b ∘ σ) i x :=
          Function.update_comp_eq_of_injective b hσ.injective i x
        change Q (fun _ => M.D) (L.map σ) {s | s ∘ σ ∈ T} (Function.update b (σ i) x) ↔
          Q (fun _ => M.D) L T (Function.update (b ∘ σ) i x)
        rw [← e]
        exact ih T _
      change {x | Q (fun _ => M.D) (L.map σ) {s | s ∘ σ ∈ T} (Function.update b (σ i) x)} ∈ M.D ↔
        {x | Q (fun _ => M.D) L T (Function.update (b ∘ σ) i x)} ∈ M.D
      rw [es]
  refine ⟨F.image σ, {s | s ∘ σ ∈ T0}, fun s hs => s0 hs, ?_, fun b => ?_⟩
  · intro s s' a hs
    exact hS _ _ (fun i hi => a (σ i) (Finset.mem_image_of_mem σ hi)) hs
  · rw [el, map]
    exact hQ _

theorem ae_map_iff {T : Set (I → Ω)} (h : M.Tame T) : M.ae {s : J → Ω | s ∘ σ ∈ T} ↔ M.ae T := by
  refine ⟨fun m => ?_, M.ae_map hσ⟩
  rcases M.dich h with l | l
  · exact l
  · obtain ⟨s, m, m'⟩ := M.ae_ne (AE.inter m (M.ae_map hσ l))
    exact absurd m m'

theorem names_map {f : (I → Ω) → Ω} (h : f ∈ M.names I) : (fun s : J → Ω => f (s ∘ σ)) ∈ M.names J := by
  obtain ⟨n, g, a, hg, rfl⟩ := h
  exact ⟨n, g, σ ∘ a, hg, rfl⟩

/-- The embedding of one stage into another that comes from a map of the index sets. -/
noncomputable def ext (p : M.Iter I) : M.Iter J := M.el _ (M.names_map hσ (M.nm_mem p))

theorem ext_el {f : (I → Ω) → Ω} (h : f ∈ M.names I) : M.ext hσ (M.el f h) = M.el _ (M.names_map hσ h) :=
  M.el_eq.mpr (M.ae_map hσ (M.nm_el h))

theorem ext_strict : StrictMono (M.ext hσ) := by
  intro p q h
  rw [← M.el_nm p, ← M.el_nm q, el_lt] at h
  exact M.el_lt.mpr (M.ae_map hσ h)

theorem ext_seed (i : I) : M.ext hσ (M.seed i) = M.seed (σ i) := M.ext_el hσ _

end Maps
end Measured
end LogicUnity.CrossRepo.MainCoitPart

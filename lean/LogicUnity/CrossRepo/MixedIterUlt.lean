import LogicUnity.CrossRepo.MixedIter

/-! The iterated ultrapower `Ult S` along a linear order with a normal measure at
each index. The order and its reindexing maps are defined without well-foundedness.
A well-ordered index gives fusion and the reduced-power presentation (`pres`),
and a well-ordered base then gives a well-ordered ultrapower.

Constants and seeds; an element with support below `i` lies below the seed `i`
(`lt_seed_of_sup`), and conversely every element below the seed `i` has a representative with
support below `i` (`below_seed`, from the pressing-down lemma).  A strictly increasing map of
index sets that respects the measures gives a strictly increasing map of the ultrapowers that
sends seeds to seeds and constants to constants (`emb`). -/

namespace LogicUnity.CrossRepo.MixedIter

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds (fodor bounded_const nonempty_of_normalMeasure)

set_option linter.unusedSectionVars false

universe u v

variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I]

/-- A function of sample points with finite support. -/
structure Fn (I : Type v) (Ω : Type u) where
  f : (I → Ω) → Ω
  F : Finset I
  sup : ∀ s s' : I → Ω, (∀ i ∈ F, s i = s' i) → f s = f s'

variable (S : I → NormalMeasure Ω)

theorem AE.ne {S : I → NormalMeasure Ω} {T : Set (I → Ω)} (h : AE S T) : T.Nonempty :=
  AE.nonempty S h (dflt S)

theorem sup_rel (r : Ω → Ω → Prop) (g g' : Fn I Ω) :
    Sup (g.F ∪ g'.F) {s | r (g.f s) (g'.f s)} := by
  intro s s' a (h : r (g.f s) (g'.f s))
  change r (g.f s') (g'.f s')
  rw [← g.sup s s' fun i hi => a i (Finset.mem_union_left _ hi),
    ← g'.sup s s' fun i hi => a i (Finset.mem_union_right _ hi)]
  exact h

/-- Equality on a large set. -/
def Fn.setoid : Setoid (Fn I Ω) where
  r g g' := AE S {s | g.f s = g'.f s}
  iseqv := ⟨fun g => ae_of_forall S fun s => rfl,
    fun h => h.mono fun s (e : _ = _) => e.symm,
    fun h h' => (h.inter h').mono fun s e => Eq.trans e.1 e.2⟩

/-- The iterated ultrapower. -/
def Ult : Type (max u v) := Quotient (Fn.setoid S)

def mk (g : Fn I Ω) : Ult S := Quotient.mk (Fn.setoid S) g

theorem mk_eq {g g' : Fn I Ω} : mk S g = mk S g' ↔ AE S {s | g.f s = g'.f s} :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def ltU : Ult S → Ult S → Prop :=
  Quotient.lift₂ (s₁ := Fn.setoid S) (s₂ := Fn.setoid S)
    (fun g g' => AE S {s | g.f s < g'.f s}) (by
      intro a b a' b' (ha : AE S {s | a.f s = a'.f s}) (hb : AE S {s | b.f s = b'.f s})
      apply propext
      constructor
      · intro h
        refine ((ha.inter hb).inter h).mono fun s hs => ?_
        have e1 : a.f s = a'.f s := hs.1.1
        have e2 : b.f s = b'.f s := hs.1.2
        change a'.f s < b'.f s
        rw [← e1, ← e2]
        exact hs.2
      · intro h
        refine ((ha.inter hb).inter h).mono fun s hs => ?_
        have e1 : a.f s = a'.f s := hs.1.1
        have e2 : b.f s = b'.f s := hs.1.2
        change a.f s < b.f s
        rw [e1, e2]
        exact hs.2)

theorem ltU_mk {g g' : Fn I Ω} : ltU S (mk S g) (mk S g') ↔ AE S {s | g.f s < g'.f s} := Iff.rfl

theorem ltU_irrefl (a : Ult S) : ¬ ltU S a a :=
  Quotient.inductionOn a fun g (h : AE S {s | g.f s < g.f s}) => by
    obtain ⟨s, hs⟩ := h.ne
    exact lt_irrefl _ hs

theorem ltU_trans {a b c : Ult S} : ltU S a b → ltU S b c → ltU S a c :=
  Quotient.inductionOn₃ a b c fun g g' g''
    (h : AE S {s | g.f s < g'.f s}) (h' : AE S {s | g'.f s < g''.f s}) =>
    show AE S {s | g.f s < g''.f s} from (h.inter h').mono fun s hs => lt_trans hs.1 hs.2

theorem ltU_tri (a b : Ult S) : ltU S a b ∨ a = b ∨ ltU S b a :=
  Quotient.inductionOn₂ a b fun g g' => by
    rcases dich S (sup_rel (· < ·) g g') with h | h
    · exact Or.inl h
    · rcases dich S (sup_rel (· = ·) g g') with e | e
      · exact Or.inr (Or.inl ((mk_eq S).mpr e))
      · refine Or.inr (Or.inr ?_)
        change AE S {s | g'.f s < g.f s}
        exact (h.inter e).mono fun s hs => lt_of_le_of_ne (not_lt.mp hs.1) (Ne.symm hs.2)

noncomputable instance : LinearOrder (Ult S) where
  lt := ltU S
  le a b := a = b ∨ ltU S a b
  le_refl a := Or.inl rfl
  le_trans a b c h h' := by
    rcases h with rfl | h
    · exact h'
    · rcases h' with rfl | h'
      · exact Or.inr h
      · exact Or.inr (ltU_trans S h h')
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (e | h')
      · subst e
        exact ltU_irrefl S _ h
      · exact ltU_irrefl S _ (ltU_trans S h h')
    · rintro ⟨h | h, n⟩
      · exact absurd (Or.inl h.symm) n
      · exact h
  le_antisymm a b h h' := by
    rcases h with e | h
    · exact e
    · rcases h' with e | h'
      · exact e.symm
      · exact absurd (ltU_trans S h h') (ltU_irrefl S _)
  le_total a b := by
    rcases ltU_tri S a b with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
  toDecidableLE := Classical.decRel _

theorem mk_lt {g g' : Fn I Ω} : mk S g < mk S g' ↔ AE S {s | g.f s < g'.f s} := Iff.rfl

/-- A chosen representative. -/
noncomputable def out (p : Ult S) : Fn I Ω := Quotient.out p

theorem mk_out (p : Ult S) : mk S (out S p) = p := Quotient.out_eq p

/-- The value of an element at a sample point. -/
noncomputable def val (p : Ult S) (s : I → Ω) : Ω := (out S p).f s

theorem lt_iff_ae (p q : Ult S) : p < q ↔ AE S {s | val S p s < val S q s} := by
  have e : p < q ↔ mk S (out S p) < mk S (out S q) := by rw [mk_out, mk_out]
  exact e.trans (mk_lt S)

theorem eq_iff_ae (p q : Ult S) : p = q ↔ AE S {s | val S p s = val S q s} := by
  have e : p = q ↔ mk S (out S p) = mk S (out S q) := by rw [mk_out, mk_out]
  exact e.trans (mk_eq S)

theorem val_mk (g : Fn I Ω) : AE S {s | val S (mk S g) s = g.f s} :=
  (mk_eq S).mp (mk_out S (mk S g))

/-- A sample point cut down to the coordinates in `F`. -/
noncomputable def trunc (F : Finset I) (s : I → Ω) : I → Ω :=
  fun i => if i ∈ F then s i else dflt S i

/-- The element given by a function with support `F`. -/
noncomputable def ofFn (F : Finset I) (g : (I → Ω) → Ω) : Ult S :=
  mk S ⟨fun s => g (trunc S F s), F, fun s s' a => by
    have e : trunc S F s = trunc S F s' := by
      funext i
      unfold trunc
      by_cases h : i ∈ F
      · rw [if_pos h, if_pos h, a i h]
      · rw [if_neg h, if_neg h]
    rw [e]⟩

theorem val_ofFn {F : Finset I} {g : (I → Ω) → Ω}
    (hg : ∀ s s' : I → Ω, (∀ i ∈ F, s i = s' i) → g s = g s') :
    AE S {s | val S (ofFn S F g) s = g s} := by
  refine (val_mk S _).mono fun s (hs : val S (ofFn S F g) s = g (trunc S F s)) => ?_
  change val S (ofFn S F g) s = g s
  rw [hs]
  exact hg _ _ fun i hi => by simp [trunc, hi]

section Fusion
variable [WellFoundedLT I]

instance [WellFoundedLT Ω] : WellFoundedLT (Ult S) := ⟨by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨s, hs⟩ := fusion S _ fun k => (lt_iff_ae S _ _).mp (hf k)
  exact not_strictAnti_of_wellFoundedLT (fun k => val S (f k) s)
    (strictAnti_nat_of_succ_lt fun k => hs k)⟩

/-- **The iterated ultrapower as a reduced power.** -/
noncomputable def pres [Nonempty I] : GenLos.Pres Ω (I → Ω) (Finset I) (Ult S) where
  Agr F s s' := ∀ i ∈ F, s i = s' i
  agr_mono le a := fun i hi => a i (le hi)
  agr_symm a := fun i hi => (a i hi).symm
  AE := AE S
  ae_mono := AE.mono
  ae_inter := AE.inter
  ae_univ := ae_univ S
  dich := fun hS => dich S hS
  fusion := fusion S
  val := val S
  sup := fun p => (out S p).F
  val_congr := fun p _ _ a => (out S p).sup _ _ a
  lt_iff_ae := lt_iff_ae S
  eq_iff_ae := eq_iff_ae S
  ofFn := ofFn S
  val_ofFn := val_ofFn S
  ne := let ⟨i⟩ := ‹Nonempty I›; nonempty_of_normalMeasure (S i)

end Fusion

/-! ### Constants and seeds -/

def konst (c : Ω) : Ult S := mk S ⟨fun _ => c, ∅, fun _ _ _ => rfl⟩

def seed (i : I) : Ult S :=
  mk S ⟨fun s => s i, {i}, fun _ _ a => a i (Finset.mem_singleton_self i)⟩

theorem val_konst (c : Ω) : AE S {s | val S (konst S c) s = c} := val_mk S _

theorem val_seed (i : I) : AE S {s | val S (seed S i) s = s i} := val_mk S _

theorem konst_lt {c c' : Ω} : konst S c < konst S c' ↔ c < c' := by
  change AE S {s : I → Ω | c < c'} ↔ c < c'
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h.ne
    exact hs
  · intro h
    exact ae_of_forall S fun _ => h

theorem mk_empty {g : Fn I Ω} (h : g.F = ∅) : mk S g = konst S (g.f (dflt S)) := by
  refine (mk_eq S).mpr (ae_of_forall S fun s => ?_)
  exact g.sup _ _ fun i hi => by simp [h] at hi

theorem srt_snoc {F : Finset I} {i : I} (h : ∀ j ∈ F, j < i) :
    srt (F ∪ {i}) = srt F ++ [i] := by
  refine (srt_unique ?_ fun j => ?_).symm
  · refine List.pairwise_append.mpr ⟨srt_pairwise F, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton.mp hb]
    exact h a (mem_srt.mp ha)
  · simp [mem_srt, or_comm]

/-- **An element with support below `i` lies below the seed `i`.** -/
theorem lt_seed_of_sup {g : Fn I Ω} {i : I} (h : ∀ j ∈ g.F, j < i) : mk S g < seed S i := by
  change AE S {s | g.f s < s i}
  have hi : i ∉ g.F := fun m => lt_irrefl _ (h i m)
  have hS : Sup (g.F ∪ {i}) {s : I → Ω | g.f s < s i} := by
    intro s s' a (l : g.f s < s i)
    change g.f s' < s' i
    rw [← g.sup s s' fun j hj => a j (Finset.mem_union_left _ hj),
      ← a i (Finset.mem_union_right _ (Finset.mem_singleton_self i))]
    exact l
  refine ae_of_sup hS fun b => ?_
  rw [srt_snoc h, Q_append]
  refine Q_all S _ (fun s => ?_) b
  refine Filter.mem_of_superset ((S i).tail (g.f s)) fun x (hx : g.f s < x) => ?_
  change g.f (Function.update s i x) < Function.update s i x i
  rw [Function.update_self, g.sup (Function.update s i x) s fun j hj =>
    Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _]
  exact hx

theorem konst_lt_seed (c : Ω) (i : I) : konst S c < seed S i :=
  lt_seed_of_sup S (g := ⟨fun _ => c, ∅, fun _ _ _ => rfl⟩) fun j hj => by simp at hj

/-! ### Below a seed -/

/-- A function bounded on a large set of values of some coordinates is constant there. -/
theorem Q_bounded (g : (I → Ω) → Ω) (a : Ω) : ∀ (L : List I) (b : I → Ω),
    Q S L {s | g s < a} b → ∃ c, c < a ∧ Q S L {s | g s = c} b
  | [], b, h => ⟨g b, h, rfl⟩
  | j :: L, b, h => by
    haveI : Nonempty Ω := nonempty_of_normalMeasure (S j)
    let f : Ω → Ω := fun y =>
      Classical.epsilon fun c => c < a ∧ Q S L {s | g s = c} (Function.update b j y)
    have fs : ∀ y, Q S L {s | g s < a} (Function.update b j y) →
        f y < a ∧ Q S L {s | g s = f y} (Function.update b j y) :=
      fun y hy => Classical.epsilon_spec (Q_bounded g a L _ hy)
    have reg : {y | f y < a} ∈ (S j).U := Filter.mem_of_superset h fun y hy => (fs y hy).1
    obtain ⟨c, ca, hc⟩ := bounded_const (S j) reg
    refine ⟨c, ca, Filter.mem_of_superset ((S j).U.inter_mem h hc) fun y hy => ?_⟩
    have key := (fs y hy.1).2
    rw [show f y = c from hy.2] at key
    exact key

/-- **Pressing down at the coordinate `i`.** -/
theorem Q_regressive (g : (I → Ω) → Ω) (i : I) (L : List I) (hi : i ∉ L) (b : I → Ω)
    (h : Q S (i :: L) {s | g s < s i} b) : ∃ c, Q S (i :: L) {s | g s = c} b := by
  haveI : Nonempty Ω := nonempty_of_normalMeasure (S i)
  have h' : {x | Q S L {s | g s < s i} (Function.update b i x)} ∈ (S i).U := h
  have low : ∀ x, Q S L {s | g s < s i} (Function.update b i x) →
      Q S L {s | g s < x} (Function.update b i x) := by
    intro x hx
    refine Q_mono S L ?_ _ (Q_fix S L _ _ hx)
    rintro s ⟨l, fx⟩
    have e : s i = x := by rw [fx i hi, Function.update_self]
    change g s < x
    rw [← e]
    exact l
  let f : Ω → Ω := fun x =>
    Classical.epsilon fun c => c < x ∧ Q S L {s | g s = c} (Function.update b i x)
  have fs : ∀ x, Q S L {s | g s < s i} (Function.update b i x) →
      f x < x ∧ Q S L {s | g s = f x} (Function.update b i x) :=
    fun x hx => Classical.epsilon_spec (Q_bounded S g x L _ (low x hx))
  have reg : {x | f x < x} ∈ (S i).U := Filter.mem_of_superset h' fun x hx => (fs x hx).1
  obtain ⟨c, hc⟩ := fodor (S i) reg
  refine ⟨c, Filter.mem_of_superset ((S i).U.inter_mem h' hc) fun x hx => ?_⟩
  have key := (fs x hx.1).2
  rw [show f x = c from hx.2] at key
  exact key

theorem split_at {L : List I} (pw : L.Pairwise (· < ·)) {i : I} (hi : i ∈ L) :
    L = L.filter (· < i) ++ i :: L.filter (i < ·) := by
  refine pw.eq_of_mem_iff ?_ fun x => ?_
  · refine List.pairwise_append.mpr ⟨pw.filter _, List.pairwise_cons.mpr
      ⟨fun x hx => by simpa using (List.mem_filter.mp hx).2, pw.filter _⟩, ?_⟩
    intro a ha b hb
    have ai : a < i := by simpa using (List.mem_filter.mp ha).2
    rcases List.mem_cons.mp hb with e | hb
    · rw [e]
      exact ai
    · exact ai.trans (by simpa using (List.mem_filter.mp hb).2)
  · simp only [List.mem_append, List.mem_filter, List.mem_cons, decide_eq_true_eq]
    constructor
    · intro hx
      rcases lt_trichotomy x i with l | e | l
      · exact Or.inl ⟨hx, l⟩
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨hx, l⟩)
    · rintro (⟨hx, -⟩ | e | ⟨hx, -⟩)
      · exact hx
      · rw [e]
        exact hi
      · exact hx

/-- **Every element below the seed `i` has a representative with support below `i`.** -/
theorem below_seed {p : Ult S} {i : I} (h : p < seed S i) :
    ∃ g : Fn I Ω, p = mk S g ∧ ∀ j ∈ g.F, j < i := by
  classical
  haveI : Nonempty Ω := nonempty_of_normalMeasure (S i)
  obtain ⟨g0, rfl⟩ : ∃ g0, p = mk S g0 := ⟨out S p, (mk_out S p).symm⟩
  have h0 : AE S {s | g0.f s < s i} := h
  let F := g0.F ∪ {i}
  have iF : i ∈ F := Finset.mem_union_right _ (Finset.mem_singleton_self i)
  have hS : Sup F {s : I → Ω | g0.f s < s i} := by
    intro s s' a (l : g0.f s < s i)
    change g0.f s' < s' i
    rw [← g0.sup s s' fun j hj => a j (Finset.mem_union_left _ hj), ← a i iF]
    exact l
  have hQ := h0.at hS
  let L1 := (srt F).filter (· < i)
  let L2 := (srt F).filter (i < ·)
  have sp : srt F = L1 ++ i :: L2 := split_at (srt_pairwise F) (mem_srt.mpr iF)
  have iL2 : i ∉ L2 := fun m => lt_irrefl i (by simpa using (List.mem_filter.mp m).2)
  let g' : (I → Ω) → Ω := fun s =>
    Classical.epsilon fun c => Q S (i :: L2) {s' | g0.f s' = c} s
  let F1 := F.filter (· < i)
  have supc : ∀ c, Sup F {s : I → Ω | g0.f s = c} := fun c s s' a (e : g0.f s = c) =>
    show g0.f s' = c by
      rw [← g0.sup s s' fun j hj => a j (Finset.mem_union_left _ hj)]
      exact e
  have outF : ∀ j ∈ F, j ∉ i :: L2 → j ∈ F1 := by
    intro j hj hn
    refine Finset.mem_filter.mpr ⟨hj, ?_⟩
    rcases lt_trichotomy j i with l | e | l
    · exact l
    · exact absurd (by simp [e]) hn
    · exact absurd (List.mem_cons_of_mem _
        (List.mem_filter.mpr ⟨mem_srt.mpr hj, by simpa using l⟩)) hn
  have g's : ∀ s s' : I → Ω, (∀ j ∈ F1, s j = s' j) → g' s = g' s' := by
    intro s s' a
    have e : (fun c => Q S (i :: L2) {s' | g0.f s' = c} s) =
        (fun c => Q S (i :: L2) {s' | g0.f s' = c} s') := by
      funext c
      apply propext
      exact ⟨Q_cong S (supc c) _ _ _ fun j hj hn => a j (outF j hj hn),
        Q_cong S (supc c) _ _ _ fun j hj hn => (a j (outF j hj hn)).symm⟩
    exact congrArg (Classical.epsilon (α := Ω)) e
  refine ⟨⟨g', F1, g's⟩, (mk_eq S).mpr ?_, fun j hj => (Finset.mem_filter.mp hj).2⟩
  have hS' : Sup F {s : I → Ω | g0.f s = g' s} := by
    intro s s' a (e : g0.f s = g' s)
    change g0.f s' = g' s'
    rw [← g0.sup s s' fun j hj => a j (Finset.mem_union_left _ hj),
      ← g's s s' fun j hj => a j (Finset.mem_filter.mp hj).1]
    exact e
  refine ae_of_sup hS' fun b => ?_
  have hb := hQ b
  rw [sp, Q_append] at hb ⊢
  refine Q_mono S _ ?_ _ hb
  intro s (hs : Q S (i :: L2) {s' | g0.f s' < s' i} s)
  change Q S (i :: L2) {s' | g0.f s' = g' s'} s
  have ex := Q_regressive S g0.f i L2 iL2 s hs
  have sp' : Q S (i :: L2) {s' | g0.f s' = g' s} s := Classical.epsilon_spec ex
  refine Q_mono S _ ?_ _ (Q_fix S _ _ _ sp')
  rintro s' ⟨e, fx⟩
  change g0.f s' = g' s'
  rw [show g0.f s' = g' s from e]
  refine g's s s' fun j hj => ?_
  have ji : j < i := (Finset.mem_filter.mp hj).2
  refine (fx j fun m => ?_).symm
  rcases List.mem_cons.mp m with e' | m'
  · exact lt_irrefl _ (e' ▸ ji)
  · exact lt_asymm ji (by simpa using (List.mem_filter.mp m').2)

/-! ### Maps of index sets -/

section Shift

variable {J : Type v} [LinearOrder J] (S' : J → NormalMeasure Ω)
  {σ : I → J}

/-- The function `s ↦ g (s ∘ σ)`. -/
def Fn.comp (g : Fn I Ω) (σ : I → J) : Fn J Ω :=
  ⟨fun s => g.f (s ∘ σ), g.F.image σ, fun _ _ a =>
    g.sup _ _ fun i hi => a (σ i) (Finset.mem_image_of_mem σ hi)⟩

variable (hσ : StrictMono σ) (hm : ∀ i, S' (σ i) = S i)

include hσ hm

theorem Q_map : ∀ (L : List I) (T : Set (I → Ω)) (b : J → Ω),
    Q S' (L.map σ) {s | s ∘ σ ∈ T} b ↔ Q S L T (b ∘ σ)
  | [], _, _ => Iff.rfl
  | i :: L, T, b => by
    have es : {x | Q S' (L.map σ) {s | s ∘ σ ∈ T} (Function.update b (σ i) x)} =
        {x | Q S L T (Function.update (b ∘ σ) i x)} := by
      ext x
      change Q S' (L.map σ) {s | s ∘ σ ∈ T} (Function.update b (σ i) x) ↔
        Q S L T (Function.update (b ∘ σ) i x)
      rw [← Function.update_comp_eq_of_injective b hσ.injective i x]
      exact Q_map L T _
    change {x | Q S' (L.map σ) {s | s ∘ σ ∈ T} (Function.update b (σ i) x)} ∈ (S' (σ i)).U ↔
      {x | Q S L T (Function.update (b ∘ σ) i x)} ∈ (S i).U
    rw [es, hm i]

theorem ae_comp {T : Set (I → Ω)} (h : AE S T) : AE S' {s : J → Ω | s ∘ σ ∈ T} := by
  classical
  obtain ⟨F, T0, s0, hS, hQ⟩ := h
  have el : srt (F.image σ) = (srt F).map σ := by
    refine (srt_unique ?_ fun j => ?_).symm
    · exact List.pairwise_map.mpr ((srt_pairwise F).imp fun l => hσ l)
    · simp [mem_srt]
  refine ⟨F.image σ, {s | s ∘ σ ∈ T0}, fun s hs => s0 hs, ?_, fun b => ?_⟩
  · intro s s' a hs
    exact hS _ _ (fun i hi => a (σ i) (Finset.mem_image_of_mem σ hi)) hs
  · rw [el, Q_map S S' hσ hm]
    exact hQ _

/-- The map of ultrapowers given by a map of index sets. -/
def emb : Ult S → Ult S' :=
  Quotient.lift (s := Fn.setoid S) (fun g => mk S' (g.comp σ)) (by
    intro g g' (h : AE S {s | g.f s = g'.f s})
    exact (mk_eq S').mpr (ae_comp S S' hσ hm h))

theorem emb_mk (g : Fn I Ω) : emb S S' hσ hm (mk S g) = mk S' (g.comp σ) := rfl

theorem emb_strictMono : StrictMono (emb S S' hσ hm) := by
  intro p q
  refine Quotient.inductionOn₂ p q fun g g' (h : AE S {s | g.f s < g'.f s}) => ?_
  exact ae_comp S S' hσ hm h

theorem emb_seed (i : I) : emb S S' hσ hm (seed S i) = seed S' (σ i) :=
  (mk_eq S').mpr (ae_of_forall S' fun _ => rfl)

theorem emb_konst (c : Ω) : emb S S' hσ hm (konst S c) = konst S' c :=
  (mk_eq S').mpr (ae_of_forall S' fun _ => rfl)

end Shift

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.fusion
#print axioms LogicUnity.CrossRepo.MixedIter.pres
#print axioms LogicUnity.CrossRepo.MixedIter.below_seed
#print axioms LogicUnity.CrossRepo.MixedIter.emb_strictMono

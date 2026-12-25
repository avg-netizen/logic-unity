import Kreisel

/-! Not part of our library (needs outside modules, see `zfc-total-f/outside/OutsideBridge.lean`).

**`hasPath_sigma`**: every true Σ¹₁ sentence is an axiom `HasPath` (`Kreisel.lean`): it follows in Z₂ from a true sentence "the arithmetical relation χ
has a non-empty set without minimal element". Σ¹₁ here: `∃ X₁ … ∃ X_k A`, `A` without quantifiers over sets and without equations between sets.

The relation χ extends finite pieces of a function that gives the sets and the witnesses for the quantifiers `∃ x` in A; a piece is admitted if it
does not contradict A (`Ap`). In the numbers the true sets and witnesses give a path. In a model of Z₂ a set without minimal element gives, by always
taking the least next value, one function all pieces of which are admitted, and so sets with A (`ap_limit`). This is the usual normal form for Σ¹₁. -/
namespace QiOutside

open LogicUnity.CrossRepo.BoundedForm (Tm)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

variable {M : Str} {B F : SortContext sig}

/-- No quantifiers over sets and no equations between sets. -/
abbrev NoSets {B F} (A : Formula sig B F) : Prop := Item1ComparisonEvidence.Supported (· = N) (fun _ => True) A

/-- The variables for sets. -/
abbrev SV (B F : SortContext sig) := Variable B S ⊕ Variable F S

/-- The set of a variable. -/
def sval (η : Env M B F) : SV B F → Real M
  | .inl x => η.boundVal x
  | .inr x => η.freeVal x

/-- The variable of a term for a set. -/
def setVar : {s : sig.SortSymbol} → Term sig B F s → s = S → SV B F
  | _, .bvar x, h => .inl (h ▸ x)
  | _, .fvar x, h => .inr (h ▸ x)
  | _, .app _ _, h => nomatch h

theorem setVar_eval (η : Env M B F) (X : ST B F) : X.eval η = sval η (setVar X rfl) := by
  have : ∀ {s : sig.SortSymbol} (X : Term sig B F s) (h : s = S), X.eval η = h ▸ sval η (setVar X h) := by
    intro s X h
    cases X with
    | bvar x => subst h; rfl
    | fvar x => subst h; rfl
    | app f a => cases h
  exact this X rfl

/-- A partial function on the numbers of a structure, as its graph. -/
abbrev PF (M : Str) := Num M → Num M → Prop

/-- Part k of a partial function. -/
def part (k : Num M) (W : PF M) : PF M := fun r w => W (pair k r) w

def oldSets (U : SV B F → PF M) : SV (N :: B) F → PF M
  | .inl (.there x) => U (.inl x)
  | .inr x => U (.inr x)

/-- `A` (for `b = true`) or `¬ A` (for `b = false`) is not contradicted by the pieces `U` of the sets (value 0: in the set) and `W` of the witnesses. -/
def Ap : {B F : SortContext sig} → Formula sig B F → Bool → Env M B F → (SV B F → PF M) → PF M → Prop
  | _, _, .falsum, b, _, _, _ => b = false
  | _, _, .truth, b, _, _, _ => b = true
  | _, _, .rel _ (.cons t (.cons X .nil)), b, η, U, _ => ∀ w, U (setVar X rfl) (t.eval η) w → (w = zero M ↔ b = true)
  | _, _, .equal t u, b, η, _, _ => t.eval η = u.eval η ↔ b = true
  | _, _, .neg A, b, η, U, W => Ap A (!b) η U W
  | _, _, .conj A C, true, η, U, W => Ap A true η U (part (zero M) W) ∧ Ap C true η U (part (succ (zero M)) W)
  | _, _, .conj A C, false, η, U, W => Ap A false η U (part (zero M) W) ∨ Ap C false η U (part (succ (zero M)) W)
  | _, _, .disj A C, true, η, U, W => Ap A true η U (part (zero M) W) ∨ Ap C true η U (part (succ (zero M)) W)
  | _, _, .disj A C, false, η, U, W => Ap A false η U (part (zero M) W) ∧ Ap C false η U (part (succ (zero M)) W)
  | _, _, .imp A C, true, η, U, W => Ap A false η U (part (zero M) W) ∨ Ap C true η U (part (succ (zero M)) W)
  | _, _, .imp A C, false, η, U, W => Ap A true η U (part (zero M) W) ∧ Ap C false η U (part (succ (zero M)) W)
  | _, _, .iff A C, b, η, U, W => (Ap A true η U (part (zero M) W) ∧ Ap C b η U (part (succ (zero M)) W)) ∨
      (Ap A false η U (part (zero M) W) ∧ Ap C (!b) η U (part (succ (zero M)) W))
  | _, _, .forallE .num A, true, η, U, W => ∀ x : Num M, Ap A true (η.pushBound (sort := N) x) (oldSets U) (part x W)
  | _, _, .forallE .num A, false, η, U, W => ∀ w : Num M, W (pair (zero M) (zero M)) w →
      Ap A false (η.pushBound (sort := N) w) (oldSets U) (part (succ (zero M)) W)
  | _, _, .existsE .num A, true, η, U, W => ∀ w : Num M, W (pair (zero M) (zero M)) w →
      Ap A true (η.pushBound (sort := N) w) (oldSets U) (part (succ (zero M)) W)
  | _, _, .existsE .num A, false, η, U, W => ∀ x : Num M, Ap A false (η.pushBound (sort := N) x) (oldSets U) (part x W)
  | _, _, .forallE .set _, _, _, _, _ => False
  | _, _, .existsE .set _, _, _, _, _ => False

theorem old_mono {U U' : SV B F → PF M} (h : ∀ X r w, U X r w → U' X r w) : ∀ X r w, oldSets U X r w → oldSets U' X r w :=
  fun X => match X with | .inl (.there x) => h (.inl x) | .inr x => h (.inr x)

/-- A piece of an admitted piece is admitted. -/
theorem ap_mono : ∀ {B F : SortContext sig} (A : Formula sig B F) (b : Bool) (η : Env M B F) {U U' : SV B F → PF M} {W W' : PF M},
    (∀ X r w, U X r w → U' X r w) → (∀ r w, W r w → W' r w) → Ap A b η U' W' → Ap A b η U W
  | _, _, .falsum, _, _, _, _, _, _, _, _, h => h
  | _, _, .truth, _, _, _, _, _, _, _, _, h => h
  | _, _, .rel _ (.cons _ (.cons _ .nil)), _, _, _, _, _, _, hU, _, h => fun w hw => h w (hU _ _ _ hw)
  | _, _, .equal _ _, _, _, _, _, _, _, _, _, h => h
  | _, _, .neg A, _, _, _, _, _, _, hU, hW, h => ap_mono A _ _ hU hW h
  | _, _, .conj A C, true, _, _, _, _, _, hU, hW, h => ⟨ap_mono A _ _ hU (fun _ _ => hW _ _) h.1, ap_mono C _ _ hU (fun _ _ => hW _ _) h.2⟩
  | _, _, .conj A C, false, _, _, _, _, _, hU, hW, h => h.imp (ap_mono A _ _ hU fun _ _ => hW _ _) (ap_mono C _ _ hU fun _ _ => hW _ _)
  | _, _, .disj A C, true, _, _, _, _, _, hU, hW, h => h.imp (ap_mono A _ _ hU fun _ _ => hW _ _) (ap_mono C _ _ hU fun _ _ => hW _ _)
  | _, _, .disj A C, false, _, _, _, _, _, hU, hW, h => ⟨ap_mono A _ _ hU (fun _ _ => hW _ _) h.1, ap_mono C _ _ hU (fun _ _ => hW _ _) h.2⟩
  | _, _, .imp A C, true, _, _, _, _, _, hU, hW, h => h.imp (ap_mono A _ _ hU fun _ _ => hW _ _) (ap_mono C _ _ hU fun _ _ => hW _ _)
  | _, _, .imp A C, false, _, _, _, _, _, hU, hW, h => ⟨ap_mono A _ _ hU (fun _ _ => hW _ _) h.1, ap_mono C _ _ hU (fun _ _ => hW _ _) h.2⟩
  | _, _, .iff A C, _, _, _, _, _, _, hU, hW, h =>
    h.imp (fun h => ⟨ap_mono A _ _ hU (fun _ _ => hW _ _) h.1, ap_mono C _ _ hU (fun _ _ => hW _ _) h.2⟩)
      (fun h => ⟨ap_mono A _ _ hU (fun _ _ => hW _ _) h.1, ap_mono C _ _ hU (fun _ _ => hW _ _) h.2⟩)
  | _, _, .forallE .num A, true, _, _, _, _, _, hU, hW, h => fun x => ap_mono A _ _ (old_mono hU) (fun _ _ => hW _ _) (h x)
  | _, _, .forallE .num A, false, _, _, _, _, _, hU, hW, h => fun w hw => ap_mono A _ _ (old_mono hU) (fun _ _ => hW _ _) (h w (hW _ _ hw))
  | _, _, .existsE .num A, true, _, _, _, _, _, hU, hW, h => fun w hw => ap_mono A _ _ (old_mono hU) (fun _ _ => hW _ _) (h w (hW _ _ hw))
  | _, _, .existsE .num A, false, _, _, _, _, _, hU, hW, h => fun x => ap_mono A _ _ (old_mono hU) (fun _ _ => hW _ _) (h x)
  | _, _, .forallE .set _, _, _, _, _, _, _, _, _, h => h
  | _, _, .existsE .set _, _, _, _, _, _, _, _, _, h => h

/-! ### In the numbers -/

/-- The piece given by a function. -/
def ofFun (g : ℕ → ℕ) : PF fullModel := fun r w => w = g r

open Classical in
/-- The set `X` as a function. -/
noncomputable def ofSet (P : ℕ → Prop) (n : ℕ) : ℕ := if P n then 0 else 1

theorem pair_inj {a b c d : ℕ} (h : pair (M := fullModel) a b = pair (M := fullModel) c d) : a = c ∧ b = d :=
  Z2BM4.DiagramPairing.injective fullModel_models h

/-- Functions put together. -/
theorem glue (g : ℕ → ℕ → ℕ) : ∃ f : ℕ → ℕ, ∀ k, part (M := fullModel) k (ofFun f) = ofFun (g k) := by
  classical
  refine ⟨fun x => if h : ∃ k r, pair (M := fullModel) k r = x then g h.choose h.choose_spec.choose else 0, fun k => ?_⟩
  funext r w
  have h : ∃ k' r', pair (M := fullModel) k' r' = pair (M := fullModel) k r := ⟨k, r, rfl⟩
  obtain ⟨e1, e2⟩ := pair_inj h.choose_spec.choose_spec
  simp only [part, ofFun, dif_pos h]
  rw [e2, e1]

theorem glue2 (g g' : ℕ → ℕ) : ∃ f : ℕ → ℕ, part (M := fullModel) (zero fullModel) (ofFun f) = ofFun g ∧
    part (M := fullModel) (succ (zero fullModel)) (ofFun f) = ofFun g' := by
  obtain ⟨f, h⟩ := glue fun k => if k = 0 then g else g'
  exact ⟨f, h 0, h 1⟩

/-- The sets of an environment. -/
noncomputable def setsOf (η : Env fullModel B F) (X : SV B F) : PF fullModel := ofFun (ofSet (sval η X))

theorem old_setsOf (η : Env fullModel B F) (x : ℕ) : oldSets (setsOf η) = setsOf (η.pushBound (sort := N) x) := by
  funext X; match X with | .inl (.there X) => rfl | .inr X => rfl

/-- **If A (or ¬A) is true, there are witnesses such that all is admitted.** -/
theorem ap_true : ∀ {B F : SortContext sig} (A : Formula sig B F), NoSets A → ∀ (b : Bool) (η : Env fullModel B F), (A.satisfies η ↔ b = true) →
    ∃ g : ℕ → ℕ, Ap A b η (setsOf η) (ofFun g)
  | _, _, .falsum, _, b, η, h => ⟨id, by simpa [Formula.satisfies, Ap] using h⟩
  | _, _, .truth, _, b, η, h => ⟨id, by simpa [Formula.satisfies, Ap] using h⟩
  | _, _, .rel _ (.cons t (.cons X .nil)), _, b, η, h => ⟨id, by
      rintro w rfl
      rw [← h]
      change (ofSet _ _ = 0) ↔ (X.eval η : ℕ → Prop) (t.eval η)
      rw [setVar_eval, ofSet]
      split_ifs with c <;> simp [c]⟩
  | _, _, .equal t u, _, b, η, h => ⟨id, h⟩
  | _, _, .neg A, s, b, η, h => ap_true A s (!b) η (by
      have h : ¬ A.satisfies η ↔ b = true := h
      cases b <;> simp_all)
  | _, _, .conj A C, s, true, η, h => by
      have h : A.satisfies η ∧ C.satisfies η := h.2 rfl
      obtain ⟨g, hg⟩ := ap_true A s.1 true η (by simp [h.1]); obtain ⟨g', hg'⟩ := ap_true C s.2 true η (by simp [h.2])
      obtain ⟨f, e1, e2⟩ := glue2 g g'
      exact ⟨f, by rw [Ap, e1, e2]; exact ⟨hg, hg'⟩⟩
  | _, _, .conj A C, s, false, η, h => by
      have h : ¬ (A.satisfies η ∧ C.satisfies η) := fun c => by simpa using h.1 c
      by_cases a : A.satisfies η
      · obtain ⟨g', hg'⟩ := ap_true C s.2 false η (by simpa using fun c => h ⟨a, c⟩)
        obtain ⟨f, e1, e2⟩ := glue2 id g'
        exact ⟨f, by rw [Ap, e2]; exact .inr hg'⟩
      · obtain ⟨g, hg⟩ := ap_true A s.1 false η (by simpa using a)
        obtain ⟨f, e1, e2⟩ := glue2 g id
        exact ⟨f, by rw [Ap, e1]; exact .inl hg⟩
  | _, _, .disj A C, s, true, η, h => by
      have h : A.satisfies η ∨ C.satisfies η := h.2 rfl
      by_cases a : A.satisfies η
      · obtain ⟨g, hg⟩ := ap_true A s.1 true η (by simp [a])
        obtain ⟨f, e1, e2⟩ := glue2 g id
        exact ⟨f, by rw [Ap, e1]; exact .inl hg⟩
      · obtain ⟨g', hg'⟩ := ap_true C s.2 true η (by simp [h.resolve_left a])
        obtain ⟨f, e1, e2⟩ := glue2 id g'
        exact ⟨f, by rw [Ap, e2]; exact .inr hg'⟩
  | _, _, .disj A C, s, false, η, h => by
      have h : ¬ (A.satisfies η ∨ C.satisfies η) := fun c => by simpa using h.1 c
      obtain ⟨g, hg⟩ := ap_true A s.1 false η (by simpa using fun c => h (.inl c))
      obtain ⟨g', hg'⟩ := ap_true C s.2 false η (by simpa using fun c => h (.inr c))
      obtain ⟨f, e1, e2⟩ := glue2 g g'
      exact ⟨f, by rw [Ap, e1, e2]; exact ⟨hg, hg'⟩⟩
  | _, _, .imp A C, s, true, η, h => by
      have h : A.satisfies η → C.satisfies η := h.2 rfl
      by_cases a : A.satisfies η
      · obtain ⟨g', hg'⟩ := ap_true C s.2 true η (by simp [h a])
        obtain ⟨f, e1, e2⟩ := glue2 id g'
        exact ⟨f, by rw [Ap, e2]; exact .inr hg'⟩
      · obtain ⟨g, hg⟩ := ap_true A s.1 false η (by simpa using a)
        obtain ⟨f, e1, e2⟩ := glue2 g id
        exact ⟨f, by rw [Ap, e1]; exact .inl hg⟩
  | _, _, .imp A C, s, false, η, h => by
      have h : ¬ (A.satisfies η → C.satisfies η) := fun c => by simpa using h.1 c
      rw [Classical.not_imp] at h
      obtain ⟨g, hg⟩ := ap_true A s.1 true η (by simp [h.1])
      obtain ⟨g', hg'⟩ := ap_true C s.2 false η (by simpa using h.2)
      obtain ⟨f, e1, e2⟩ := glue2 g g'
      exact ⟨f, by rw [Ap, e1, e2]; exact ⟨hg, hg'⟩⟩
  | _, _, .iff A C, s, b, η, h => by
      have h : (A.satisfies η ↔ C.satisfies η) ↔ b = true := h
      by_cases a : A.satisfies η
      · obtain ⟨g, hg⟩ := ap_true A s.1 true η (by simp [a])
        obtain ⟨g', hg'⟩ := ap_true C s.2 b η (by simpa [a] using h)
        obtain ⟨f, e1, e2⟩ := glue2 g g'
        exact ⟨f, by rw [Ap, e1, e2]; exact .inl ⟨hg, hg'⟩⟩
      · obtain ⟨g, hg⟩ := ap_true A s.1 false η (by simpa using a)
        obtain ⟨g', hg'⟩ := ap_true C s.2 (!b) η (by cases b <;> simp_all)
        obtain ⟨f, e1, e2⟩ := glue2 g g'
        exact ⟨f, by rw [Ap, e1, e2]; exact .inr ⟨hg, hg'⟩⟩
  | _, _, .forallE .num A, s, true, η, h => by
      have h : ∀ x : ℕ, A.satisfies (η.pushBound (sort := N) x) := h.2 rfl
      choose g hg using fun x : ℕ => ap_true A s.2 true (η.pushBound (sort := N) x) (by simp [h x])
      obtain ⟨f, e⟩ := glue g
      exact ⟨f, by rw [Ap]; intro x; rw [e x, old_setsOf]; exact hg x⟩
  | _, _, .forallE .num A, s, false, η, h => by
      have h : ¬ ∀ x : ℕ, A.satisfies (η.pushBound (sort := N) x) := fun c => by simpa using h.1 c
      obtain ⟨x, h⟩ := not_forall.1 h
      obtain ⟨g, hg⟩ := ap_true A s.2 false (η.pushBound (sort := N) x) (by simpa using h)
      obtain ⟨f, e1, e2⟩ := glue2 (fun _ => x) g
      exact ⟨f, by
        rw [Ap]; intro w hw
        have : ofFun (fun _ => x) (zero fullModel) w := e1 ▸ hw
        obtain rfl : w = x := this
        rw [e2, old_setsOf]; exact hg⟩
  | _, _, .existsE .num A, s, true, η, h => by
      have h : ∃ x : ℕ, A.satisfies (η.pushBound (sort := N) x) := h.2 rfl
      obtain ⟨x, h⟩ := h
      obtain ⟨g, hg⟩ := ap_true A s.2 true (η.pushBound (sort := N) x) (by simp [h])
      obtain ⟨f, e1, e2⟩ := glue2 (fun _ => x) g
      exact ⟨f, by
        rw [Ap]; intro w hw
        have : ofFun (fun _ => x) (zero fullModel) w := e1 ▸ hw
        obtain rfl : w = x := this
        rw [e2, old_setsOf]; exact hg⟩
  | _, _, .existsE .num A, s, false, η, h => by
      have h : ¬ ∃ x : ℕ, A.satisfies (η.pushBound (sort := N) x) := fun c => by simpa using h.1 c
      choose g hg using fun x : ℕ => ap_true A s.2 false (η.pushBound (sort := N) x) (by simpa using fun c => h ⟨x, c⟩)
      obtain ⟨f, e⟩ := glue g
      exact ⟨f, by rw [Ap]; intro x; rw [e x, old_setsOf]; exact hg x⟩
  | _, _, .forallE .set _, s, _, _, _ => nomatch s.1
  | _, _, .existsE .set _, s, _, _, _ => nomatch s.1

/-! ### In a model -/

/-- Pieces of functions, any two of which are comparable; together they are total. -/
structure Chain {I : Type} (U : I → SV B F → PF M) (W : I → PF M) : Prop where
  comp : ∀ i j, ((∀ X r w, U i X r w → U j X r w) ∧ ∀ r w, W i r w → W j r w) ∨ ((∀ X r w, U j X r w → U i X r w) ∧ ∀ r w, W j r w → W i r w)
  total : ∀ r, ∃ i w, W i r w

theorem Chain.part {I : Type} {U : I → SV B F → PF M} {W : I → PF M} (h : Chain U W) (k : Num M) : Chain U fun i => part k (W i) :=
  ⟨fun i j => (h.comp i j).imp (fun h => ⟨h.1, fun _ _ => h.2 _ _⟩) (fun h => ⟨h.1, fun _ _ => h.2 _ _⟩), fun r => h.total _⟩
theorem Chain.old {I : Type} {U : I → SV B F → PF M} {W : I → PF M} (h : Chain U W) : Chain (fun i => oldSets (U i)) W :=
  ⟨fun i j => (h.comp i j).imp (fun h => ⟨old_mono h.1, h.2⟩) (fun h => ⟨old_mono h.1, h.2⟩), h.total⟩

/-- The sets of the environment are given by the pieces together. -/
def Gives {I : Type} (U : I → SV B F → PF M) (η : Env M B F) : Prop :=
  ∀ X n, ∃ i w, U i X n w ∧ (w = zero M ↔ member n (sval η X))

theorem Gives.old {I : Type} {U : I → SV B F → PF M} {η : Env M B F} (h : Gives U η) (x : Num M) :
    Gives (fun i => oldSets (U i)) (η.pushBound (sort := N) x) := fun X => match X with | .inl (.there X) => h (.inl X) | .inr X => h (.inr X)

theorem Chain.or {I : Type} {U : I → SV B F → PF M} {W : I → PF M} (h : Chain U W) {A C : Formula sig B F} {b c : Bool} {η : Env M B F}
    {k l : Num M} (a : ∀ i, Ap A b η (U i) (QiOutside.part k (W i)) ∨ Ap C c η (U i) (QiOutside.part l (W i))) :
    (∀ i, Ap A b η (U i) (QiOutside.part k (W i))) ∨ ∀ i, Ap C c η (U i) (QiOutside.part l (W i)) := by
  by_contra no
  obtain ⟨h1, h2⟩ := not_or.1 no
  obtain ⟨i, hi⟩ := not_forall.1 h1
  obtain ⟨j, hj⟩ := not_forall.1 h2
  rcases h.comp i j with ⟨u, w⟩ | ⟨u, w⟩
  · exact (a j).elim (fun x => hi (ap_mono A b η u (fun _ _ => w _ _) x)) hj
  · exact (a i).elim hi (fun x => hj (ap_mono C c η u (fun _ _ => w _ _) x))

/-- A value for the quantifier. -/
theorem Chain.wit {I : Type} {U : I → SV B F → PF M} {W : I → PF M} (h : Chain U W) {A : Formula sig (N :: B) F} {b : Bool} {η : Env M B F}
    (a : ∀ i, ∀ w : Num M, W i (pair (zero M) (zero M)) w → Ap A b (η.pushBound (sort := N) w) (oldSets (U i)) (QiOutside.part (succ (zero M)) (W i))) :
    ∃ w : Num M, ∀ i, Ap A b (η.pushBound (sort := N) w) (oldSets (U i)) (QiOutside.part (succ (zero M)) (W i)) := by
  obtain ⟨i, w, hw⟩ := h.total (pair (zero M) (zero M))
  refine ⟨w, fun j => ?_⟩
  rcases h.comp i j with ⟨u, v⟩ | ⟨u, v⟩
  · exact a j w (v _ _ hw)
  · exact ap_mono A b _ (old_mono u) (fun _ _ => v _ _) (a i w hw)

/-- **If all pieces are admitted, A (or ¬A) holds.** -/
theorem ap_limit {I : Type} : ∀ {B F : SortContext sig} (A : Formula sig B F) (b : Bool) (η : Env M B F) {U : I → SV B F → PF M}
    {W : I → PF M}, Chain U W → Gives U η → (∀ i, Ap A b η (U i) (W i)) → (A.satisfies η ↔ b = true)
  | _, _, .falsum, b, η, _, _, h, _, a => by obtain ⟨i, _⟩ := h.total (zero M); have := a i; simp_all [Ap, Formula.satisfies]
  | _, _, .truth, b, η, _, _, h, _, a => by obtain ⟨i, _⟩ := h.total (zero M); have := a i; simp_all [Ap, Formula.satisfies]
  | _, _, .rel _ (.cons t (.cons X .nil)), b, η, _, _, _, g, a => by
      obtain ⟨i, w, h1, h2⟩ := g (setVar X rfl) (t.eval η)
      rw [← a i w h1, h2]
      change member (t.eval η) (X.eval η) ↔ _
      rw [setVar_eval]
  | _, _, .equal t u, b, η, _, _, h, _, a => by obtain ⟨i, _⟩ := h.total (zero M); exact a i
  | _, _, .neg A, b, η, _, _, h, g, a => by
      have := ap_limit A (!b) η h g a
      change ¬ A.satisfies η ↔ _
      rw [this]; cases b <;> simp
  | _, _, .conj A C, true, η, _, _, h, g, a => by
      have x := ap_limit A true η (h.part _) g fun i => (a i).1; have y := ap_limit C true η (h.part _) g fun i => (a i).2
      change A.satisfies η ∧ C.satisfies η ↔ _
      simp_all
  | _, _, .conj A C, false, η, _, _, h, g, a => by
      change A.satisfies η ∧ C.satisfies η ↔ _
      rcases h.or a with a | a
      · have := ap_limit A false η (h.part _) g a; simp_all
      · have := ap_limit C false η (h.part _) g a; simp_all
  | _, _, .disj A C, true, η, _, _, h, g, a => by
      change A.satisfies η ∨ C.satisfies η ↔ _
      rcases h.or a with a | a
      · have := ap_limit A true η (h.part _) g a; simp_all
      · have := ap_limit C true η (h.part _) g a; simp_all
  | _, _, .disj A C, false, η, _, _, h, g, a => by
      have x := ap_limit A false η (h.part _) g fun i => (a i).1; have y := ap_limit C false η (h.part _) g fun i => (a i).2
      change A.satisfies η ∨ C.satisfies η ↔ _
      simp_all
  | _, _, .imp A C, true, η, _, _, h, g, a => by
      change (A.satisfies η → C.satisfies η) ↔ _
      rcases h.or a with a | a
      · have := ap_limit A false η (h.part _) g a; simp_all
      · have := ap_limit C true η (h.part _) g a; simp_all
  | _, _, .imp A C, false, η, _, _, h, g, a => by
      have x := ap_limit A true η (h.part _) g fun i => (a i).1; have y := ap_limit C false η (h.part _) g fun i => (a i).2
      change (A.satisfies η → C.satisfies η) ↔ _
      simp_all
  | _, _, .iff A C, b, η, U, W, h, g, a => by
      have two : (∀ i, Ap A true η (U i) (QiOutside.part (zero M) (W i)) ∧ Ap C b η (U i) (QiOutside.part (succ (zero M)) (W i))) ∨
          ∀ i, Ap A false η (U i) (QiOutside.part (zero M) (W i)) ∧ Ap C (!b) η (U i) (QiOutside.part (succ (zero M)) (W i)) := by
        by_contra no
        obtain ⟨h1, h2⟩ := not_or.1 no
        obtain ⟨i, hi⟩ := not_forall.1 h1
        obtain ⟨j, hj⟩ := not_forall.1 h2
        rcases h.comp i j with ⟨u, w⟩ | ⟨u, w⟩
        · exact (a j).elim (fun x => hi ⟨ap_mono A _ η u (fun _ _ => w _ _) x.1, ap_mono C _ η u (fun _ _ => w _ _) x.2⟩) hj
        · exact (a i).elim hi (fun x => hj ⟨ap_mono A _ η u (fun _ _ => w _ _) x.1, ap_mono C _ η u (fun _ _ => w _ _) x.2⟩)
      change (A.satisfies η ↔ C.satisfies η) ↔ _
      rcases two with a | a
      · have x := ap_limit A true η (h.part _) g fun i => (a i).1; have y := ap_limit C b η (h.part _) g fun i => (a i).2
        rw [x, y]; simp
      · have x := ap_limit A false η (h.part _) g fun i => (a i).1; have y := ap_limit C (!b) η (h.part _) g fun i => (a i).2
        rw [x, y]; cases b <;> simp
  | _, _, .forallE .num A, true, η, _, _, h, g, a => by
      have x := fun x => ap_limit A true (η.pushBound (sort := N) x) (h.old.part x) (g.old x) fun i => a i x
      change (∀ x, A.satisfies (η.pushBound (sort := N) x)) ↔ _
      simp_all
  | _, _, .forallE .num A, false, η, _, _, h, g, a => by
      obtain ⟨w, a⟩ := h.wit a
      have x := ap_limit A false (η.pushBound (sort := N) w) (h.old.part _) (g.old w) a
      change (∀ x, A.satisfies (η.pushBound (sort := N) x)) ↔ _
      simp only [Bool.false_eq_true, iff_false] at x ⊢
      exact fun c => x (c w)
  | _, _, .existsE .num A, true, η, _, _, h, g, a => by
      obtain ⟨w, a⟩ := h.wit a
      have x := ap_limit A true (η.pushBound (sort := N) w) (h.old.part _) (g.old w) a
      change (∃ x, A.satisfies (η.pushBound (sort := N) x)) ↔ _
      simp only [iff_true] at x ⊢
      exact ⟨w, x⟩
  | _, _, .existsE .num A, false, η, _, _, h, g, a => by
      have x := fun x => ap_limit A false (η.pushBound (sort := N) x) (h.old.part x) (g.old x) fun i => a i x
      change (∃ x, A.satisfies (η.pushBound (sort := N) x)) ↔ _
      simp_all
  | _, _, .forallE .set _, _, _, _, _, h, _, a => by obtain ⟨i, _⟩ := h.total (zero M); exact (a i).elim
  | _, _, .existsE .set _, _, _, _, _, h, _, a => by obtain ⟨i, _⟩ := h.total (zero M); exact (a i).elim

/-! ### The formula for `Ap` -/

variable {n : ℕ}

def partF (t : Tm n) (w : Fm (n + 2)) : Fm (n + 2) := w.sub (Fin.cons (tpair (twk (twk t)) (.var 0)) (Fin.cons (.var 1) fun i => .var i.succ.succ))
def upF (w : Fm (n + 2)) : Fm (n + 3) := w.sub (Fin.cons (.var 0) (Fin.cons (.var 1) fun i => .var i.succ.succ.succ))

/-- The partial function of a formula. -/
def pf (P : Num M → Prop) (v : Fin n → Num M) (w : Fm (n + 2)) : PF M := fun a c => w.holds P (Fin.cons a (Fin.cons c v : Fin (n + 1) → Num M))

theorem pf_part (P : Num M → Prop) (v : Fin n → Num M) (t : Tm n) (w : Fm (n + 2)) : pf P v (partF t w) = part (tval v t) (pf P v w) := by
  funext a c
  refine propext ((Fm.holds_sub _ _ _ _).trans (Iff.of_eq ?_))
  unfold part pf
  congr 1; funext i
  refine Fin.cases ?_ (fun i => Fin.cases rfl (fun i => rfl) i) i
  simp only [Fin.cons_zero, tval_pair, tval_wk]; rfl

theorem pf_up (P : Num M → Prop) (v : Fin n → Num M) (x : Num M) (w : Fm (n + 2)) : pf P (Fin.cons x v : Fin (n + 1) → Num M) (upF w) = pf P v w := by
  funext a c
  refine propext ((Fm.holds_sub _ _ _ _).trans (Iff.of_eq ?_))
  unfold pf
  congr 1; funext i
  exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i

def oldF (u : SV B F → Fm (n + 2)) : SV (N :: B) F → Fm (n + 3)
  | .inl (.there x) => upF (u (.inl x))
  | .inr x => upF (u (.inr x))

theorem pf_old (P : Num M → Prop) (v : Fin n → Num M) (x : Num M) (u : SV B F → Fm (n + 2)) :
    (fun X => pf P (Fin.cons x v : Fin (n + 1) → Num M) (oldF u X)) = oldSets fun X => pf P v (u X) := by
  funext X
  match X with
  | .inl (.there X) => exact pf_up P v x _
  | .inr X => exact pf_up P v x _

/-- `p` says that A (or ¬A) is not contradicted. -/
def Says (A : Formula sig B F) (b : Bool) (e : Variable B N → Tm n) (f : Variable F N → Tm n) (u : SV B F → Fm (n + 2)) (w : Fm (n + 2))
    (p : Fm n) : Prop := ∀ (M : Str) (P : Num M → Prop) (v : Fin n → Num M) (η : Env M B F), Fits e f v η →
      (p.holds P v ↔ Ap A b η (fun X => pf P v (u X)) (pf P v w))

def orF (p q : Fm n) : Fm n := .neg (.conj (.neg p) (.neg q))
theorem orF_holds (P : Num M → Prop) (v : Fin n → Num M) (p q : Fm n) : (orF p q).holds P v ↔ p.holds P v ∨ q.holds P v := by
  simp only [orF, Fm.holds]; tauto

theorem says_ex : ∀ {B F : SortContext sig} (A : Formula sig B F), NoSets A → ∀ (b : Bool) {n : ℕ} (e : Variable B N → Tm n)
    (f : Variable F N → Tm n) (u : SV B F → Fm (n + 2)) (w : Fm (n + 2)), ∃ p, Says A b e f u w p := by
  have and2 : ∀ {B F : SortContext sig} {A C : Formula sig B F} {b c : Bool} {n : ℕ} {e : Variable B N → Tm n} {f : Variable F N → Tm n}
      {u : SV B F → Fm (n + 2)} {w : Fm (n + 2)} {p q : Fm n}, Says A b e f u (partF .zero w) p → Says C c e f u (partF (.succ .zero) w) q →
      ∀ (M : Str) (P : Num M → Prop) (v : Fin n → Num M) (η : Env M B F), Fits e f v η →
      ((p.holds P v ↔ Ap A b η (fun X => pf P v (u X)) (part (zero M) (pf P v w))) ∧
       (q.holds P v ↔ Ap C c η (fun X => pf P v (u X)) (part (succ (zero M)) (pf P v w)))) := by
    intro B F A C b c n e f u w p q hp hq M P v η h
    have h1 := hp M P v η h; have h2 := hq M P v η h
    rw [pf_part] at h1 h2; exact ⟨h1, h2⟩
  have bind : ∀ {B F : SortContext sig} {A : Formula sig (N :: B) F} {b : Bool} {n : ℕ} {e : Variable B N → Tm n} {f : Variable F N → Tm n}
      {u : SV B F → Fm (n + 2)} {w : Fm (n + 2)} {t : Tm (n + 1)} {p : Fm (n + 1)}, Says A b (econs e) (fun y => twk (f y)) (oldF u) (partF t (upF w)) p →
      ∀ (M : Str) (P : Num M → Prop) (v : Fin n → Num M) (η : Env M B F), Fits e f v η → ∀ x : Num M,
      (p.holds P (Fin.cons x v) ↔ Ap A b (η.pushBound (sort := N) x) (oldSets fun X => pf P v (u X))
        (part (tval (Fin.cons x v : Fin (n + 1) → Num M) t) (pf P v w))) := by
    intro B F A b n e f u w t p hp M P v η h x
    have := hp M P _ _ (h.push x)
    rwa [pf_part, pf_up, pf_old] at this
  have wit : ∀ {B F : SortContext sig} {A : Formula sig (N :: B) F} {b : Bool} {n : ℕ} {e : Variable B N → Tm n} {f : Variable F N → Tm n}
      {u : SV B F → Fm (n + 2)} {w : Fm (n + 2)} {p : Fm (n + 1)}, Says A b (econs e) (fun y => twk (f y)) (oldF u) (partF (.succ .zero) (upF w)) p →
      ∃ q : Fm n, ∀ (M : Str) (P : Num M → Prop) (v : Fin n → Num M) (η : Env M B F), Fits e f v η →
      (q.holds P v ↔ ∀ x : Num M, pf P v w (pair (zero M) (zero M)) x → Ap A b (η.pushBound (sort := N) x) (oldSets fun X => pf P v (u X))
        (part (succ (zero M)) (pf P v w))) := by
    intro B F A b n e f u w p hp
    refine ⟨.all (orF (.neg (w.sub (Fin.cons (tpair .zero .zero) (Fin.cons (.var 0) fun i => .var i.succ)))) p), fun M P v η h => ?_⟩
    refine forall_congr' fun x => ?_
    rw [orF_holds, bind hp M P v η h x]
    have : (w.sub (Fin.cons (tpair .zero .zero) (Fin.cons (.var 0) fun i => .var i.succ))).holds P (Fin.cons x v : Fin (n + 1) → Num M) ↔
        pf P v w (pair (zero M) (zero M)) x := by
      refine (Fm.holds_sub _ _ _ _).trans (Iff.of_eq ?_)
      unfold pf
      congr 1; funext i
      exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i
    simp only [Fm.holds, this]
    exact imp_iff_not_or.symm
  intro B F A
  induction A with
  | falsum => intro _ b n e f u w; cases b
              · exact ⟨.eq .zero .zero, fun M P v η _ => by simp [Fm.holds, Ap]⟩
              · exact ⟨.neg (.eq .zero .zero), fun M P v η _ => by simp [Fm.holds, Ap]⟩
  | truth => intro _ b n e f u w; cases b
             · exact ⟨.neg (.eq .zero .zero), fun M P v η _ => by simp [Fm.holds, Ap]⟩
             · exact ⟨.eq .zero .zero, fun M P v η _ => by simp [Fm.holds, Ap]⟩
  | rel r a =>
    intro _ b n e f u w
    match a with
    | .cons t (.cons X .nil) =>
      let q : Fm (n + 1) := (u (setVar X rfl)).sub (Fin.cons (twk (ofTerm e f t)) (Fin.cons (.var 0) fun i => .var i.succ))
      have hq : ∀ (M : Str) (P : Num M → Prop) (v : Fin n → Num M) (η : Env M _ _), Fits e f v η → ∀ x : Num M,
          (q.holds P (Fin.cons x v) ↔ pf P v (u (setVar X rfl)) (t.eval η) x) := fun M P v η h x => by
        refine (Fm.holds_sub _ _ _ _).trans (Iff.of_eq ?_)
        unfold pf
        congr 1; funext i
        refine Fin.cases ?_ (fun i => Fin.cases rfl (fun i => rfl) i) i
        exact (tval_wk v x _).trans (ofTerm_eval h t).symm
      cases b
      · refine ⟨.all (orF (.neg q) (.neg (.eq (.var 0) .zero))), fun M P v η h => forall_congr' fun x => ?_⟩
        rw [orF_holds]; simp only [Fm.holds, hq M P v η h]
        rw [← imp_iff_not_or]; simp [tval]
      · refine ⟨.all (orF (.neg q) (.eq (.var 0) .zero)), fun M P v η h => forall_congr' fun x => ?_⟩
        rw [orF_holds]; simp only [Fm.holds, hq M P v η h]
        rw [← imp_iff_not_or]; simp [tval]
  | equal t t' =>
    intro s b n e f u w
    obtain rfl : _ = N := s
    cases b
    · exact ⟨.neg (.eq (ofTerm e f t) (ofTerm e f t')), fun M P v η h => by simp [Fm.holds, Ap, ofTerm_eval h]⟩
    · exact ⟨.eq (ofTerm e f t) (ofTerm e f t'), fun M P v η h => by simp [Fm.holds, Ap, ofTerm_eval h]⟩
  | neg A ih => intro s b n e f u w; obtain ⟨p, hp⟩ := ih s (!b) e f u w; exact ⟨p, fun M P v η h => hp M P v η h⟩
  | conj A C ih jh =>
    intro s b n e f u w
    obtain ⟨p, hp⟩ := ih s.1 b e f u (partF .zero w); obtain ⟨q, hq⟩ := jh s.2 b e f u (partF (.succ .zero) w)
    cases b
    · exact ⟨orF p q, fun M P v η h => (orF_holds ..).trans (or_congr (and2 hp hq M P v η h).1 (and2 hp hq M P v η h).2)⟩
    · exact ⟨.conj p q, fun M P v η h => and_congr (and2 hp hq M P v η h).1 (and2 hp hq M P v η h).2⟩
  | disj A C ih jh =>
    intro s b n e f u w
    obtain ⟨p, hp⟩ := ih s.1 b e f u (partF .zero w); obtain ⟨q, hq⟩ := jh s.2 b e f u (partF (.succ .zero) w)
    cases b
    · exact ⟨.conj p q, fun M P v η h => and_congr (and2 hp hq M P v η h).1 (and2 hp hq M P v η h).2⟩
    · exact ⟨orF p q, fun M P v η h => (orF_holds ..).trans (or_congr (and2 hp hq M P v η h).1 (and2 hp hq M P v η h).2)⟩
  | imp A C ih jh =>
    intro s b n e f u w
    obtain ⟨p, hp⟩ := ih s.1 (!b) e f u (partF .zero w); obtain ⟨q, hq⟩ := jh s.2 b e f u (partF (.succ .zero) w)
    cases b
    · exact ⟨.conj p q, fun M P v η h => and_congr (and2 hp hq M P v η h).1 (and2 hp hq M P v η h).2⟩
    · exact ⟨orF p q, fun M P v η h => (orF_holds ..).trans (or_congr (and2 hp hq M P v η h).1 (and2 hp hq M P v η h).2)⟩
  | iff A C ih jh =>
    intro s b n e f u w
    obtain ⟨p, hp⟩ := ih s.1 true e f u (partF .zero w); obtain ⟨q, hq⟩ := jh s.2 b e f u (partF (.succ .zero) w)
    obtain ⟨p', hp'⟩ := ih s.1 false e f u (partF .zero w); obtain ⟨q', hq'⟩ := jh s.2 (!b) e f u (partF (.succ .zero) w)
    exact ⟨orF (.conj p q) (.conj p' q'), fun M P v η h => (orF_holds ..).trans
      (or_congr (and_congr (and2 hp hq M P v η h).1 (and2 hp hq M P v η h).2) (and_congr (and2 hp' hq' M P v η h).1 (and2 hp' hq' M P v η h).2))⟩
  | forallE s A ih =>
    intro hs b n e f u w
    obtain rfl : s = N := hs.1
    cases b
    · obtain ⟨p, hp⟩ := ih hs.2 false (econs e) (fun y => twk (f y)) (oldF u) (partF (.succ .zero) (upF w))
      exact wit hp
    · obtain ⟨p, hp⟩ := ih hs.2 true (econs e) (fun y => twk (f y)) (oldF u) (partF (.var 0) (upF w))
      exact ⟨.all p, fun M P v η h => forall_congr' fun x => bind hp M P v η h x⟩
  | existsE s A ih =>
    intro hs b n e f u w
    obtain rfl : s = N := hs.1
    cases b
    · obtain ⟨p, hp⟩ := ih hs.2 false (econs e) (fun y => twk (f y)) (oldF u) (partF (.var 0) (upF w))
      exact ⟨.all p, fun M P v η h => forall_congr' fun x => bind hp M P v η h x⟩
    · obtain ⟨p, hp⟩ := ih hs.2 true (econs e) (fun y => twk (f y)) (oldF u) (partF (.succ .zero) (upF w))
      exact wit hp

end QiOutside

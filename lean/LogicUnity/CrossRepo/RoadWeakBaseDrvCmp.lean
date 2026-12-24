import LogicUnity.CrossRepo.RoadWeakBaseDrvDef

/-!
# WEAK BASE: the completeness theorem for derivations in second-order arithmetic

**`complete`**: a sentence that is true in every two-sorted structure in which the sentences of T are true is derivable from T. **`exists_model`**: if no contradiction is derivable from T, then T has a model whose numbers and
sets are countable.

The proof is the one of Henkin, in stages. A `Stage` is a consistent set of formulas with N free number variables and K free set variables. Names are natural numbers: the name c < N stands for the variable number N - 1 - c, so a name
keeps its meaning when a new variable number 0 is added. `step`: for each formula with names there is a later stage that contains it or its negation, and in the second case a counterexample if the formula begins with ∀.
Along a sequence of stages that treats each formula with names at arbitrarily late stages (`Chain`), the numbers are the names modulo derivable equality and the sets are the names of set variables. `truth`: a formula is true there iff it
is derivable at all late stages.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

/-! ### Composition of substitutions -/

namespace Tm
theorem sub_sub {n m l : ℕ} (σ : Fin n → Tm m) (ρ : Fin m → Tm l) (t : Tm n) : (t.sub σ).sub ρ = t.sub fun i => (σ i).sub ρ := by
  induction t with
  | var => rfl
  | zero => rfl
  | one => rfl
  | add _ _ a b => simp only [sub, a, b]
  | mul _ _ a b => simp only [sub, a, b]
theorem sub_var {n : ℕ} (t : Tm n) : t.sub var = t := by
  induction t with
  | var => rfl
  | zero => rfl
  | one => rfl
  | add _ _ a b => simp only [sub, a, b]
  | mul _ _ a b => simp only [sub, a, b]
theorem up_eq {n : ℕ} (t : Tm n) : (up t : Tm (n+1)) = t.sub fun i => .var i.succ := rfl
theorem up_sub {n m : ℕ} (σ : Fin (n+1) → Tm m) (t : Tm n) : (up t : Tm (n+1)).sub σ = t.sub fun i => σ i.succ := sub_sub _ _ t
end Tm

theorem lft_comp {n m l : ℕ} (σ : Fin n → Tm m) (ρ : Fin m → Tm l) : (fun i => (lft σ i).sub (lft ρ)) = lft fun i => (σ i).sub ρ := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  exact (Tm.up_sub _ (σ i)).trans (Tm.sub_sub ρ _ (σ i)).symm

theorem Fml.sub_sub {n k : ℕ} (φ : Fml Tm n k) : ∀ {m l m' l' : ℕ} (σ : Fin n → Tm m) (τ : Fin k → Fin l) (σ' : Fin m → Tm m') (τ' : Fin l → Fin l'),
    (φ.sub σ τ).sub σ' τ' = φ.sub (fun i => (σ i).sub σ') fun i => τ' (τ i) := by
  induction φ with
  | eq s t => intros; simp only [Fml.sub, Tm.sub_sub]
  | lt s t => intros; simp only [Fml.sub, Tm.sub_sub]
  | mem t X => intros; simp only [Fml.sub, Tm.sub_sub]
  | not _ a => intros; simp only [Fml.sub, a]
  | and _ _ a b => intros; simp only [Fml.sub, a, b]
  | all _ a => intros; simp only [Fml.sub, a, lft_comp]
  | allS _ a =>
    intro m l m' l' σ τ σ' τ'
    simp only [Fml.sub, a]
    congr 2; funext i; exact Fin.cases rfl (fun _ => rfl) i
theorem Fml.sub_id {n k : ℕ} (φ : Fml Tm n k) : φ.sub Tm.var id = φ := by
  induction φ with
  | eq s t => simp only [Fml.sub, Tm.sub_var]
  | lt s t => simp only [Fml.sub, Tm.sub_var]
  | mem t X => simp only [Fml.sub, Tm.sub_var, id]
  | not _ a => simp only [Fml.sub, a]
  | and _ _ a b => simp only [Fml.sub, a, b]
  | @all n k φ a =>
    have : lft (Tm.var : Fin n → Tm n) = Tm.var := by funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    simp only [Fml.sub]; rw [this, a]
  | @allS n k φ a =>
    have : lftS (id : Fin k → Fin k) = id := by funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    simp only [Fml.sub]; rw [this, a]

/-! ### Stages -/

/-- A consistent set of formulas with N number variables and K set variables. -/
structure Stage where
  N : ℕ
  K : ℕ
  S : Set (Fml Tm N K)
  con : ¬ Prv S fls

/-- The term for the name c; 0 if c is not yet a name. -/
def vr (N c : ℕ) : Tm N := if h : c < N then .var ⟨N - 1 - c, by omega⟩ else .zero
/-- The set variable for the name c. -/
def sv {K c : ℕ} (h : c < K) : Fin K := ⟨K - 1 - c, by omega⟩
/-- The variables of an earlier stage at a later one. -/
def sh {N N' : ℕ} (h : N ≤ N') (i : Fin N) : Fin N' := ⟨i + (N' - N), by omega⟩

theorem vr_sh {N N' c : ℕ} (h : N ≤ N') (hc : c < N) : (vr N c).sub (fun i => .var (sh h i)) = vr N' c := by
  rw [vr, dif_pos hc, vr, dif_pos (hc.trans_le h)]
  exact congrArg Tm.var (Fin.ext (by simp only [sh]; omega))
theorem sv_sh {K K' c : ℕ} (h : K ≤ K') (hc : c < K) : sh h (sv hc) = sv (hc.trans_le h) := Fin.ext (by simp only [sh, sv]; omega)
theorem sh_succ {N : ℕ} : sh (Nat.le_succ N) = Fin.succ := funext fun i => Fin.ext (by simp only [sh, Fin.val_succ]; omega)
theorem sh_id {N : ℕ} : sh (le_refl N) = id := funext fun i => Fin.ext (by simp [sh])
theorem vr_last {N : ℕ} : vr (N+1) N = v0 := by rw [vr, dif_pos (Nat.lt_succ_self N)]; exact congrArg Tm.var (Fin.ext (by simp))
theorem vr_up {N c : ℕ} (hc : c < N) : vr (N+1) c = up (vr N c) := by rw [← vr_sh (Nat.le_succ N) hc, sh_succ]; rfl

/-- The formula φ with names for its variables is in the stage. -/
def In (A : Stage) {n k : ℕ} (φ : Fml Tm n k) (σ : Fin n → ℕ) (τ : Fin k → ℕ) : Prop := (∀ j, σ j < A.N) ∧ ∃ h : ∀ j, τ j < A.K, φ.sub (fun j => vr A.N (σ j)) (fun j => sv (h j)) ∈ A.S
def Ext (A B : Stage) : Prop := ∃ (hN : A.N ≤ B.N) (hK : A.K ≤ B.K), ∀ φ ∈ A.S, φ.sub (fun i => .var (sh hN i)) (sh hK) ∈ B.S

theorem Ext.refl (A : Stage) : Ext A A := ⟨le_rfl, le_rfl, fun φ h => by rw [sh_id, sh_id]; exact φ.sub_id.symm ▸ h⟩
theorem Ext.trans {A B C : Stage} (h : Ext A B) (k : Ext B C) : Ext A C := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨a', b', c'⟩ := k
  refine ⟨a.trans a', b.trans b', fun φ hφ => ?_⟩
  have := c' _ (c φ hφ)
  rw [Fml.sub_sub] at this
  convert this using 2
  · funext i; exact congrArg Tm.var (Fin.ext (by simp only [sh]; omega))
  · funext i; exact Fin.ext (by simp only [sh]; omega)
theorem In.mono {A B : Stage} (e : Ext A B) {n k : ℕ} {φ : Fml Tm n k} {σ : Fin n → ℕ} {τ : Fin k → ℕ} (h : In A φ σ τ) : In B φ σ τ := by
  obtain ⟨a, b, c⟩ := e; obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j => (h1 j).trans_le a, fun j => (h2 j).trans_le b, ?_⟩
  have := c _ h3
  rw [Fml.sub_sub] at this
  convert this using 2
  · funext j; exact (vr_sh a (h1 j)).symm
  · funext j; exact (sv_sh b (h2 j)).symm

/-- A new number variable, and perhaps new formulas. -/
def Stage.addN (A : Stage) (U : Set (Fml Tm (A.N+1) A.K)) (c : ¬ Prv (Fml.upN '' A.S ∪ U) fls) : Stage := ⟨A.N+1, A.K, _, c⟩
theorem ext_addN (A : Stage) (U : Set (Fml Tm (A.N+1) A.K)) (c : ¬ Prv (Fml.upN '' A.S ∪ U) fls) : Ext A (A.addN U c) :=
  ⟨Nat.le_succ _, le_rfl, fun φ h => .inl ⟨φ, h, by rw [Fml.upN]; congr 1; · exact funext fun i => congrArg Tm.var (congrFun sh_succ i).symm
                                                    · exact sh_id.symm⟩⟩
def Stage.addS (A : Stage) (U : Set (Fml Tm A.N (A.K+1))) (c : ¬ Prv (Fml.upS '' A.S ∪ U) fls) : Stage := ⟨A.N, A.K+1, _, c⟩
theorem ext_addS (A : Stage) (U : Set (Fml Tm A.N (A.K+1))) (c : ¬ Prv (Fml.upS '' A.S ∪ U) fls) : Ext A (A.addS U c) :=
  ⟨le_rfl, Nat.le_succ _, fun φ h => .inl ⟨φ, h, by rw [Fml.upS]; congr 1; · exact funext fun i => congrArg Tm.var (congrFun sh_id i).symm
                                                    · exact sh_succ.symm⟩⟩

theorem grow (A : Stage) : ∃ B, Ext A B ∧ A.N < B.N := by
  refine ⟨_, ext_addN A ∅ fun h => A.con ?_, Nat.lt_succ_self _⟩
  rw [Set.union_empty] at h
  exact h.allI.map (.allE .zero)

theorem wit_N (A : Stage) {n k : ℕ} {φ : Fml Tm (n+1) k} {σ : Fin n → ℕ} {τ : Fin k → ℕ} (h : In A ∼φ.all σ τ) : ∃ B, Ext A B ∧ A.N < B.N ∧ ∃ c, In B ∼φ (cns c σ) τ := by
  obtain ⟨h1, h2, h3⟩ := h
  let ψ : Fml Tm (A.N+1) A.K := φ.sub (lft fun j => vr A.N (σ j)) fun j => sv (h2 j)
  have c : ¬ Prv (Fml.upN '' A.S ∪ {∼ψ}) fls := fun h => by
    rw [Set.union_singleton] at h
    exact A.con (.bot h.raa.allI (.ax h3))
  refine ⟨_, ext_addN A _ c, Nat.lt_succ_self _, A.N, fun j => ?_, h2, .inr ?_⟩
  · refine Fin.cases (Nat.lt_succ_self _) (fun j => ?_) j; exact (h1 j).trans (Nat.lt_succ_self _)
  · refine congrArg Fml.not (?_ : φ.sub _ _ = φ.sub _ _)
    congr 1; funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact vr_last
    · exact vr_up (h1 j)
theorem wit_S (A : Stage) {n k : ℕ} {φ : Fml Tm n (k+1)} {σ : Fin n → ℕ} {τ : Fin k → ℕ} (h : In A ∼φ.allS σ τ) : ∃ B, Ext A B ∧ ∃ c, In B ∼φ σ (cns c τ) := by
  obtain ⟨h1, h2, h3⟩ := h
  let ψ : Fml Tm A.N (A.K+1) := φ.sub (fun j => vr A.N (σ j)) (lftS fun j => sv (h2 j))
  have c : ¬ Prv (Fml.upS '' A.S ∪ {∼ψ}) fls := fun h => by
    rw [Set.union_singleton] at h
    exact A.con (.bot h.raa.allSI (.ax h3))
  refine ⟨_, ext_addS A _ c, A.K, h1, fun j => ?_, .inr ?_⟩
  · refine Fin.cases (Nat.lt_succ_self _) (fun j => ?_) j; exact (h2 j).trans (Nat.lt_succ_self _)
  · refine congrArg Fml.not (?_ : φ.sub _ _ = φ.sub _ _)
    congr 1; funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact Fin.ext (show A.K + 1 - 1 - A.K = 0 by omega)
    · exact Fin.ext (show A.K + 1 - 1 - τ j = A.K - 1 - τ j + 1 by have := h2 j; omega)

/-- A counterexample, for formulas that begin with a quantifier. -/
def Wit (B : Stage) : {n k : ℕ} → Fml Tm n k → (Fin n → ℕ) → (Fin k → ℕ) → Prop
  | _, _, .all φ, σ, τ => ∃ c, In B ∼φ (cns c σ) τ
  | _, _, .allS φ, σ, τ => ∃ c, In B ∼φ σ (cns c τ)
  | _, _, _, _, _ => True
def Good (B : Stage) {n k : ℕ} (φ : Fml Tm n k) (σ : Fin n → ℕ) (τ : Fin k → ℕ) : Prop := In B φ σ τ ∨ (In B ∼φ σ τ ∧ Wit B φ σ τ)

theorem Wit.mono {A B : Stage} (e : Ext A B) {n k : ℕ} {φ : Fml Tm n k} {σ : Fin n → ℕ} {τ : Fin k → ℕ} (h : Wit A φ σ τ) : Wit B φ σ τ := by
  cases φ with
  | all φ => exact h.imp fun _ h => h.mono e
  | allS φ => exact h.imp fun _ h => h.mono e
  | _ => trivial
theorem Good.mono {A B : Stage} (e : Ext A B) {n k : ℕ} {φ : Fml Tm n k} {σ : Fin n → ℕ} {τ : Fin k → ℕ} (h : Good A φ σ τ) : Good B φ σ τ := h.imp (In.mono e) fun h => ⟨h.1.mono e, h.2.mono e⟩

/-- **One step**: a formula with names is decided, with a counterexample if it is refuted. -/
theorem step (A : Stage) {n k : ℕ} (φ : Fml Tm n k) (σ : Fin n → ℕ) (τ : Fin k → ℕ) : ∃ B, Ext A B ∧ A.N < B.N ∧ ((∀ j, σ j < A.N) → (∀ j, τ j < A.K) → Good B φ σ τ) := by
  by_cases h : (∀ j, σ j < A.N) ∧ ∀ j, τ j < A.K
  swap
  · obtain ⟨B, a, b⟩ := grow A; exact ⟨B, a, b, fun x y => absurd ⟨x, y⟩ h⟩
  obtain ⟨h1, h2⟩ := h
  let χ : Fml Tm A.N A.K := φ.sub (fun j => vr A.N (σ j)) fun j => sv (h2 j)
  have put (ψ : Fml Tm A.N A.K) (c : ¬ Prv (insert ψ A.S) fls) : Ext A ⟨A.N, A.K, _, c⟩ := ⟨le_rfl, le_rfl, fun θ h => by rw [sh_id, sh_id]; exact .inr (θ.sub_id.symm ▸ h)⟩
  by_cases c : Prv (insert χ A.S) fls
  · -- the negation is consistent
    have c' : ¬ Prv (insert ∼χ A.S) fls := fun h => A.con (.bot h.raa c.notI)
    have i : In ⟨A.N, A.K, _, c'⟩ ∼φ σ τ := ⟨h1, h2, .inl rfl⟩
    have w : ∃ B, Ext ⟨A.N, A.K, _, c'⟩ B ∧ Wit B φ σ τ := by
      cases φ with
      | all φ => obtain ⟨B, a, -, b⟩ := wit_N _ i; exact ⟨B, a, b⟩
      | allS φ => obtain ⟨B, a, b⟩ := wit_S _ i; exact ⟨B, a, b⟩
      | _ => exact ⟨_, .refl _, trivial⟩
    obtain ⟨B, a, w⟩ := w
    obtain ⟨C, a', b'⟩ := grow B
    exact ⟨C, (put _ c').trans (a.trans a'), a.1.trans_lt b', fun _ _ => .inr ⟨i.mono (a.trans a'), w.mono a'⟩⟩
  · obtain ⟨B, a, b⟩ := grow ⟨A.N, A.K, _, c⟩
    exact ⟨B, (put _ c).trans a, b, fun _ _ => .inl (In.mono a ⟨h1, h2, .inl rfl⟩)⟩

/-! ### The formulas are countable -/

def Tm.enc {n : ℕ} : Tm n → ℕ
  | var i => Nat.pair 0 i | zero => Nat.pair 1 0 | one => Nat.pair 2 0 | add s t => Nat.pair 3 (Nat.pair s.enc t.enc) | mul s t => Nat.pair 4 (Nat.pair s.enc t.enc)
theorem Tm.enc_inj {n : ℕ} : ∀ s t : Tm n, s.enc = t.enc → s = t := by
  intro s
  induction s with
  | var i => intro t h; cases t <;> simp_all [enc, Nat.pair_eq_pair, Fin.ext_iff]
  | zero => intro t h; cases t <;> simp_all [enc, Nat.pair_eq_pair]
  | one => intro t h; cases t <;> simp_all [enc, Nat.pair_eq_pair]
  | add _ _ a b =>
    intro t h
    cases t with
    | add s t => simp only [enc, Nat.pair_eq_pair, true_and] at h; rw [a _ h.1, b _ h.2]
    | _ => simp [enc, Nat.pair_eq_pair] at h
  | mul _ _ a b =>
    intro t h
    cases t with
    | mul s t => simp only [enc, Nat.pair_eq_pair, true_and] at h; rw [a _ h.1, b _ h.2]
    | _ => simp [enc, Nat.pair_eq_pair] at h
def Fml.enc : {n k : ℕ} → Fml Tm n k → ℕ
  | _, _, .eq s t => Nat.pair 0 (Nat.pair s.enc t.enc)
  | _, _, .lt s t => Nat.pair 1 (Nat.pair s.enc t.enc)
  | _, _, .mem t X => Nat.pair 2 (Nat.pair t.enc X)
  | _, _, .not φ => Nat.pair 3 φ.enc
  | _, _, .and φ ψ => Nat.pair 4 (Nat.pair φ.enc ψ.enc)
  | _, _, .all φ => Nat.pair 5 φ.enc
  | _, _, .allS φ => Nat.pair 6 φ.enc
theorem Fml.enc_inj {n k : ℕ} (φ : Fml Tm n k) : ∀ ψ : Fml Tm n k, φ.enc = ψ.enc → φ = ψ := by
  induction φ with
  | eq s t =>
    intro ψ h
    cases ψ with
    | eq => simp only [enc, Nat.pair_eq_pair, true_and] at h; rw [Tm.enc_inj _ _ h.1, Tm.enc_inj _ _ h.2]
    | _ => simp [enc, Nat.pair_eq_pair] at h
  | lt s t =>
    intro ψ h
    cases ψ with
    | lt => simp only [enc, Nat.pair_eq_pair, true_and] at h; rw [Tm.enc_inj _ _ h.1, Tm.enc_inj _ _ h.2]
    | _ => simp [enc, Nat.pair_eq_pair] at h
  | mem t X =>
    intro ψ h
    cases ψ with
    | mem => simp only [enc, Nat.pair_eq_pair, true_and] at h; rw [Tm.enc_inj _ _ h.1, Fin.ext h.2]
    | _ => simp [enc, Nat.pair_eq_pair] at h
  | not _ a =>
    intro ψ h
    cases ψ with
    | not => simp only [enc, Nat.pair_eq_pair, true_and] at h; rw [a _ h]
    | _ => simp [enc, Nat.pair_eq_pair] at h
  | and _ _ a b =>
    intro ψ h
    cases ψ with
    | and => simp only [enc, Nat.pair_eq_pair, true_and] at h; rw [a _ h.1, b _ h.2]
    | _ => simp [enc, Nat.pair_eq_pair] at h
  | all _ a =>
    intro ψ h
    cases ψ with
    | all => simp only [enc, Nat.pair_eq_pair, true_and] at h; rw [a _ h]
    | _ => simp [enc, Nat.pair_eq_pair] at h
  | allS _ a =>
    intro ψ h
    cases ψ with
    | allS => simp only [enc, Nat.pair_eq_pair, true_and] at h; rw [a _ h]
    | _ => simp [enc, Nat.pair_eq_pair] at h
instance {n k : ℕ} : Countable (Fml Tm n k) := ⟨⟨Fml.enc, fun φ ψ => φ.enc_inj ψ⟩⟩

/-- A formula with names. -/
abbrev Task : Type := Σ n k : ℕ, Fml Tm n k × (Fin n → ℕ) × (Fin k → ℕ)
theorem tasks : ∃ f : ℕ → Task, ∀ x i, ∃ j, i ≤ j ∧ f j = x := by
  haveI : Nonempty Task := ⟨⟨0, 0, fls, nil, nil⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat Task
  refine ⟨fun j => f j.unpair.1, fun x i => ?_⟩
  obtain ⟨a, rfl⟩ := hf x
  exact ⟨Nat.pair a i, Nat.right_le_pair a i, by simp⟩

/-! ### A complete sequence of stages -/

/-- A sequence of stages from T in which every formula with names is decided at some stage. -/
structure Chain (T : Set Sentence) where
  Q : ℕ → Stage
  ext : ∀ i, Ext (Q i) (Q (i+1))
  grows : ∀ i, (Q i).N < (Q (i+1)).N
  dec : ∀ {n k : ℕ} (φ : Fml Tm n k) (σ : Fin n → ℕ) (τ : Fin k → ℕ) (i : ℕ), (∀ j, σ j < (Q i).N) → (∀ j, τ j < (Q i).K) → ∃ i', Good (Q i') φ σ τ
  start : ∀ ψ ∈ T, In (Q 0) ψ nil nil

theorem ext_le {Q : ℕ → Stage} (e : ∀ i, Ext (Q i) (Q (i+1))) {i j : ℕ} (h : i ≤ j) : Ext (Q i) (Q j) := by
  induction h with
  | refl => exact .refl _
  | step _ a => exact a.trans (e _)

theorem chain_ex {T : Set Sentence} (con : ¬ Prv T fls) : Nonempty (Chain T) := by
  obtain ⟨f, hf⟩ := tasks
  choose g g1 g2 g3 using fun (A : Stage) (x : Task) => step A x.2.2.1 x.2.2.2.1 x.2.2.2.2
  let Q : ℕ → Stage := Nat.rec ⟨0, 0, T, con⟩ fun i A => g A (f i)
  have e (i : ℕ) : Ext (Q i) (Q (i+1)) := g1 _ _
  refine ⟨⟨Q, e, fun i => g2 _ _, fun {n k} φ σ τ i h1 h2 => ?_, fun ψ h => ⟨fun j => j.elim0, fun j => j.elim0, ?_⟩⟩⟩
  · obtain ⟨j, hj, e'⟩ := hf ⟨n, k, φ, σ, τ⟩ i
    have q := ext_le e hj
    have := g3 (Q j) (f j)
    rw [e'] at this
    refine ⟨j+1, ?_⟩
    change Good (g (Q j) (f j)) φ σ τ
    rw [e']
    exact this (fun l => (h1 l).trans_le q.1) fun l => (h2 l).trans_le q.2.1
  · have (ρ : Fin 0 → Tm 0) (τ : Fin 0 → Fin 0) : ψ.sub ρ τ = ψ := by
      refine Eq.trans ?_ ψ.sub_id; congr 1 <;> exact funext fun j => j.elim0
    exact Set.mem_of_eq_of_mem (this _ _) h

namespace Chain
variable {T : Set Sentence} (C : Chain T)

theorem le {i j : ℕ} (h : i ≤ j) : Ext (C.Q i) (C.Q j) := ext_le C.ext h
theorem lt_N (i : ℕ) : i ≤ (C.Q i).N := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i a => exact a.trans_lt (C.grows i)
/-- P holds at all late stages. -/
def Ev (P : ℕ → Prop) : Prop := ∃ i₀, ∀ i, i₀ ≤ i → P i
theorem Ev.and {P R : ℕ → Prop} (h : Ev P) (k : Ev R) : Ev fun i => P i ∧ R i := by
  obtain ⟨a, h⟩ := h; obtain ⟨b, k⟩ := k; exact ⟨max a b, fun i hi => ⟨h i ((le_max_left _ _).trans hi), k i ((le_max_right _ _).trans hi)⟩⟩
theorem Ev.imp {P R : ℕ → Prop} (h : Ev P) (f : ∀ i, P i → R i) : Ev R := by obtain ⟨a, h⟩ := h; exact ⟨a, fun i hi => f i (h i hi)⟩
theorem Ev.ex {P : ℕ → Prop} (h : Ev P) : ∃ i, P i := by obtain ⟨i, h⟩ := h; exact ⟨i, h i le_rfl⟩
theorem ev_all {n : ℕ} {P : Fin n → ℕ → Prop} (h : ∀ j, Ev (P j)) : Ev fun i => ∀ j, P j i := by
  choose a h using h
  exact ⟨Finset.univ.sup a, fun i hi j => h j i ((Finset.le_sup (Finset.mem_univ j)).trans hi)⟩

/-- The names of sets. -/
def St : Type := {c : ℕ // ∃ i, c < (C.Q i).K}
theorem live_N {n : ℕ} (σ : Fin n → ℕ) : Ev fun i => ∀ j, σ j < (C.Q i).N := ev_all fun j => ⟨σ j + 1, fun i hi => (Nat.lt_of_succ_le hi).trans_le (C.lt_N i)⟩
theorem live_S {k : ℕ} (τ : Fin k → C.St) : Ev fun i => ∀ j, (τ j).1 < (C.Q i).K := ev_all fun j => (τ j).2.imp fun _ h _ hi => h.trans_le (C.le hi).2.1

/-- φ, with names for its variables, is derivable at all late stages. -/
def Holds {n k : ℕ} (φ : Fml Tm n k) (σ : Fin n → ℕ) (τ : Fin k → C.St) : Prop :=
  Ev fun i => ∀ h : ∀ j, (τ j).1 < (C.Q i).K, Prv (C.Q i).S (φ.sub (fun j => vr (C.Q i).N (σ j)) fun j => sv (h j))

variable {C}
theorem holds_in {i n k : ℕ} {φ : Fml Tm n k} {σ : Fin n → ℕ} {τ : Fin k → C.St} (h : In (C.Q i) φ σ fun j => (τ j).1) : C.Holds φ σ τ := ⟨i, fun j hj _ => by
  obtain ⟨_, _, h'⟩ := h.mono (C.le hj); exact .ax h'⟩
theorem holds_con {n k : ℕ} {φ : Fml Tm n k} {σ : Fin n → ℕ} {τ : Fin k → C.St} (h : C.Holds φ σ τ) (h' : C.Holds ∼φ σ τ) : False := by
  obtain ⟨i, ⟨a, b⟩, l⟩ := ((Ev.and h h').and (C.live_S τ)).ex
  exact (C.Q i).con (.bot (a l) (b l))
theorem holds_dec {n k : ℕ} (φ : Fml Tm n k) (σ : Fin n → ℕ) (τ : Fin k → C.St) : C.Holds φ σ τ ∨ (C.Holds ∼φ σ τ ∧ ∃ i, Wit (C.Q i) φ σ fun j => (τ j).1) := by
  obtain ⟨i, a, b⟩ := ((C.live_N σ).and (C.live_S τ)).ex
  obtain ⟨j, h | ⟨h, w⟩⟩ := C.dec φ σ (fun j => (τ j).1) i a b
  exacts [.inl (holds_in h), .inr ⟨holds_in h, j, w⟩]
theorem holds_not {n k : ℕ} {φ : Fml Tm n k} {σ : Fin n → ℕ} {τ : Fin k → C.St} : C.Holds ∼φ σ τ ↔ ¬ C.Holds φ σ τ :=
  ⟨fun h k => holds_con k h, fun h => ((holds_dec φ σ τ).resolve_left h).1⟩
theorem holds_and {n k : ℕ} {φ ψ : Fml Tm n k} {σ : Fin n → ℕ} {τ : Fin k → C.St} : C.Holds (φ ⋏ ψ) σ τ ↔ C.Holds φ σ τ ∧ C.Holds ψ σ τ :=
  ⟨fun h => ⟨h.imp fun _ h l => (h l).map .andL, h.imp fun _ h l => (h l).map .andR⟩, fun h => (Ev.and h.1 h.2).imp fun _ h l => .map₂ .andI (h.1 l) (h.2 l)⟩
theorem holds_all {n k : ℕ} {φ : Fml Tm (n+1) k} {σ : Fin n → ℕ} {τ : Fin k → C.St} : C.Holds φ.all σ τ ↔ ∀ c, C.Holds φ (cns c σ) τ := by
  constructor
  · refine fun h c => h.imp fun i h l => ?_
    have := (h l).map (.allE (vr (C.Q i).N c))
    rw [Fml.at, Fml.sub_sub] at this
    convert this using 2
    · funext j
      refine Fin.cases rfl (fun j => ?_) j
      exact ((Tm.up_sub _ _).trans (Tm.sub_var _)).symm
    · rfl
  · intro h
    refine (holds_dec _ σ τ).resolve_right ?_
    rintro ⟨-, i, c, w⟩
    exact holds_con (h c) (holds_in w)
theorem holds_allS {n k : ℕ} {φ : Fml Tm n (k+1)} {σ : Fin n → ℕ} {τ : Fin k → C.St} : C.Holds φ.allS σ τ ↔ ∀ X, C.Holds φ σ (cns X τ) := by
  constructor
  · intro h X
    refine (h.and (C.live_S τ)).imp fun i h l => ?_
    have := (h.1 h.2).map (.allSE (sv (l 0)))
    rw [Fml.atS, Fml.sub_sub] at this
    convert this using 2
    · funext j; exact (Tm.sub_var _).symm
    · funext j; exact Fin.cases rfl (fun j => rfl) j
  · intro h
    refine (holds_dec _ σ τ).resolve_right ?_
    rintro ⟨-, i, c, w⟩
    have hc : c < (C.Q i).K := w.2.1 0
    let X : C.St := ⟨c, i, hc⟩
    refine holds_con (h X) (holds_in (i := i) ?_)
    have e : (fun j => (cns X τ j).1) = cns c fun j => (τ j).1 := funext fun j => Fin.cases rfl (fun _ => rfl) j
    rw [e]; exact w

/-! ### The structure -/

/-- Derivable equality of terms at late stages. -/
def Deq (s t : (i : ℕ) → Tm (C.Q i).N) : Prop := Ev fun i => Prv (C.Q i).S (s i ≐ t i)
/-- The name c, as a term at each stage. -/
def nm (c : ℕ) (i : ℕ) : Tm (C.Q i).N := vr _ c
/-- The value of t under names. -/
def nt {n : ℕ} (t : Tm n) (σ : Fin n → ℕ) (i : ℕ) : Tm (C.Q i).N := t.sub fun j => vr _ (σ j)

theorem Deq.refl (s : (i : ℕ) → Tm (C.Q i).N) : Deq s s := ⟨0, fun _ _ => ⟨[], by simp, .eqI _⟩⟩
/-- Replacement of equals, for any formula at each stage. -/
theorem Deq.rep {s t : (i : ℕ) → Tm (C.Q i).N} (h : Deq s t) (φ : (i : ℕ) → Fml Tm ((C.Q i).N+1) (C.Q i).K) (k : Ev fun i => Prv (C.Q i).S ((φ i).at (s i))) : Ev fun i => Prv (C.Q i).S ((φ i).at (t i)) :=
  (Ev.and h k).imp fun i h => .map₂ (.eqE (φ i)) h.1 h.2
theorem at_up {n : ℕ} (u s : Tm n) : (up u : Tm (n+1)).sub (Fin.cons s Tm.var) = u := (Tm.up_sub _ u).trans (Tm.sub_var u)
theorem Deq.symm {s t : (i : ℕ) → Tm (C.Q i).N} (h : Deq s t) : Deq t s := by
  have := h.rep (fun i => v0 ≐ up (s i)) ((Deq.refl s).imp fun i h => by simp only [Fml.at, Fml.sub, at_up]; exact h)
  exact this.imp fun i h => by simp only [Fml.at, Fml.sub, at_up] at h; exact h
theorem Deq.trans {s t r : (i : ℕ) → Tm (C.Q i).N} (h : Deq s t) (k : Deq t r) : Deq s r := by
  have := k.rep (fun i => up (s i) ≐ v0) (Ev.imp h fun i h => by simp only [Fml.at, Fml.sub, at_up]; exact h)
  exact this.imp fun i h => by simp only [Fml.at, Fml.sub, at_up] at h; exact h
theorem Deq.congr₂ {s t s' t' : (i : ℕ) → Tm (C.Q i).N} (f : {n : ℕ} → Tm n → Tm n → Tm n) (hf : ∀ {n m : ℕ} (σ : Fin n → Tm m) (a b : Tm n), (f a b).sub σ = f (a.sub σ) (b.sub σ)) (h : Deq s t) (k : Deq s' t') :
    Deq (fun i => f (s i) (s' i)) fun i => f (t i) (t' i) := by
  have a := h.rep (fun i => up (f (s i) (s' i)) ≐ f v0 (up (s' i))) ((Deq.refl fun i => f (s i) (s' i)).imp fun i h => by simp only [Fml.at, Fml.sub, at_up, hf]; exact h)
  have b := k.rep (fun i => up (f (s i) (s' i)) ≐ f (up (t i)) v0) (a.imp fun i h => by simp only [Fml.at, Fml.sub, at_up, hf] at h ⊢; exact h)
  exact b.imp fun i h => by simp only [Fml.at, Fml.sub, at_up, hf] at h; exact h

/-- **Each term has a name.** -/
theorem name {n : ℕ} (t : Tm n) (σ : Fin n → ℕ) : ∃ e, Deq (C := C) (nm e) (nt t σ) := by
  rcases holds_dec (C := C) (.all ∼(v0 ≐ up t) : Fml Tm n 0) σ nil with h | ⟨-, i, c, h⟩
  · exfalso
    obtain ⟨i, h, -⟩ := (Ev.and h ⟨0, fun _ _ => trivial⟩).ex
    have := (h fun j => j.elim0).map (.allE (nt t σ i))
    refine (C.Q i).con (.bot (φ := nt t σ i ≐ nt t σ i) ⟨[], by simp, .eqI _⟩ ?_)
    simp only [Fml.at, Fml.sub, Tm.up_sub, Tm.sub_sub] at this
    have e : (fun j : Fin n => Tm.sub (Fin.cons (nt (C := C) t σ i) Tm.var) (lft (fun j => vr (C.Q i).N (σ j)) j.succ)) = fun j => vr _ (σ j) := funext fun j => at_up _ _
    rw [e] at this
    exact this
  · refine ⟨c, ?_⟩
    have : C.Holds ∼∼(v0 ≐ up t) (cns c σ) nil := holds_in (by convert h)
    refine Ev.imp (Classical.not_not.mp fun q => holds_not.mp this (holds_not.mpr q)) fun i h => ?_
    have := h fun j => j.elim0
    simp only [Fml.sub, Tm.up_sub] at this
    exact this

variable (C) in
def sd : Setoid ℕ := ⟨fun a b => Deq (C := C) (nm a) (nm b), fun _ => .refl _, .symm, .trans⟩
variable (C) in
/-- The numbers: names modulo derivable equality. -/
def Nu : Type := Quotient (sd C)
def cls (c : ℕ) : C.Nu := Quotient.mk (sd C) c
theorem cls_eq {a b : ℕ} : cls (C := C) a = cls b ↔ Deq (C := C) (nm a) (nm b) := Quotient.eq (r := sd C)
noncomputable def out (x : C.Nu) : ℕ := Quotient.out (s := sd C) x
theorem cls_out (x : C.Nu) : cls (out x) = x := Quotient.out_eq (s := sd C) x
theorem out_cls (c : ℕ) : Deq (C := C) (nm (out (cls (C := C) c))) (nm c) := cls_eq.mp (cls_out _)

/-- The number that a term names. -/
noncomputable def den {n : ℕ} (t : Tm n) (σ : Fin n → ℕ) : C.Nu := cls (name (C := C) t σ).choose
theorem den_eq {n : ℕ} (t : Tm n) (σ : Fin n → ℕ) {e : ℕ} : den (C := C) t σ = cls e ↔ Deq (C := C) (nt t σ) (nm e) := by
  have := (name (C := C) t σ).choose_spec
  exact cls_eq.trans ⟨this.symm.trans, this.trans⟩

variable (C) in
/-- **The structure of the names.** -/
noncomputable def str : Str.{0} where
  N := C.Nu
  zero := ⟨den (n := 0) .zero nil⟩
  one := ⟨den (n := 0) .one nil⟩
  add := ⟨fun a b => den (n := 2) (.add v0 v1) (cns (out a) (cns (out b) nil))⟩
  mul := ⟨fun a b => den (n := 2) (.mul v0 v1) (cns (out a) (cns (out b) nil))⟩
  lt := ⟨fun a b => C.Holds (n := 2) (k := 0) (v0 ≺ v1) (cns (out a) (cns (out b) nil)) nil⟩
  S := C.St
  E a X := C.Holds (n := 1) (k := 1) (v0 ε X0) (cns (out a) nil) (cns X nil)

theorem val_eq {n : ℕ} (t : Tm n) (σ : Fin n → ℕ) : t.val (𝔐 := C.str.mod) (fun j => cls (σ j)) = den t σ := by
  have two (f : {n : ℕ} → Tm n → Tm n → Tm n) (hf : ∀ {n m : ℕ} (σ : Fin n → Tm m) (a b : Tm n), (f a b).sub σ = f (a.sub σ) (b.sub σ)) (s t : Tm n) :
      den (C := C) (n := 2) (f v0 v1) (cns (out (den (C := C) s σ)) (cns (out (den (C := C) t σ)) nil)) = den (f s t) σ := by
    obtain ⟨e, he⟩ := name (C := C) (f s t) σ
    rw [(den_eq _ _).mpr he.symm, den_eq]
    refine .trans ?_ he.symm
    have a {t : Tm n} : Deq (C := C) (nm (out (den (C := C) t σ))) (nt t σ) := ((den_eq t σ).mp (cls_out _).symm).symm
    have := Deq.congr₂ f hf (a (t := s)) (a (t := t))
    unfold nt at this ⊢
    simp only [hf] at this ⊢
    exact this
  induction t with
  | var i => exact ((den_eq _ _).mpr (.refl _)).symm
  | zero => exact (cls_out _).symm.trans (((den_eq _ _).mpr ((den_eq (C := C) (n := 0) .zero nil).mp (cls_out _).symm)).symm)
  | one => exact (cls_out _).symm.trans (((den_eq _ _).mpr ((den_eq (C := C) (n := 0) .one nil).mp (cls_out _).symm)).symm)
  | add s t a b => exact (congrArg₂ _ a b).trans (two .add (fun _ _ _ => rfl) s t)
  | mul s t a b => exact (congrArg₂ _ a b).trans (two .mul (fun _ _ _ => rfl) s t)

/-- **A formula is true in the structure iff it is derivable at all late stages.** -/
theorem truth {n k : ℕ} (φ : Fml Tm n k) : ∀ (σ : Fin n → ℕ) (τ : Fin k → C.St), SatS C.str φ (fun j => cls (σ j)) τ ↔ C.Holds φ σ τ := by
  have a {n : ℕ} (t : Tm n) (σ : Fin n → ℕ) : Deq (C := C) (nm (out (den (C := C) t σ))) (nt t σ) := ((den_eq t σ).mp (cls_out _).symm).symm
  induction φ with
  | eq s t =>
    intro σ τ
    refine (iff_of_eq (congrArg₂ _ (val_eq s σ) (val_eq t σ))).trans ?_
    obtain ⟨e, he⟩ := name (C := C) t σ
    refine (iff_of_eq (congrArg (fun a : C.Nu => den s σ = a) ((den_eq t σ).mpr he.symm))).trans ((den_eq s σ).trans ?_)
    refine ⟨fun h => (Ev.imp (h.trans he) fun i h _ => h), fun h => Deq.trans ?_ he.symm⟩
    exact (Ev.and h (C.live_S τ)).imp fun i h => h.1 h.2
  | @lt n k s t =>
    intro σ τ
    refine (iff_of_eq (congrArg₂ (fun a b : C.Nu => C.Holds (n := 2) (k := 0) (v0 ≺ v1) (cns (out a) (cns (out b) nil)) nil) (val_eq s σ) (val_eq t σ))).trans ?_
    have key {s t s' t' : (i : ℕ) → Tm (C.Q i).N} (h : Deq s t) (k : Deq s' t') (q : Ev fun i => Prv (C.Q i).S (s i ≺ s' i)) : Ev fun i => Prv (C.Q i).S (t i ≺ t' i) := by
      have a := h.rep (fun i => v0 ≺ up (s' i)) (q.imp fun i h => by simp only [Fml.at, Fml.sub, at_up]; exact h)
      have b := k.rep (fun i => up (t i) ≺ v0) (a.imp fun i h => by simp only [Fml.at, Fml.sub, at_up] at h ⊢; exact h)
      exact b.imp fun i h => by simp only [Fml.at, Fml.sub, at_up] at h; exact h
    constructor
    · exact fun h => (key (a s σ) (a t σ) (Ev.imp h fun i h => h fun j => j.elim0)).imp fun i h _ => h
    · exact fun h => (key (a s σ).symm (a t σ).symm ((Ev.and h (C.live_S τ)).imp fun i h => h.1 h.2)).imp fun i h _ => h
  | @mem n k t X =>
    intro σ τ
    refine (iff_of_eq (congrArg (fun a : C.Nu => C.Holds (n := 1) (k := 1) (v0 ε X0) (cns (out a) nil) (cns (τ X) nil)) (val_eq t σ))).trans ?_
    have key {s t : (i : ℕ) → Tm (C.Q i).N} (h : Deq s t) (q : Ev fun i => ∀ l : (τ X).1 < (C.Q i).K, Prv (C.Q i).S (s i ε sv l)) : Ev fun i => ∀ l : (τ X).1 < (C.Q i).K, Prv (C.Q i).S (t i ε sv l) :=
      (Ev.and h q).imp fun i h l => .map₂ (.eqE (v0 ε sv l)) h.1 (h.2 l)
    constructor
    · exact fun h => (key (a t σ) (Ev.imp h fun i h l => h fun j => by have : j = 0 := Subsingleton.elim _ _; subst this; exact l)).imp fun i h l => h (l X)
    · exact fun h => (key (a t σ).symm ((Ev.and h (C.live_S τ)).imp fun i h l => h.1 h.2)).imp fun i h l => h (l 0)
  | not _ a => exact fun σ τ => (not_congr (a σ τ)).trans holds_not.symm
  | and _ _ a b => exact fun σ τ => (and_congr (a σ τ) (b σ τ)).trans holds_and.symm
  | all φ a =>
    intro σ τ
    rw [holds_all]
    have e (c : ℕ) : (fun j => cls (C := C) (cns c σ j)) = cns (cls c) fun j => cls (σ j) := funext fun j => Fin.cases rfl (fun _ => rfl) j
    refine ⟨fun h c => (a _ τ).mp ((e c).symm ▸ h (cls c)), fun h x => ?_⟩
    have := (a _ τ).mpr (h (out x))
    rwa [e, cls_out] at this
  | allS φ a => intro σ τ; rw [holds_allS]; exact forall_congr' fun X => a σ _

theorem model (C : Chain T) : ∀ ψ ∈ T, SatS C.str ψ nil nil := fun ψ h => by
  have := (truth (C := C) ψ nil nil).mpr (holds_in (i := 0) (by convert C.start ψ h))
  convert this
end Chain

/-! ### The theorem -/

/-- **A consistent set of sentences has a countable model.** -/
theorem exists_model {T : Set Sentence} (con : ¬ Prv T fls) : ∃ A : Str.{0}, Countable A.N ∧ Countable A.S ∧ ∀ ψ ∈ T, SatS A ψ nil nil := by
  obtain ⟨C⟩ := chain_ex con
  exact ⟨C.str, inferInstanceAs (Countable (Quotient (Chain.sd C))), inferInstanceAs (Countable {c : ℕ // _}), C.model⟩

/-- **Completeness**, for countable structures. -/
theorem complete {T : Set Sentence} {φ : Sentence} (h : ∀ A : Str.{0}, Countable A.N → Countable A.S → (∀ ψ ∈ T, SatS A ψ nil nil) → SatS A φ nil nil) : Prv T φ := by
  by_contra n
  obtain ⟨A, a, b, m⟩ := exists_model (T := insert ∼φ T) fun k => n k.raa
  exact m _ (.inl rfl) (h A a b fun ψ hψ => m ψ (.inr hψ))

/-- A copy of a structure in a higher universe. -/
def Str.lift (A : Str.{0}) : Str.{u} where
  N := ULift.{u} A.N
  zero := ⟨⟨0⟩⟩
  one := ⟨⟨1⟩⟩
  add := ⟨fun a b => ⟨a.down + b.down⟩⟩
  mul := ⟨fun a b => ⟨a.down * b.down⟩⟩
  lt := ⟨fun a b => a.down < b.down⟩
  S := ULift.{u} A.S
  E a X := A.E a.down X.down
theorem satS_lift (A : Str.{0}) {n k : ℕ} (φ : Fml Tm n k) : ∀ (v : Fin n → (Str.lift.{u} A).N) (V : Fin k → (Str.lift.{u} A).S), SatS (Str.lift.{u} A) φ v V ↔ SatS A φ (fun i => (v i).down) fun i => (V i).down := by
  have t {n : ℕ} (v : Fin n → (Str.lift.{u} A).N) (t : Tm n) : (t.val (𝔐 := (Str.lift.{u} A).mod) v).down = t.val (𝔐 := A.mod) fun i => (v i).down := by
    induction t with
    | var => rfl
    | zero => rfl
    | one => rfl
    | add _ _ a b => exact congrArg₂ (· + ·) a b
    | mul _ _ a b => exact congrArg₂ (· * ·) a b
  induction φ with
  | eq s t' => exact fun v V => ULift.down_injective.eq_iff.symm.trans (iff_of_eq (congrArg₂ _ (t v s) (t v t')))
  | lt s t' => exact fun v V => (iff_of_eq (congrArg₂ (fun a b : A.N => a < b) (t v s) (t v t')) :)
  | mem s X => exact fun v V => iff_of_eq (congrArg (A.E · _) (t v s))
  | not _ a => exact fun v V => not_congr (a v V)
  | and _ _ a b => exact fun v V => and_congr (a v V) (b v V)
  | all φ a =>
    intro v V
    have e (x : (Str.lift.{u} A).N) : (fun i => (cns x v i).down) = cns x.down fun i => (v i).down := funext fun j => Fin.cases rfl (fun _ => rfl) j
    exact ⟨fun h x => e ⟨x⟩ ▸ (a _ V).mp (h ⟨x⟩), fun h x => (a _ V).mpr (e x ▸ h x.down)⟩
  | allS φ a =>
    intro v V
    have e (x : (Str.lift.{u} A).S) : (fun i => (cns x V i).down) = cns x.down fun i => (V i).down := funext fun j => Fin.cases rfl (fun _ => rfl) j
    exact ⟨fun h x => e ⟨x⟩ ▸ (a v _).mp (h ⟨x⟩), fun h x => (a v _).mpr (e x ▸ h x.down)⟩

/-- **Derivable from T iff true in every model of T**, for models in any universe. -/
theorem prv_iff {T : Set Sentence} {φ : Sentence} : Prv T φ ↔ Ent.{u} T φ := by
  refine ⟨Prv.sound, fun h => complete fun A _ _ m => ?_⟩
  have e (ψ : Sentence) : SatS (Str.lift.{u} A) ψ nil nil ↔ SatS A ψ nil nil := (satS_lift A ψ _ _).trans (iff_of_eq (by congr 1 <;> exact nil_eq _))
  exact (e φ).mp ((ent_iff_str T φ).mp h _ fun ψ hψ => (e ψ).mpr (m ψ hψ))

#print axioms exists_model
#print axioms prv_iff
end LogicUnity.CrossRepo.WeakBase.Syn

import LogicUnity.CrossRepo.CompletionLosSeeds

/-! First-order Łoś for order and facts.

`Fm`: first-order formulas over `<`, `=` and the facts of the image system with completion,
with de Bruijn variables.  `Sat φ v`: truth in a well-order under the assignment `v`.

`los_fm`: a formula holds in the finite-support iterated ultrapower of a normal measure exactly
when it holds of the values for almost every sequence.  So the constant map is fully
elementary (`sat_konst`), every shift map is (`sat_shift`), and increasing tuples of seeds
satisfy the same formulas (`seeds_indiscernible`). -/

namespace LogicUnity.CrossRepo.FactLogic

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.CompletionLos

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact

/-- Formulas; `ex` binds variable `0` and shifts the others. -/
inductive Fm : Type
  | lt (i j : ℕ)
  | eq (i j : ℕ)
  | fact (I : List ℕ) (l : ℕ)
  | neg (φ : Fm)
  | and (φ ψ : Fm)
  | ex (φ : Fm)

/-- An assignment with a new value for variable `0`. -/
def push {α : Type*} (x : α) (v : ℕ → α) : ℕ → α
  | 0 => x
  | i + 1 => v i

section Sem

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

/-- Truth of a formula under an assignment. -/
def Sat : Fm → (ℕ → α) → Prop
  | .lt i j, v => v i < v j
  | .eq i j, v => v i = v j
  | .fact I l, v => Fct (I.map v) l
  | .neg φ, v => ¬ Sat φ v
  | .and φ ψ, v => Sat φ v ∧ Sat ψ v
  | .ex φ, v => ∃ x, Sat φ (push x v)

/-- A bound for the free variables. -/
def bd : Fm → ℕ
  | .lt i j => max i j + 1
  | .eq i j => max i j + 1
  | .fact I _ => I.foldr max 0 + 1
  | .neg φ => bd φ
  | .and φ ψ => max (bd φ) (bd ψ)
  | .ex φ => bd φ - 1

theorem lt_foldr_max : ∀ (I : List ℕ) (i : ℕ), i ∈ I → i < I.foldr max 0 + 1
  | [], i, h => by simp at h
  | a :: I, i, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.lt_succ_of_le (le_max_left _ _)
    · exact Nat.lt_succ_of_le ((Nat.le_of_lt_succ (lt_foldr_max I i h)).trans (le_max_right _ _))

/-- Truth depends only on the variables below the bound. -/
theorem sat_congr : ∀ (φ : Fm) {v w : ℕ → α}, (∀ i < bd φ, v i = w i) → (Sat φ v ↔ Sat φ w)
  | .lt i j, v, w, h => by
    have hi := h i (Nat.lt_succ_of_le (le_max_left i j))
    have hj := h j (Nat.lt_succ_of_le (le_max_right i j))
    simp only [Sat, hi, hj]
  | .eq i j, v, w, h => by
    have hi := h i (Nat.lt_succ_of_le (le_max_left i j))
    have hj := h j (Nat.lt_succ_of_le (le_max_right i j))
    simp only [Sat, hi, hj]
  | .fact I l, v, w, h => by
    have e : I.map v = I.map w := List.map_congr_left fun i hi => h i (lt_foldr_max I i hi)
    simp only [Sat, e]
  | .neg φ, v, w, h => not_congr (sat_congr φ h)
  | .and φ ψ, v, w, h =>
    and_congr (sat_congr φ fun i hi => h i (hi.trans_le (le_max_left _ _)))
      (sat_congr ψ fun i hi => h i (hi.trans_le (le_max_right _ _)))
  | .ex φ, v, w, h => by
    refine exists_congr fun x => sat_congr φ fun i hi => ?_
    cases i with
    | zero => rfl
    | succ k => exact h k (by simp only [bd]; omega)

end Sem

section Los

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

/-- The values of an assignment at a sequence. -/
noncomputable def vals (v : ℕ → IterUlt M) (s : ℕ → Ω) : ℕ → Ω := fun i => val (v i) s

theorem vals_push (p : IterUlt M) (v : ℕ → IterUlt M) (s : ℕ → Ω) :
    vals (push p v) s = push (val p s) (vals v s) := by
  funext i
  cases i <;> rfl

/-- A bound for the arities of the first `n` values of an assignment. -/
noncomputable def arv (v : ℕ → IterUlt M) (n : ℕ) : ℕ := ar ((List.range n).map v)

theorem vals_supp (v : ℕ → IterUlt M) (n : ℕ) {s s' : ℕ → Ω}
    (a : ∀ i < arv v n, s i = s' i) : ∀ i < n, vals v s i = vals v s' i := fun i hi =>
  val_supp (le_refl _) a (List.mem_map_of_mem (List.mem_range.mpr hi))

theorem sat_supp (φ : Fm) (v : ℕ → IterUlt M) :
    Supp (arv v (bd φ)) {s | Sat φ (vals v s)} := fun s s' a hs =>
  (sat_congr φ (vals_supp v (bd φ) a)).mp hs

open Classical in
/-- A witness for the existential quantifier, as a function of the values. -/
noncomputable def wit (φ : Fm) (d : Ω) (w : ℕ → Ω) : Ω :=
  if h : ∃ x, Sat φ (push x w) then h.choose else d

theorem wit_spec {φ : Fm} {d : Ω} {w : ℕ → Ω} (h : ∃ x, Sat φ (push x w)) :
    Sat φ (push (wit φ d w) w) := by
  unfold wit
  rw [dif_pos h]
  exact h.choose_spec

/-- **Łoś's theorem for first-order formulas over order and facts.** -/
theorem los_fm : ∀ (φ : Fm) (v : ℕ → IterUlt M),
    Sat φ v ↔ AE M {s | Sat φ (vals v s)}
  | .lt i j, v => lt_iff_ae (v i) (v j)
  | .eq i j, v => eq_iff_ae (v i) (v j)
  | .fact I l, v => by
    have e : ∀ s : ℕ → Ω, (I.map v).map (val · s) = I.map (vals v s) := fun s => by
      rw [List.map_map]
      rfl
    change Fct (I.map v) l ↔ AE M {s | Fct (I.map (vals v s)) l}
    rw [los']
    simp only [e]
  | .neg φ, v => by
    change ¬ Sat φ v ↔ AE M {s | Sat φ (vals v s)}ᶜ
    rw [los_fm φ v]
    constructor
    · intro h
      rcases supp_dich (M := M) (sat_supp φ v) with a | a
      · exact absurd a h
      · exact a
    · intro h a
      exact a.not_compl h
  | .and φ ψ, v => by
    change Sat φ v ∧ Sat ψ v ↔ AE M ({s | Sat φ (vals v s)} ∩ {s | Sat ψ (vals v s)})
    rw [los_fm φ v, los_fm ψ v]
    exact ⟨fun h => h.1.inter h.2, fun h => ⟨h.mono fun _ hs => hs.1, h.mono fun _ hs => hs.2⟩⟩
  | .ex φ, v => by
    classical
    obtain ⟨d⟩ := nonempty_of_normalMeasure M
    constructor
    · rintro ⟨p, hp⟩
      refine ((los_fm φ (push p v)).mp hp).mono fun s hs => ?_
      have hs' : Sat φ (vals (push p v) s) := hs
      rw [vals_push] at hs'
      exact ⟨val p s, hs'⟩
    · intro h
      let n := bd (Fm.ex φ)
      let N := arv v n
      -- the truncated values
      let tr : (ℕ → Ω) → ℕ → Ω := fun s i => if i < n then vals v s i else d
      have trs : ∀ s s' : ℕ → Ω, (∀ i < N, s i = s' i) → tr s = tr s' := by
        intro s s' a
        funext i
        by_cases hi : i < n
        · simp only [tr, if_pos hi]
          exact vals_supp v n a i hi
        · simp only [tr, if_neg hi]
      have trc : ∀ (s : ℕ → Ω) (x : Ω), Sat φ (push x (tr s)) ↔ Sat φ (push x (vals v s)) := by
        intro s x
        refine sat_congr φ fun i hi => ?_
        cases i with
        | zero => rfl
        | succ k =>
          have hk : k < n := by simp only [n, bd]; omega
          simp only [push, tr, if_pos hk]
      let p : IterUlt M := ofFn M N d fun s => wit φ d (tr s)
      have pv : AE M {s | val p s = wit φ d (tr s)} :=
        val_ofFn d fun s s' a => by rw [trs s s' a]
      refine ⟨p, (los_fm φ (push p v)).mpr ((h.inter pv).mono ?_)⟩
      rintro s ⟨⟨x, hx⟩, e⟩
      change Sat φ (vals (push p v) s)
      rw [vals_push, show val p s = wit φ d (tr s) from e]
      exact (trc s _).mp (wit_spec ⟨x, (trc s x).mpr hx⟩)

/-- **The constant map is fully elementary.** -/
theorem sat_konst (φ : Fm) (a : ℕ → Ω) :
    Sat φ (fun i => konst M (a i)) ↔ Sat φ a := by
  have e : AE M {s | ∀ i ∈ List.range (bd φ), val (konst M (a i)) s = a i} :=
    AE.list (List.range (bd φ)) (fun i => {s | val (konst M (a i)) s = a i}) fun i _ => val_konst (a i)
  rw [los_fm]
  constructor
  · intro h
    obtain ⟨s, hs, es⟩ := (h.inter e).nonempty
    exact (sat_congr φ fun i hi => es i (List.mem_range.mpr hi)).mp hs
  · intro h
    exact e.mono fun s es => (sat_congr φ fun i hi => es i (List.mem_range.mpr hi)).mpr h

/-- **Every shift map is fully elementary.** -/
theorem sat_shift {f : ℕ → ℕ} (hf : StrictMono f) (φ : Fm) (v : ℕ → IterUlt M) :
    Sat φ (fun i => shift M f hf (v i)) ↔ Sat φ v := by
  have e : AE M {s | ∀ i ∈ List.range (bd φ), val (shift M f hf (v i)) s = val (v i) (s ∘ f)} :=
    AE.list (List.range (bd φ)) (fun i => {s | val (shift M f hf (v i)) s = val (v i) (s ∘ f)})
      fun i _ => val_shift hf (v i)
  have key : ∀ s, (∀ i ∈ List.range (bd φ), val (shift M f hf (v i)) s = val (v i) (s ∘ f)) →
      (Sat φ (vals (fun i => shift M f hf (v i)) s) ↔ Sat φ (vals v (s ∘ f))) := fun s es =>
    sat_congr φ fun i hi => es i (List.mem_range.mpr hi)
  rw [los_fm, los_fm]
  constructor
  · intro h
    refine ae_of_not (sat_supp φ v) fun hbad => ?_
    obtain ⟨s, ⟨hs, es⟩, nb⟩ := ((h.inter e).inter (ae_comp hf hbad)).nonempty
    exact nb ((key s es).mp hs)
  · intro h
    exact ((ae_comp hf h).inter e).mono fun s hs => (key s hs.2).mpr hs.1

/-- **Increasing tuples of seeds satisfy the same formulas.** -/
theorem seeds_indiscernible (φ : Fm) {I J : ℕ → ℕ} (hI : StrictMono I) (hJ : StrictMono J) :
    Sat φ (fun i => seed (M := M) (I i)) ↔ Sat φ (fun i => seed (M := M) (J i)) := by
  have base : ∀ {K : ℕ → ℕ}, StrictMono K →
      (Sat φ (fun i => seed (M := M) (K i)) ↔ AE M {s | Sat φ s}) := by
    intro K hK
    have e : AE M {s | ∀ i ∈ List.range (bd φ), val (seed (M := M) (K i)) s = s (K i)} :=
      AE.list (List.range (bd φ)) (fun i => {s | val (seed (M := M) (K i)) s = s (K i)})
        fun i _ => val_seed (K i)
    have key : ∀ s, (∀ i ∈ List.range (bd φ), val (seed (M := M) (K i)) s = s (K i)) →
        (Sat φ (vals (fun i => seed (M := M) (K i)) s) ↔ Sat φ (s ∘ K)) := fun s es =>
      sat_congr φ fun i hi => es i (List.mem_range.mpr hi)
    have Ts : Supp (bd φ) {s : ℕ → Ω | Sat φ s} := fun s s' a hs => (sat_congr φ a).mp hs
    rw [los_fm]
    constructor
    · intro h
      refine ae_of_not Ts fun hbad => ?_
      obtain ⟨s, ⟨hs, es⟩, nb⟩ := ((h.inter e).inter (ae_comp hK hbad)).nonempty
      exact nb ((key s es).mp hs)
    · intro h
      exact ((ae_comp hK h).inter e).mono fun s hs => (key s hs.2).mpr hs.1
  rw [base hI, base hJ]

end Los

end LogicUnity.CrossRepo.FactLogic

#print axioms LogicUnity.CrossRepo.FactLogic.los_fm
#print axioms LogicUnity.CrossRepo.FactLogic.sat_konst
#print axioms LogicUnity.CrossRepo.FactLogic.sat_shift
#print axioms LogicUnity.CrossRepo.FactLogic.seeds_indiscernible

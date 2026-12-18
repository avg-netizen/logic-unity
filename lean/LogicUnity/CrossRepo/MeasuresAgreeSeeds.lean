import LogicUnity.CrossRepo.MeasuresAgree

/-! The seeds of the iterated ultrapowers of two normal measures satisfy the same formulas.

`seeds_measure_blind`: for normal measures `M`, `M'` on one well-order and increasing index
maps `K`, `K'`, a first-order formula over order and facts holds of the seeds `K 0, K 1, …` of
`IterUlt M` exactly when it holds of the seeds `K' 0, K' 1, …` of `IterUlt M'`.  This answers
the question left open in A-R1557, in the terms in which it was asked; it follows from
`MeasuresAgree.measures_agree` and Łoś's theorem for `IterUlt` (A-R1557). -/

namespace LogicUnity.CrossRepo.MeasuresAgree

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.CompletionLos
open LogicUnity.CrossRepo.FactLogic (Fm Sat bd sat_congr push los_fm seeds_indiscernible)

set_option linter.unusedSectionVars false

universe u

variable {Ω : Type u} [LinearOrder Ω]

theorem prodMem_ael (M : NormalMeasure Ω) : ∀ (n : ℕ) (R : List Ω → Prop),
    prodMem M n {xs | R (List.ofFn xs)} ↔ AEL (List.replicate n M) R
  | 0, R => by
    change R (List.ofFn Fin.elim0) ↔ R []
    simp
  | n + 1, R => by
    have es : {x : Ω | prodMem M n {xs : Fin n → Ω |
        R (List.ofFn (Fin.cons x xs : Fin (n + 1) → Ω))}} =
        {x | AEL (List.replicate n M) (fun xs => R (x :: xs))} := by
      ext x
      change prodMem M n {xs : Fin n → Ω | R (List.ofFn (Fin.cons x xs : Fin (n + 1) → Ω))} ↔
        AEL (List.replicate n M) (fun xs => R (x :: xs))
      simp only [List.ofFn_cons]
      exact prodMem_ael M n (fun xs => R (x :: xs))
    change {x : Ω | prodMem M n {xs : Fin n → Ω |
        R (List.ofFn (Fin.cons x xs : Fin (n + 1) → Ω))}} ∈ M.U ↔
      {x | AEL (List.replicate n M) (fun xs => R (x :: xs))} ∈ M.U
    rw [es]

theorem foldr_ofFn (d : Ω) : ∀ {n : ℕ} (xs : Fin n → Ω) (i : ℕ),
    ((List.ofFn xs).foldr push (fun _ => d)) i = pad d xs i
  | 0, xs, i => by simp [pad]
  | n + 1, xs, i => by
    rw [List.ofFn_succ]
    cases i with
    | zero =>
      change xs 0 = pad d xs 0
      simp [pad]
    | succ k =>
      change ((List.ofFn fun j : Fin n => xs j.succ).foldr push (fun _ => d)) k = pad d xs (k + 1)
      rw [foldr_ofFn d (fun j : Fin n => xs j.succ) k]
      unfold pad
      by_cases h : k < n
      · rw [dif_pos h, dif_pos (Nat.succ_lt_succ h)]
        rfl
      · rw [dif_neg h, dif_neg (fun h' => h (Nat.lt_of_succ_lt_succ h'))]

variable [WellFoundedLT Ω]

theorem ae_iff_ael (M : NormalMeasure Ω) (φ : Fm) (d : Ω) :
    AE M {s : ℕ → Ω | Sat φ s} ↔
      AEL (List.replicate (bd φ) M) (fun xs => Sat φ (xs.foldr push (fun _ => d))) := by
  have Ts : Supp (bd φ) {s : ℕ → Ω | Sat φ s} := fun s s' a hs => (sat_congr φ a).mp hs
  rw [← prodMem_ael]
  have e : {xs : Fin (bd φ) → Ω | Sat φ ((List.ofFn xs).foldr push fun _ => d)} =
      {xs | pad d xs ∈ {s : ℕ → Ω | Sat φ s}} := by
    ext xs
    exact sat_congr φ fun i _ => foldr_ofFn d xs i
  rw [e]
  exact ⟨fun h => h.at Ts d, fun h => ae_of_at Ts d h⟩

/-- **The seeds of the iterated ultrapowers of two normal measures satisfy the same first-order
formulas over order and facts.** -/
theorem seeds_measure_blind (M M' : NormalMeasure Ω) (φ : Fm) {K K' : ℕ → ℕ}
    (hK : StrictMono K) (hK' : StrictMono K') :
    Sat φ (fun i => seed (M := M) (K i)) ↔ Sat φ (fun i => seed (M := M') (K' i)) := by
  have base : ∀ N : NormalMeasure Ω,
      Sat φ (fun i => seed (M := N) i) ↔ AE N {s : ℕ → Ω | Sat φ s} := by
    intro N
    have e : AE N {s | ∀ i ∈ List.range (bd φ), val (seed (M := N) i) s = s i} :=
      AE.list (List.range (bd φ)) (fun i => {s | val (seed (M := N) i) s = s i})
        fun i _ => val_seed i
    rw [los_fm]
    constructor
    · intro h
      exact (h.inter e).mono fun s hs =>
        (sat_congr φ fun i hi => hs.2 i (List.mem_range.mpr hi)).mp hs.1
    · intro h
      exact (h.inter e).mono fun s hs =>
        (sat_congr φ fun i hi => hs.2 i (List.mem_range.mpr hi)).mpr hs.1
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  rw [seeds_indiscernible φ hK strictMono_id, seeds_indiscernible φ hK' strictMono_id]
  change Sat φ (fun i => seed (M := M) i) ↔ Sat φ (fun i => seed (M := M') i)
  rw [base M, base M', ae_iff_ael M φ d, ae_iff_ael M' φ d]
  exact measures_agree _ _ (by simp) φ _

end LogicUnity.CrossRepo.MeasuresAgree

#print axioms LogicUnity.CrossRepo.MeasuresAgree.seeds_measure_blind

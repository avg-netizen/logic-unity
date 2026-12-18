import LogicUnity.CrossRepo.FactLogic
import LogicUnity.CrossRepo.ImageCoreSeeds

/-! Core points of the image system as a family of first-order formulas.

`coreFm n` says: every `n` points have copies below the point, in the same order, with the
same facts, and unchanged where they were already below.  `coreI_iff_sat`: a point is a core
point exactly when every `coreFm n` holds at it.

On the finite-support iterated ultrapower of a normal measure this gives: shift maps preserve
and reflect core points (`core_shift`), every seed is a core point (`seed_core_all`), and the
core points of the measured order form a set of measure one (`core_measure_one`). -/

namespace LogicUnity.CrossRepo.FactLogic

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.CompletionLos LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.JointPins (prodMem_countable)

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact

def tt : Fm := .neg (.lt 0 0)
def imp (φ ψ : Fm) : Fm := .neg (.and φ (.neg ψ))
def iff (φ ψ : Fm) : Fm := .and (imp φ ψ) (imp ψ φ)
def all (φ : Fm) : Fm := .neg (.ex (.neg φ))

def conj : List Fm → Fm
  | [] => tt
  | φ :: L => .and φ (conj L)

def exN : ℕ → Fm → Fm
  | 0, φ => φ
  | n + 1, φ => .ex (exN n φ)

def allN : ℕ → Fm → Fm
  | 0, φ => φ
  | n + 1, φ => all (allN n φ)

section Sem

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

theorem sat_tt (v : ℕ → α) : Sat tt v := lt_irrefl (v 0)

theorem sat_imp {φ ψ : Fm} {v : ℕ → α} : Sat (imp φ ψ) v ↔ (Sat φ v → Sat ψ v) := by
  simp only [imp, Sat]
  tauto

theorem sat_iff {φ ψ : Fm} {v : ℕ → α} : Sat (iff φ ψ) v ↔ (Sat φ v ↔ Sat ψ v) := by
  simp only [iff, Sat, sat_imp]
  tauto

theorem sat_all {φ : Fm} {v : ℕ → α} : Sat (all φ) v ↔ ∀ x, Sat φ (push x v) := by
  simp only [all, Sat]
  push Not
  rfl

theorem sat_conj_map {ι : Type*} (L : List ι) (f : ι → Fm) (v : ℕ → α) :
    Sat (conj (L.map f)) v ↔ ∀ i ∈ L, Sat (f i) v := by
  induction L with
  | nil => simp [conj, sat_tt]
  | cons a L ih => simp only [List.map_cons, conj, Sat, ih, List.mem_cons, forall_eq_or_imp]

/-- `n` new values in front of an assignment. -/
def pushN (n : ℕ) (w v : ℕ → α) : ℕ → α := fun i => if i < n then w i else v (i - n)

theorem pushN_zero (w v : ℕ → α) : pushN 0 w v = v := by
  funext i
  simp [pushN]

theorem pushN_congr {n : ℕ} {w w' : ℕ → α} (h : ∀ i < n, w i = w' i) (v : ℕ → α) :
    pushN n w v = pushN n w' v := by
  funext i
  by_cases hi : i < n
  · simp only [pushN, if_pos hi, h i hi]
  · simp only [pushN, if_neg hi]

theorem pushN_succ (n : ℕ) (w v : ℕ → α) :
    pushN (n + 1) w v = pushN n w (push (w n) v) := by
  funext i
  by_cases hi : i < n
  · have h1 : i < n + 1 := by omega
    simp only [pushN, if_pos hi, if_pos h1]
  · by_cases e : i = n
    · subst e
      simp [pushN, push]
    · have h1 : ¬ i < n + 1 := by omega
      obtain ⟨k, hk⟩ : ∃ k, i - n = k + 1 := ⟨i - n - 1, by omega⟩
      have h2 : i - (n + 1) = k := by omega
      simp only [pushN, if_neg hi, if_neg h1, hk, h2, push]

theorem sat_exN : ∀ (n : ℕ) (φ : Fm) (v : ℕ → α),
    Sat (exN n φ) v ↔ ∃ w : ℕ → α, Sat φ (pushN n w v)
  | 0, φ, v => by
    simp only [exN, pushN_zero]
    exact ⟨fun h => ⟨v, h⟩, fun ⟨_, h⟩ => h⟩
  | n + 1, φ, v => by
    simp only [exN, Sat, sat_exN n φ]
    constructor
    · rintro ⟨x, w, h⟩
      refine ⟨fun i => if i < n then w i else x, ?_⟩
      rw [pushN_succ]
      have e1 : (if n < n then w n else x) = x := if_neg (lt_irrefl n)
      rw [e1, pushN_congr (w' := w) (fun i hi => if_pos hi)]
      exact h
    · rintro ⟨w, h⟩
      rw [pushN_succ] at h
      exact ⟨w n, w, h⟩

theorem sat_allN : ∀ (n : ℕ) (φ : Fm) (v : ℕ → α),
    Sat (allN n φ) v ↔ ∀ w : ℕ → α, Sat φ (pushN n w v)
  | 0, φ, v => by
    simp only [allN, pushN_zero]
    exact ⟨fun h _ => h, fun h => h v⟩
  | n + 1, φ, v => by
    simp only [allN, sat_all, sat_allN n φ]
    constructor
    · intro h w
      rw [pushN_succ]
      exact h (w n) w
    · intro h x w
      have := h fun i => if i < n then w i else x
      rw [pushN_succ] at this
      have e1 : (if n < n then w n else x) = x := if_neg (lt_irrefl n)
      rw [e1, pushN_congr (w' := w) (fun i hi => if_pos hi)] at this
      exact this

/-- The assignment under `n` universal and `n` existential quantifiers. -/
def lay (n : ℕ) (y x v : ℕ → α) : ℕ → α := pushN n y (pushN n x v)

theorem lay_y {n i : ℕ} (h : i < n) (y x v : ℕ → α) : lay n y x v i = y i := by
  simp [lay, pushN, h]

theorem lay_x {n i : ℕ} (h : i < n) (y x v : ℕ → α) : lay n y x v (n + i) = x i := by
  simp [lay, pushN, h]

theorem lay_a (n : ℕ) (y x v : ℕ → α) : lay n y x v (2 * n) = v 0 := by
  have h1 : ¬ 2 * n < n := by omega
  have h2 : 2 * n - n = n := by omega
  simp [lay, pushN, h1, h2]

def coreBody (n : ℕ) : Fm :=
  .and (conj ((List.range n).map fun i =>
      conj ((List.range n).map fun j => iff (.lt (n + i) (n + j)) (.lt i j))))
    (.and (conj ((List.range n).map fun i => imp (.lt (n + i) (2 * n)) (.eq i (n + i))))
      (.and (conj ((List.range n).map fun i => .lt i (2 * n)))
        (conj ((List.range n).sublists.map fun I =>
          conj ((List.range (n + 1)).map fun m => iff (.fact (I.map (n + ·)) m) (.fact I m))))))

/-- The formula for copies of `n` points. -/
def coreFm (n : ℕ) : Fm := allN n (exN n (coreBody n))

/-- The meaning of `coreFm n` at the point `a`. -/
def P (n : ℕ) (a : α) : Prop := ∀ x : ℕ → α, ∃ y : ℕ → α,
  (∀ i < n, ∀ j < n, (x i < x j ↔ y i < y j)) ∧ (∀ i < n, x i < a → y i = x i) ∧
    (∀ i < n, y i < a) ∧
    ∀ I : List ℕ, List.Sublist I (List.range n) → ∀ m < n + 1,
      (Fct (I.map x) m ↔ Fct (I.map y) m)

theorem sat_coreBody (n : ℕ) (y x v : ℕ → α) : Sat (coreBody n) (lay n y x v) ↔
    ((∀ i < n, ∀ j < n, (x i < x j ↔ y i < y j)) ∧ (∀ i < n, x i < v 0 → y i = x i) ∧
      (∀ i < n, y i < v 0) ∧
      ∀ I : List ℕ, List.Sublist I (List.range n) → ∀ m < n + 1,
        (Fct (I.map x) m ↔ Fct (I.map y) m)) := by
  simp only [coreBody, Sat, sat_conj_map, List.mem_range, List.mem_sublists, sat_iff, sat_imp]
  refine and_congr (forall₂_congr fun i hi => forall₂_congr fun j hj => ?_)
    (and_congr (forall₂_congr fun i hi => ?_) (and_congr (forall₂_congr fun i hi => ?_)
      (forall₂_congr fun I hI => forall₂_congr fun m _ => ?_)))
  · rw [lay_x hi, lay_x hj, lay_y hi, lay_y hj]
  · rw [lay_x hi, lay_a, lay_y hi]
  · rw [lay_y hi, lay_a]
  · have e1 : (I.map (n + ·)).map (lay n y x v) = I.map x := by
      rw [List.map_map]
      exact List.map_congr_left fun i hi => lay_x (List.mem_range.mp (hI.subset hi)) y x v
    have e2 : I.map (lay n y x v) = I.map y :=
      List.map_congr_left fun i hi => lay_y (List.mem_range.mp (hI.subset hi)) y x v
    rw [e1, e2]

theorem sat_coreFm (n : ℕ) (v : ℕ → α) : Sat (coreFm n) v ↔ P n (v 0) := by
  simp only [coreFm, sat_allN, sat_exN]
  exact forall_congr' fun x => exists_congr fun y => sat_coreBody n y x v

theorem idx_getElem {L : List α} (pw : L.Pairwise (· < ·)) (i : ℕ) (hi : i < L.length) :
    L.idxOf L[i] = i := by
  have hm : L[i] ∈ L := List.getElem_mem hi
  have lt : L.idxOf L[i] < L.length := List.idxOf_lt_length_of_mem hm
  have e : L[L.idxOf L[i]] = L[i] := List.getElem_idxOf lt
  have st := List.pairwise_iff_getElem.mp pw
  rcases lt_trichotomy (L.idxOf L[i]) i with l | l | l
  · have key := st _ _ lt hi l
    rw [e] at key
    exact absurd key (lt_irrefl _)
  · exact l
  · have key := st _ _ hi lt l
    rw [e] at key
    exact absurd key (lt_irrefl _)

/-- **A point is a core point iff every `P n` holds at it.** -/
theorem coreI_iff_P (a : α) : CoreI a ↔ ∀ n, P n a := by
  classical
  constructor
  · intro core n x
    let F : Finset α := ((List.range n).map x).toFinset
    have mem : ∀ i < n, x i ∈ F := fun i hi =>
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_range.mpr hi))
    obtain ⟨h, ch, lt⟩ := core F
    refine ⟨fun i => h (x i), fun i hi j hj => ⟨ch.1 _ (mem i hi) _ (mem j hj), fun l => ?_⟩,
      fun i hi xa => ch.2.1 _ (mem i hi) xa, fun i hi => lt _ (mem i hi), fun I hI m _ => ?_⟩
    · rcases lt_trichotomy (x i) (x j) with c | c | c
      · exact c
      · have l' : h (x i) < h (x j) := l
        rw [c] at l'
        exact absurd l' (lt_irrefl _)
      · have l' : h (x i) < h (x j) := l
        exact absurd l' (lt_asymm (ch.1 _ (mem j hj) _ (mem i hi) c))
    · have e : I.map (fun i => h (x i)) = (I.map x).map h := by
        rw [List.map_map]
        rfl
      rw [e]
      exact ch.2.2 (I.map x) m fun y hy => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        exact mem i (List.mem_range.mp (hI.subset hi))
  · intro hP F
    obtain ⟨L, hL⟩ : ∃ L, L = F.sort (· ≤ ·) := ⟨_, rfl⟩
    have pw : L.Pairwise (· < ·) := by rw [hL]; exact (F.sortedLT_sort).pairwise
    have memL : ∀ p, p ∈ L ↔ p ∈ F := fun p => by rw [hL]; exact Finset.mem_sort _
    let n := L.length
    let x : ℕ → α := fun i => L.getD i a
    have xi : ∀ i (hi : i < n), x i = L[i] := fun i hi => List.getD_eq_getElem _ _ hi
    obtain ⟨y, yo, yfix, ylt, yf⟩ := hP n x
    let ix : α → ℕ := fun p => L.idxOf p
    have ixlt : ∀ p ∈ F, ix p < n := fun p hp => List.idxOf_lt_length_of_mem ((memL p).mpr hp)
    have xix : ∀ p ∈ F, x (ix p) = p := fun p hp => by
      rw [xi _ (ixlt p hp)]
      exact List.getElem_idxOf (ixlt p hp)
    have ixx : ∀ i < n, ix (x i) = i := fun i hi => by
      change L.idxOf (x i) = i
      rw [xi i hi]
      exact idx_getElem pw i hi
    let h : α → α := fun p => y (ix p)
    have hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q := fun p hp q hq pq =>
      (yo _ (ixlt p hp) _ (ixlt q hq)).mp (by rw [xix p hp, xix q hq]; exact pq)
    have hrefl : ∀ p ∈ F, ∀ q ∈ F, h p < h q → p < q := fun p hp q hq l => by
      have := (yo _ (ixlt p hp) _ (ixlt q hq)).mpr l
      rwa [xix p hp, xix q hq] at this
    have mapx : (List.range n).map x = L := by
      apply List.ext_getElem (by simp [n])
      intro i h1 h2
      rw [List.getElem_map, List.getElem_range]
      exact xi i h2
    have key : ∀ I : List ℕ, List.Sublist I (List.range n) → (I.map x).map h = I.map y := by
      intro I hI
      rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      change y (ix (x i)) = y i
      rw [ixx i (List.mem_range.mp (hI.subset hi))]
    have repr : ∀ ys : List α, (∀ p ∈ ys, p ∈ F) → ys.Pairwise (· < ·) →
        ∃ I : List ℕ, List.Sublist I (List.range n) ∧ ys = I.map x := by
      intro ys sub pwy
      have sl : List.Sublist ys L := List.sublist_of_subperm_of_pairwise
        (List.subperm_of_subset (pwy.imp ne_of_lt) fun p hp => (memL p).mpr (sub p hp)) pwy pw
      rw [← mapx] at sl
      obtain ⟨I, hI, e⟩ := List.sublist_map_iff.mp sl
      exact ⟨I, hI, e⟩
    refine ⟨h, ⟨hmono, fun p hp pa => ?_, fun ys m sub => ⟨fun f => ?_, fun f => ?_⟩⟩,
      fun p hp => ylt _ (ixlt p hp)⟩
    · have := yfix _ (ixlt p hp) (by rw [xix p hp]; exact pa)
      change y (ix p) = p
      rw [this, xix p hp]
    · have sh := fact_shape f
      obtain ⟨I, hI, rfl⟩ := repr ys sub sh.1
      have mn : m < n + 1 := by
        have h1 := sh.2.2
        have h2 := hI.length_le
        simp only [List.length_map, List.length_range] at h1 h2
        omega
      rw [key I hI]
      exact (yf I hI m mn).mp f
    · have sh := fact_shape f
      have pwm := sh.1
      rw [List.pairwise_map] at pwm
      have pwy : ys.Pairwise (· < ·) :=
        pwm.imp_of_mem fun {p q} hp hq l => hrefl p (sub p hp) q (sub q hq) l
      obtain ⟨I, hI, rfl⟩ := repr ys sub pwy
      have mn : m < n + 1 := by
        have h1 := sh.2.2
        have h2 := hI.length_le
        simp only [List.length_map, List.length_range] at h1 h2
        omega
      rw [key I hI] at f
      exact (yf I hI m mn).mpr f

/-- **A point is a core point iff every `coreFm n` holds at it.** -/
theorem coreI_iff_sat (a : α) : CoreI a ↔ ∀ n, Sat (coreFm n) (fun _ => a) := by
  rw [coreI_iff_P]
  exact forall_congr' fun n => (sat_coreFm n fun _ => a).symm

end Sem

section Ultrapower

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

/-- **Shift maps preserve and reflect core points.** -/
theorem core_shift {f : ℕ → ℕ} (hf : StrictMono f) (p : IterUlt M) :
    CoreI (shift M f hf p) ↔ CoreI p := by
  rw [coreI_iff_sat, coreI_iff_sat]
  exact forall_congr' fun n => sat_shift hf (coreFm n) fun _ => p

/-- **Every seed is a core point of the ultrapower.** -/
theorem seed_core_all (M : NormalMeasure Ω) (i : ℕ) : CoreI (seed (M := M) i) := by
  rw [coreI_iff_P]
  intro n
  have h0 : P n (seed (M := M) 0) := (coreI_iff_P _).mp (seed_coreI M) n
  have e := seeds_indiscernible (M := M) (coreFm n) (I := fun k => k) (J := fun k => k + i)
    (fun _ _ h => h) (fun _ _ h => Nat.add_lt_add_right h i)
  rw [sat_coreFm, sat_coreFm] at e
  have e' : P n (seed (M := M) 0) ↔ P n (seed (M := M) (0 + i)) := e
  rw [Nat.zero_add] at e'
  exact e'.mp h0

/-- **The core points of the measured order have measure one.** -/
theorem core_measure_one (M : NormalMeasure Ω) : {x : Ω | CoreI x} ∈ M.U := by
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  have each : ∀ n, prodMem M 1 {xs : Fin 1 → Ω | P n (xs 0)} := by
    intro n
    have h0 : Sat (coreFm n) (fun k => seed (M := M) k) :=
      (sat_coreFm n _).mpr ((coreI_iff_P _).mp (seed_coreI M) n)
    have a1 := ((los_fm (coreFm n) _).mp h0).inter (val_seed (M := M) 0)
    have a2 : AE M {s : ℕ → Ω | P n (s 0)} := by
      refine a1.mono ?_
      rintro s ⟨hs, e⟩
      have hs' : P n (vals (fun k => seed (M := M) k) s 0) := (sat_coreFm n _).mp hs
      have e' : vals (fun k => seed (M := M) k) s 0 = s 0 := e
      rw [e'] at hs'
      exact hs'
    have sup : Supp 1 {s : ℕ → Ω | P n (s 0)} := fun s s' a hs => by
      have e0 : s 0 = s' 0 := a 0 Nat.one_pos
      change P n (s' 0)
      rw [← e0]
      exact hs
    refine prodMem_mono M (fun xs hx => ?_) (a2.at sup d)
    have e : pad d xs 0 = xs 0 := pad_agree d xs 0
    change P n (xs 0)
    rw [← e]
    exact hx
  have all := prodMem_countable (M := M) (N := 1) (fun n => {xs : Fin 1 → Ω | P n (xs 0)}) each
  have unf : {x : Ω | prodMem M 0 {ys | Fin.cons x ys ∈ {xs : Fin 1 → Ω | ∀ n, xs ∈ {xs : Fin 1 → Ω | P n (xs 0)}}}} ∈ M.U := all
  refine Filter.mem_of_superset unf fun x hx => ?_
  exact (coreI_iff_P x).mpr fun n => hx n

end Ultrapower

end LogicUnity.CrossRepo.FactLogic

#print axioms LogicUnity.CrossRepo.FactLogic.coreI_iff_sat
#print axioms LogicUnity.CrossRepo.FactLogic.core_shift
#print axioms LogicUnity.CrossRepo.FactLogic.seed_core_all
#print axioms LogicUnity.CrossRepo.FactLogic.core_measure_one

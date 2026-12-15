import Mathlib.Logic.Equiv.Fin.Basic
import Proofs.N27.Presents
import Alexander313.Wilken.PureRelationsSuccessorCriterion
import Alexander313.Wilken.PureRelationsCofinalCopies
import Alexander313.Wilken.PureRelationsSeparatedCopies
import Alexander313.Wilken.PureRelationsFiniteExtensionCriterion

/-!
# Wilken's signed pure order-two structure in the original problem language

The two syntax conventions differ in variable order, polarity of a one-block
matrix, and availability of a closed false atom. We transport truth both ways.
-/
namespace LogicUnity.CrossRepo.RnWilken313

open OriginalProblems.Patterns
open Alexander313.Wilken
open PureRelations (R1 R2 TupleBelow sigma1Truth sigma2Truth)

def rows : Rows
  | 0 => (· ≤ ·)
  | 1 => R1
  | 2 => R2
  | _ => fun _ _ => False

private abbrev ev (φ : Matrix) := φ.eval rows (· ≤ 2) false
private abbrev sat {m} (ψ : PureRelations.Matrix m) := ψ.realize R1 R2

/-- Original variables index the newest block first. Wilken appends it. -/
private def shift {n m} (e : Fin n ≃ Fin m) (k : ℕ) : Fin (k+n) ≃ Fin (m+k) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans
    ((Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv))

private def fits {n m} (e : Fin n ≃ Fin m) (v : ℕ → Ordinal.{0})
    (u : Fin m → Ordinal.{0}) := ∀ i : Fin n, v i = u (e i)

private def push {k} (v : ℕ → Ordinal.{0}) (w : Fin k → Ordinal.{0}) (i : ℕ) :=
  if h : i < k then w ⟨i,h⟩ else v (i-k)

private theorem fits_push {n m k} {e : Fin n ≃ Fin m} {v u} (h : fits e v u)
    (w : Fin k → Ordinal.{0}) : fits (shift e k) (push v w) (Fin.append u w) := by
  intro i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j => simp [shift, push, j.isLt]
  | inr j => simp [shift, push, h j]

private def matchesMatrix {n m} (e : Fin n ≃ Fin m) (φ : Matrix) (ψ : PureRelations.Matrix m) :=
  ∀ v u, fits e v u → (ev φ v ↔ sat ψ u)

private theorem toWilken {n m} (e : Fin n ≃ Fin m) (φ : Matrix) (hs : φ.inScope n) :
    ∃ ψ, matchesMatrix e φ ψ := by
  induction φ with
  | eqn i j =>
    exact ⟨.equal (e ⟨i,hs.1⟩) (e ⟨j,hs.2⟩), fun _ _ h =>
      iff_of_eq (congrArg₂ Eq (h ⟨i,hs.1⟩) (h ⟨j,hs.2⟩))⟩
  | le i j =>
    exact ⟨.lessEqual (e ⟨i,hs.1⟩) (e ⟨j,hs.2⟩), fun _ _ h =>
      iff_of_eq (congrArg₂ (· ≤ ·) (h ⟨i,hs.1⟩) (h ⟨j,hs.2⟩))⟩
  | row k i j =>
    let x := e ⟨i,hs.1⟩
    let y := e ⟨j,hs.2⟩
    refine ⟨match k with
      | 0 => .lessEqual x y
      | 1 => .first x y
      | 2 => .second x y
      | _ => .falsum, ?_⟩
    intro v u h
    have hi : v i = u x := h ⟨i,hs.1⟩
    have hj : v j = u y := h ⟨j,hs.2⟩
    simp only [ev, Matrix.eval, hi, hj]
    match k with
    | 0 | 1 | 2 | k+3 => simp [rows, sat, PureRelations.Matrix.realize]
  | add _ _ _ => exact ⟨.falsum, fun _ _ _ => by simp [ev, Matrix.eval, sat, PureRelations.Matrix.realize]⟩
  | neg φ ih =>
    obtain ⟨ψ,h⟩ := ih hs
    exact ⟨.neg ψ, fun v u hv => not_congr (h v u hv)⟩
  | conj φ χ ih jh =>
    obtain ⟨ψ,h⟩ := ih hs.1
    obtain ⟨θ,g⟩ := jh hs.2
    exact ⟨.conj ψ θ, fun v u hv => and_congr (h v u hv) (g v u hv)⟩

private theorem fromWilken {n m} (e : Fin n ≃ Fin m) (hn : 0 < n)
    (ψ : PureRelations.Matrix m) : ∃ φ, φ.inScope n ∧ matchesMatrix e φ ψ := by
  have atVar {v u} (h : fits e v u) (i : Fin m) : v (e.symm i) = u i := by
    rw [h, e.apply_symm_apply]
  induction ψ with
  | falsum => exact ⟨.neg (.eqn 0 0), ⟨hn, hn⟩, fun _ _ _ => not_iff_false_intro rfl⟩
  | equal i j =>
    exact ⟨.eqn (e.symm i) (e.symm j), ⟨(e.symm i).2,(e.symm j).2⟩,
      fun _ _ h => iff_of_eq (congrArg₂ Eq (atVar h i) (atVar h j))⟩
  | lessEqual i j =>
    exact ⟨.le (e.symm i) (e.symm j), ⟨(e.symm i).2,(e.symm j).2⟩,
      fun _ _ h => iff_of_eq (congrArg₂ (· ≤ ·) (atVar h i) (atVar h j))⟩
  | first i j =>
    exact ⟨.row 1 (e.symm i) (e.symm j), ⟨(e.symm i).2,(e.symm j).2⟩,
      fun _ _ h => (and_iff_right (by decide : 1 ≤ 2)).trans
        (iff_of_eq (congrArg₂ R1 (atVar h i) (atVar h j)))⟩
  | second i j =>
    exact ⟨.row 2 (e.symm i) (e.symm j), ⟨(e.symm i).2,(e.symm j).2⟩,
      fun _ _ h => (and_iff_right (by decide : 2 ≤ 2)).trans
        (iff_of_eq (congrArg₂ R2 (atVar h i) (atVar h j)))⟩
  | neg ψ ih =>
    obtain ⟨φ,s,h⟩ := ih
    exact ⟨.neg φ,s,fun v u hv => not_congr (h v u hv)⟩
  | conj ψ θ ih jh =>
    obtain ⟨φ,s,h⟩ := ih
    obtain ⟨χ,t,g⟩ := jh
    exact ⟨.conj φ χ,⟨s,t⟩,fun v u hv => and_congr (h v u hv) (g v u hv)⟩
  | disj ψ θ ih jh =>
    obtain ⟨φ,s,h⟩ := ih
    obtain ⟨χ,t,g⟩ := jh
    refine ⟨.neg (.conj (.neg φ) (.neg χ)),⟨s,t⟩,?_⟩
    intro v u hv
    change (¬ (¬ ev φ v ∧ ¬ ev χ v)) ↔ (sat ψ u ∨ sat θ u)
    rw [h v u hv, g v u hv, ← not_or, not_not]

private abbrev truth (a : Ordinal.{0}) := sigma rows (· ≤ 2) false a

private theorem one {p m : ℕ} {v u} (h : fits (Equiv.refl (Fin p)) v u)
    {φ ψ} (hs : matchesMatrix (shift (Equiv.refl (Fin p)) m) φ ψ) (a : Ordinal.{0}) :
    truth a φ [m] v ↔ sigma1Truth R1 R2 a p m (.neg ψ) u := by
  unfold sigma1Truth
  apply exists_congr
  intro w
  exact and_congr Iff.rfl (not_congr (hs _ _ (fits_push h w)))

private theorem two {p m n : ℕ} {v u} (h : fits (Equiv.refl (Fin p)) v u)
    {φ ψ} (hs : matchesMatrix (shift (shift (Equiv.refl (Fin p)) m) n) φ ψ)
    (a : Ordinal.{0}) : truth a φ [m,n] v ↔ sigma2Truth R1 R2 a p m n ψ u := by
  unfold sigma2Truth
  apply exists_congr
  intro w
  apply and_congr Iff.rfl
  change (¬ ∃ z : Fin n → Ordinal.{0}, TupleBelow a z ∧ ¬ ev φ (push (push v w) z)) ↔ _
  simp only [not_exists, not_and, not_not]
  exact forall_congr' fun z => imp_congr_right fun _ => hs _ _ (fits_push (fits_push h w) z)

private def Transfer (a b : Ordinal.{0}) (k : ℕ) :=
  ∀ (bs : List ℕ), bs.length ≤ k → ∀ (p : ℕ) (φ : Matrix), φ.inScope (bs.sum+p) →
    ∀ v : ℕ → Ordinal.{0}, (∀ i < p, v i < a) → (truth a φ bs v ↔ truth b φ bs v)

private theorem transfer {a b : Ordinal.{0}} {k : ℕ} (hk : k ≤ 2)
    (h₁ : PureRelations.Sigma1Elementary R1 R2 a b)
    (h₂ : k = 2 → PureRelations.Sigma2Elementary R1 R2 a b) : Transfer a b k := by
  intro bs hb p φ hs v hv
  let u := fun i : Fin p => v i
  have h : fits (Equiv.refl (Fin p)) v u := fun _ => rfl
  have hu : TupleBelow a u := fun i => hv _ i.2
  match bs with
  | [] => exact Iff.rfl
  | [m] =>
    obtain ⟨ψ,ht⟩ := toWilken (shift (Equiv.refl (Fin p)) m) φ (by simpa using hs)
    exact (one h ht a).trans ((h₁ p m (.neg ψ) u hu).trans (one h ht b).symm)
  | [m,n] =>
    obtain ⟨ψ,ht⟩ := toWilken (shift (shift (Equiv.refl (Fin p)) m) n) φ
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs)
    exact (two h ht a).trans ((h₂ (by simp at hb; omega) p m n ψ u hu).trans (two h ht b).symm)
  | m::n::l::bs => simp at hb; omega

private def extend {p} (u : Fin p → Ordinal.{0}) (i : ℕ) :=
  if h : i < p then u ⟨i,h⟩ else 0

private theorem untransfer₁ {a b : Ordinal.{0}} (ht : Transfer a b 1) :
    PureRelations.Sigma1Elementary R1 R2 a b := by
  intro p m ψ u hu
  by_cases hn : 0 < m+p
  · obtain ⟨φ,hs,g⟩ := fromWilken (shift (Equiv.refl (Fin p)) m) hn ψ
    have h : fits (Equiv.refl (Fin p)) (extend u) u := fun i => by simp [extend]
    have flip (c : Ordinal.{0}) : truth c (.neg φ) [m] (extend u) ↔ sigma1Truth R1 R2 c p m ψ u := by
      unfold sigma1Truth
      apply exists_congr
      intro w
      exact and_congr Iff.rfl ((not_not).trans (g _ _ (fits_push h w)))
    exact (flip a).symm.trans ((ht [m] le_rfl p (.neg φ)
      (by simpa [Matrix.inScope] using hs) (extend u)
      (fun i hi => by simpa [extend, hi] using hu ⟨i,hi⟩)).trans (flip b))
  · obtain rfl : m = 0 := by omega
    exact exists_congr fun _ => and_congr (iff_of_true (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)) Iff.rfl

private theorem untransfer₂ {a b : Ordinal.{0}} (ht : Transfer a b 2) :
    PureRelations.Sigma2Elementary R1 R2 a b := by
  intro p m n ψ u hu
  by_cases hn : 0 < n+(m+p)
  · obtain ⟨φ,hs,g⟩ := fromWilken (shift (shift (Equiv.refl (Fin p)) m) n) hn ψ
    have h : fits (Equiv.refl (Fin p)) (extend u) u := fun i => by simp [extend]
    exact (two h g a).symm.trans ((ht [m,n] le_rfl p φ
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs) (extend u)
      (fun i hi => by simpa [extend, hi] using hu ⟨i,hi⟩)).trans (two h g b))
  · obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    have empty (c : Ordinal.{0}) (x : Fin 0 → Ordinal.{0}) : TupleBelow c x := fun i => Fin.elim0 i
    simp only [sigma2Truth, empty, true_and, true_implies]

/-- Exact signed semantics, with no assumption about Carlson's covering equations. -/
theorem presents_rows : presents (· ≤ 2) false rows := by
  refine ⟨fun _ _ => Iff.rfl, ?_⟩
  intro k hk ha a b
  change k ≤ 2 at ha
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · rw [show rows 1 = R1 from rfl, PureRelations.R1_actual_iff]
    exact and_congr_right fun _ => ⟨fun h => transfer ha h (by simp), untransfer₁⟩
  · rw [show rows 2 = R2 from rfl, PureRelations.R2_actual_iff]
    exact and_congr_right fun _ =>
      ⟨fun h => transfer ha (PureRelations.sigma2Elementary_sigma1 _ _ _ _ h) (fun _ => h),
       untransfer₂⟩

theorem agree {R : Rows} (h : presents (· ≤ 2) false R) :
    R 1 = R1 ∧ R 2 = R2 :=
  ⟨Proofs.N27.presents_unique_fun h presents_rows 1 (.inr (by decide)),
   Proofs.N27.presents_unique_fun h presents_rows 2 (.inr le_rfl)⟩

/-- Wilken's successor criterion now applies directly to any pure two-row presentation. -/
theorem successor_iff {R : Rows} (h : presents (· ≤ 2) false R) (a : Ordinal.{0}) :
    R 1 a (a+1) ↔ Order.IsSuccLimit a ∧ ∀ d, d < a → R 2 d a →
      IsLUB {x | x < a ∧ R 2 d x} a := by
  rw [(agree h).1, (agree h).2]
  exact PureRelations.SuccessorCriterion.R1_successor_iff_limit_suprema a

end LogicUnity.CrossRepo.RnWilken313

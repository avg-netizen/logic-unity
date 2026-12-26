-- Origin: logic-lineages, module Proofs.N61.EpsilonCertificates; 134 of 159 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.VeblenOmegaPower

/-! # EpsilonCertificates

14 of the 14 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`EpsilonCertificate`, `epsilonMatrix`, `epsilonMatrix_scope`, `certificate_sigma`, `certificate_start_lt`,
`certificate_tail`, `prependPoint`, `certificate_prepend`, `zero_certificate`, `certificate_end_epsilon`,
`certificate_start_veblen`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open scoped Ordinal

def EpsilonCertificate (R : Rows) (n : ℕ) (b : Ord) (f : ℕ → Ord) : Prop :=
  (∀ i < n+2, f i<b) ∧
  (∀ i < n, f i < f (i+1) ∧ R 1 (f i) (f (i+1))) ∧
  f n + f n = f (n+1) ∧ R 1 (f n) (f (n+1))

def chainAtoms (n : ℕ) : List Matrix :=
  (List.range n).flatMap fun i => [.neg (.le (i+1) i),.row 1 i (i+1)]

def epsilonMatrix (n : ℕ) : Matrix :=
  andMatrix (.neg (.le 0 (n+2)) :: .add n n (n+1) :: .row 1 n (n+1) :: chainAtoms n)

theorem epsilonMatrix_scope (n : ℕ) : (.neg (epsilonMatrix n) : Matrix).inScope ([n+2].sum+1) := by
  simp only [Matrix.inScope,List.sum_cons,List.sum_nil,add_zero]
  apply andMatrix_scope (by omega)
  intro M hM
  simp only [List.mem_cons] at hM
  rcases hM with rfl|rfl|rfl|hM
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega,by omega⟩
  · exact ⟨by omega,by omega⟩
  · obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hM
    have hi' := List.mem_range.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨by omega,by omega⟩
    · exact ⟨by omega,by omega⟩

theorem epsilonMatrix_eval {R : Rows} {A : ℕ → Prop} (h1 : A 1) (n : ℕ) (p : Ord)
    (v : Fin (n+2) → Ord) :
    (epsilonMatrix n).eval R A true (push (n+2) v (fun _ => p)) ↔
      p<v 0 ∧ v ⟨n,by omega⟩ + v ⟨n,by omega⟩ = v ⟨n+1,by omega⟩ ∧
      R 1 (v ⟨n,by omega⟩) (v ⟨n+1,by omega⟩) ∧
      ∀ i (hi : i<n), v ⟨i,by omega⟩ < v ⟨i+1,by omega⟩ ∧ R 1 (v ⟨i,by omega⟩) (v ⟨i+1,by omega⟩) := by
  rw [epsilonMatrix,andMatrix_eval]
  have X0 : 0 < n+2 := by omega
  have Xn : n < n+2 := by omega
  have Xs : n+1 < n+2 := by omega
  simp only [List.mem_cons,forall_eq_or_imp,Matrix.eval, h1, true_and, push, dif_pos X0,
    dif_pos Xn,dif_pos Xs,dif_neg (lt_irrefl (n+2)),not_le]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  simp only [chainAtoms,List.mem_flatMap]
  constructor
  · intro H i hi
    have X : i < n+2 := by omega
    have Y : i+1 < n+2 := by omega
    have hL := H (.neg (.le (i+1) i)) ⟨i,List.mem_range.mpr hi,by simp⟩
    have hR := H (.row 1 i (i+1)) ⟨i,List.mem_range.mpr hi,by simp⟩
    exact ⟨by simpa only [Matrix.eval,push,dif_pos X,dif_pos Y,not_le] using hL,
      by simpa only [Matrix.eval,push,dif_pos X,dif_pos Y,h1,true_and] using hR⟩
  · intro H M hM
    obtain ⟨i,hi,h⟩ := hM
    have hI := List.mem_range.mp hi
    have X : i < n+2 := by omega
    have Y : i+1 < n+2 := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · simpa only [Matrix.eval,push,dif_pos X,dif_pos Y,not_le] using (H i hI).1
    · simpa only [Matrix.eval,push,dif_pos X,dif_pos Y,h1,true_and] using (H i hI).2

theorem certificate_sigma {R : Rows} {A : ℕ → Prop} (h1 : A 1) (n : ℕ) (b p : Ord) :
    sigma R A true b (.neg (epsilonMatrix n)) [n+2] (fun _ => p) ↔
      ∃ f : ℕ → Ord, p<f 0 ∧ EpsilonCertificate R n b f := by
  change (∃ v : Fin (n+2) → Ord, (∀ i, v i<b) ∧
    ¬ (.neg (epsilonMatrix n) : Matrix).eval R A true (push (n+2) v (fun _ => p))) ↔ _
  simp only [Matrix.eval,not_not,epsilonMatrix_eval h1]
  constructor
  · rintro ⟨v,hv,hp,hD,hE,hL⟩
    let f : ℕ → Ord := fun i => if hi : i<n+2 then v ⟨i,hi⟩ else 0
    have hF (i : ℕ) (hi : i<n+2) : f i=v ⟨i,hi⟩ := dif_pos hi
    refine ⟨f,?_,fun i hi => (hF i hi).symm ▸ hv ⟨i,hi⟩,?_,?_,?_⟩
    · rw [hF 0 (by omega)]
      exact hp
    · intro i hi
      simpa only [hF i (by omega),hF (i+1) (by omega)] using hL i hi
    · simpa only [hF n (by omega),hF (n+1) (by omega)] using hD
    · simpa only [hF n (by omega),hF (n+1) (by omega)] using hE
  · rintro ⟨f,hp,hb,hL,hD,hE⟩
    exact ⟨fun i => f i,fun i => hb _ i.isLt,hp,hD,hE,hL⟩

theorem certificate_start_lt {R : Rows} {n : ℕ} {b : Ord} {f : ℕ → Ord}
    (h : EpsilonCertificate R n b f) : f 0<b :=
  h.1 0 (by omega)

theorem certificate_tail {R : Rows} {n : ℕ} {b : Ord} {f : ℕ → Ord}
    (h : EpsilonCertificate R (n+1) b f) : EpsilonCertificate R n b (fun i => f (i+1)) := by
  refine ⟨fun i hi => h.1 (i+1) (by omega),fun i hi => h.2.1 (i+1) (by omega),h.2.2.1,h.2.2.2⟩

def prependPoint (a : Ord) (f : ℕ → Ord) : ℕ → Ord
  | 0 => a
  | i+1 => f i

theorem certificate_prepend {R : Rows} {n : ℕ} {a b : Ord} {f : ℕ → Ord}
    (ha : a<b) (hLt : a<f 0) (hR : R 1 a (f 0)) (h : EpsilonCertificate R n b f) :
    EpsilonCertificate R (n+1) b (prependPoint a f) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,h.2.2.1,h.2.2.2⟩
  · cases i with
    | zero => exact ha
    | succ i => exact h.1 i (by omega)
  · cases i with
    | zero => exact ⟨hLt,hR⟩
    | succ i => exact h.2.1 i (by omega)

theorem zero_certificate {R : Rows} (hR : presents (· ≤ 1) true R) {a b : Ord}
    (ha : ω^a=a) (hB : a+a<b) :
    ∃ f, f 0=a ∧ EpsilonCertificate R 0 b f := by
  let f := prependPoint a (fun _ => a+a)
  refine ⟨f,rfl,fun i hi => ?_,fun i hi => False.elim (Nat.not_lt_zero _ hi),rfl,?_⟩
  · cases i with
    | zero => exact le_self_add.trans_lt hB
    | succ i =>
      exact hB
  · exact (rowOne_double_iff hR (epsilon_pos ha)).mpr ha

theorem certificate_end_epsilon {R : Rows} (hR : presents (· ≤ 1) true R)
    {n : ℕ} {b : Ord} {f : ℕ → Ord} (hn : 0<n) (h : EpsilonCertificate R n b f) :
    ω^(f n)=f n := by
  have he := h.2.1 (n-1) (by omega)
  have hn0 : 0<f n := by
    rw [← show n-1+1=n by omega]
    exact (zero_le : 0 ≤ f (n-1)).trans_lt he.1
  exact (rowOne_double_iff hR hn0).mp (h.2.2.1.symm ▸ h.2.2.2)

theorem certificate_path {R : Rows} (hR : presents (· ≤ 1) true R)
    {n : ℕ} {b : Ord} {f : ℕ → Ord} (h : EpsilonCertificate R n b f) :
    ∀ i ≤ n, R 1 (f 0) (f i) := by
  intro i hi
  induction i with
  | zero => exact row_reflexive hR Nat.one_pos le_rfl _
  | succ i ih => exact rowOne_transitive hR le_rfl (ih (by omega)) (h.2.1 i (by omega)).2

theorem certificate_start_veblen {R : Rows} (hR : presents (· ≤ 1) true R)
    {n : ℕ} {b : Ord} {f : ℕ → Ord} (h : EpsilonCertificate R (n+1) b f) :
    f 0∈Set.range (veblen PureCut) := by
  have hF : ∀ i ≤ n, f 1 ≤ f (i+1) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (ih (by omega)).trans (h.2.1 (i+1) (by omega)).1.le
  have hL : f 0 < f (n+1) := (h.2.1 0 (by omega)).1.trans_le (hF n (by omega))
  exact rowOne_to_epsilon_veblen_power hR le_rfl hL
    (certificate_end_epsilon hR (by omega) h) (certificate_path hR h _ le_rfl)

end Proofs.N61

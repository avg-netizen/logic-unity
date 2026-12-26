-- Origin: logic-lineages, module Proofs.N61.RespectContinuity; 72 of 86 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Veblen
import Proofs.N61.DiagramRecursion
import Proofs.N61.StrictRows

/-! # RespectContinuity

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`presented_row_trans`, `presented_row_formula`, `row_respects_previous`, `row_through_cofinal_previous`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

theorem presented_row_trans {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    {k : ℕ} (hK : A k) {a b c : Ord} (hAB : R k a b) (hBC : R k b c) : R k a c := by
  rcases Nat.eq_zero_or_pos k with rfl|hPos
  · exact (hR.1 _ _).mpr ((hR.1 _ _).mp hAB |>.trans ((hR.1 _ _).mp hBC))
  · have H := (hR.2 k hPos hK a b).mp hAB
    have K := (hR.2 k hPos hK b c).mp hBC
    exact (hR.2 k hPos hK a c).mpr ⟨H.1.trans K.1,fun ks hk n p hp v hv =>
      (H.2 ks hk n p hp v hv).trans (K.2 ks hk n p hp v (fun i hi => (hv i hi).trans_le H.1))⟩

theorem presented_row_formula {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    {k : ℕ} (hK : A k) {a b : Ord} (h : R k a b)
    (ks : List ℕ) (hk : ks.length ≤ k) (n : ℕ) (p : Matrix) (hp : p.inScope (ks.sum+n)) (v : ℕ → Ord)
    (hv : ∀ i < n, v i < a) : sigma R A additive a p ks v ↔ sigma R A additive b p ks v := by
  rcases Nat.eq_zero_or_pos k with rfl|hPos
  · have e : ks=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    subst ks
    exact Iff.rfl
  · exact ((hR.2 k hPos hK _ _).mp h).2 ks hk n p hp v hv

theorem row_respects_previous {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    {k : ℕ} (hK : A k) (hNext : A (k+1))
    {a b c : Ord} (hAB : a ≤ b) (hAC : R (k+1) a c) (hBC : R k b c) : R (k+1) a b := by
  have hB : b ≤ c := presented_row_le hR hK hBC
  have hSmall : R k a c := presented_row_down hR hK hNext (Nat.le_succ _) hAC
  refine (hR.2 _ (Nat.zero_lt_succ _) hNext a b).mpr ⟨hAB,fun ks hKs n p hp v hv => ?_⟩
  rcases ks with (_|⟨m,ks⟩)
  · exact Iff.rfl
  · have h' : ks.length ≤ k := by simpa using hKs
    have hP : p.inScope (ks.sum+(m+n)) := by
      have he : (m::ks).sum+n=ks.sum+(m+n) := by simp; omega
      exact he ▸ hp
    constructor
    · rintro ⟨w,hw,hh⟩
      have hA' : ∀ i < m+n, push m w v i < a := push_below hv hw
      have hB' : ∀ i < m+n, push m w v i < b := fun i hi => (hA' i hi).trans_le hAB
      have hW := (presented_row_formula hR hK hSmall ks h' (m+n) p hP _ hA').not.mp hh
      exact ⟨w,fun i => (hw i).trans_le hAB,
        (presented_row_formula hR hK hBC ks h' (m+n) p hP _ hB').not.mpr hW⟩
    · rintro ⟨w,hw,hh⟩
      have hB' : ∀ i < m+n, push m w v i < b := push_below (fun i hi => (hv i hi).trans_le hAB) hw
      have hW := (presented_row_formula hR hK hBC ks h' (m+n) p hP _ hB').not.mp hh
      exact (presented_row_formula hR hNext hAC (m::ks) hKs n p hp v hv).mpr
        ⟨w,fun i => (hw i).trans_le hB,hW⟩

theorem row_through_cofinal_previous {R : Rows} {A : ℕ → Prop} {additive : Bool}
    (hR : presents A additive R) {k : ℕ} (hK : A k) (hNext : A (k+1))
    {a c : Ord} (hac : a < c)
    (h : ∀ t < c, ∃ d < c, t < d ∧ R k d c ∧ (a ≤ d → R (k+1) a d)) :
    R (k+1) a c := by
  have hSmall : R k a c := by
    obtain ⟨d,_,hd,hD,hA⟩ := h a hac
    exact presented_row_trans hR hK
      (presented_row_down hR hK hNext (Nat.le_succ _) (hA hd.le)) hD
  refine (hR.2 _ (Nat.zero_lt_succ _) hNext a c).mpr ⟨hac.le,fun ks hKs n p hp v hv => ?_⟩
  rcases ks with (_|⟨m,ks⟩)
  · exact Iff.rfl
  · have h' : ks.length ≤ k := by simpa using hKs
    have hP : p.inScope (ks.sum+(m+n)) := by
      have he : (m::ks).sum+n=ks.sum+(m+n) := by simp; omega
      exact he ▸ hp
    constructor
    · rintro ⟨w,hw,hh⟩
      have hA' : ∀ i < m+n, push m w v i < a := push_below hv hw
      exact ⟨w,fun i => (hw i).trans hac,
        (presented_row_formula hR hK hSmall ks h' (m+n) p hP _ hA').not.mp hh⟩
    · rintro ⟨w,hw,hh⟩
      let t := max a (Finset.univ.sup w)
      have ht : t < c := max_lt hac (finite_sup_lt ((zero_le : 0 ≤ a).trans_lt hac) w hw)
      obtain ⟨d,hd,htd,hD,hA⟩ := h t ht
      have hdA : a ≤ d := (le_max_left _ _).trans htd.le
      have hW (i : Fin m) : w i < d := (Finset.le_sup (f := w) (Finset.mem_univ i)).trans_lt
        ((le_max_right _ _).trans_lt htd)
      have hd' : ∀ i < m+n, push m w v i < d := push_below (fun i hi => (hv i hi).trans_le hdA) hW
      exact (presented_row_formula hR hNext (hA hdA) (m::ks) hKs n p hp v hv).mpr
        ⟨w,hW,(presented_row_formula hR hK hD ks h' (m+n) p hP _ hd').not.mpr hh⟩

end Proofs.N61

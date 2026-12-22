import LogicUnity.CrossRepo.PointerCoverTypeAxis

/-!
# Closure below a move forces the corresponding Veblen lower bound
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
open Script
variable {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
variable {u v a b c e : Expr} {s t : Cnf} {f g : NONote}
open TransfiniteVeblenCodeSem (Diag FixAll sec_fix sec_zero_coef base_fix_of_sec)
open Alexander313.Carlson (coreBound)
variable {a' b' : Expr} {m : ℕ}
open TransfiniteVeblenCodeSem (Sec mem_range_sec)
variable {t' δ α β γ : K}
variable {A B C D H : QiCode}
variable {xs ys : List QiCode}
open TransfiniteVeblenCodeSem (sec_normal sec_pos diag_normal range_sec_base)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
noncomputable section

theorem list_range {φ : K → K} {r : QiCode → K} (g : Order.IsNormal φ)
    (m : ∀ C D, idx C < idx D → r C < r D) (l : ∀ C, r C ∈ Set.range φ) (C : QiCode) :
    φ (idx C) ≤ r C := by
  choose k v using l
  have u : ∀ A B, raw A < raw B → k A < k B := by
    intro A B h
    apply g.strictMono.lt_iff_lt.mp
    rw [v,v]
    exact m _ _ (idx_iff.mpr h)
  exact (g.monotone (idx_upper u C)).trans_eq (v C)

def Tall (A B : QiCode) :=
  ∀ C, tri (idx A) (idx B) (idx C) ≤ idx (step A B [C])

theorem room_coeff (u : ∀ P Q, Earlier P Q A B → Tall P Q)
    (v : Earlier firstCode firstCode A B) (l : idx D < idx B) (C : QiCode) :
    tri (idx A) (idx D) (idx (step A B [C])) = idx (step A B [C]) := by
  let W := step A B [C]
  have q : idx B ≤ idx W := idx_le.mpr
    (reach_coeff epsilon_jump.normal epsilon_jump.eps (step_mem A B [C]).2)
  have e : Earlier A D A B := .inr ⟨rfl,l⟩
  apply closed_limit (tri_normal _ _) (cut_limit v _)
  intro c b
  obtain ⟨H,rfl⟩ := exists_at (b.trans (idx_lt _))
  exact (u _ _ e H).trans_lt (inside_one e (l.trans_le q) b)

theorem room_axis (u : ∀ P Q, Earlier P Q A B → Tall P Q)
    (v : Earlier firstCode firstCode A B) (l : idx D < idx A) (C : QiCode) :
    FixAll 1 (tier (idx D)) (idx (step A B [C])) := by
  apply tier_closed (cut_limit v _)
  intro b h c w
  obtain ⟨Q,rfl⟩ := exists_at (h.trans (idx_lt _))
  obtain ⟨H,rfl⟩ := exists_at (w.trans (idx_lt _))
  have e : Earlier D Q A B := .inl l
  exact (u _ _ e H).trans_lt (inside_one e h w)

theorem tall_step (u : ∀ P Q, Earlier P Q A B → Tall P Q) : Tall A B := by
  by_cases z : idx B = 0
  · by_cases e : idx A = 0
    · intro C
      rw [e,z,tri_base]
      exact exponential _ _ _
    have v : Earlier firstCode firstCode A B :=
      .inl (idx_first.trans_lt (pos_iff_ne_zero.mpr e))
    unfold Tall
    rw [z,tri_zero]
    apply list_range (tier_normal _) (strict_third A B)
    intro C
    apply (mem_range_sec 1 root_normal root_pos e).mpr
    intro d l
    obtain ⟨D,rfl⟩ := exists_at (l.trans (idx_lt _))
    exact room_axis u v l C
  have v : Earlier firstCode firstCode A B := by
    rcases (idx_le.mpr (first_le A)).lt_or_eq with a|a
    · exact .inl a
    exact .inr ⟨idx_inj a,idx_first.trans_lt (pos_iff_ne_zero.mpr z)⟩
  apply list_range (tri_normal _ _) (strict_third A B)
  intro C
  apply (mem_range_sec 0 (tier_normal _) (tier_pos _) z).mpr
  intro d l
  obtain ⟨D,rfl⟩ := exists_at (l.trans (idx_lt _))
  exact ⟨room_coeff u v l C,fun q r => (not_lt_of_ge zero_le r).elim⟩

theorem tall (A B : QiCode) : Tall A B := by
  induction A using WellFounded.induction
    (InvImage.wf idx (wellFounded_lt (α := K))) generalizing B with
  | h A p =>
    induction B using WellFounded.induction
      (InvImage.wf idx (wellFounded_lt (α := K))) with
    | h B q =>
      apply tall_step
      rintro P Q (l|⟨rfl,l⟩)
      · exact p P l Q
      exact q Q l

#print axioms list_range
#print axioms room_coeff
#print axioms room_axis
#print axioms tall_step
#print axioms tall

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

import LogicUnity.CrossRepo.PointerCoverTypeExact

/-!
# Removing the first change of base from a positive-stage head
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
variable {X Y Z x' y' z z' : K}
variable {f' : NONote}
noncomputable section

theorem raise_order : raw (promote A) < raw (promote B) ↔ idx A < idx B := by
  rw [raw_promote,raw_promote,← rank_lt_base_invariant epsilon_jump epsilon_jump.large]
  exact idx_iff.symm

theorem promote_inj : Function.Injective (fun A => raw (promote A)) := by
  intro A B eq
  apply idx_inj
  change raw (promote A) = raw (promote B) at eq
  rcases lt_trichotomy (idx A) (idx B) with l|l|l
  · exact (eq.not_lt (raise_order.mpr l)).elim
  · exact l
  exact (eq.symm.not_lt (raise_order.mpr l)).elim

def origin (x : K) : K := by
  classical
  exact if h : ∃ A, raw (promote A) = x then idx h.choose - 1 else 0

theorem origin_eq (A : QiCode) : origin (raw (promote A)) = idx A - 1 := by
  have h : ∃ B, raw (promote B) = raw (promote A) := ⟨_,rfl⟩
  unfold origin
  rw [dif_pos h,promote_inj h.choose_spec]

theorem positive_source (w : Printable 1 u) (v : coreBound < u.val E) :
    ∃ A, 0 < idx A ∧ raw (promote A) = u.val E := by
  obtain ⟨l,e⟩ := realize_spec epsilon_jump w
  let A := pack epsilon_jump (realize 1 u) l
  have k : raw (promote A) = u.val E := by
    rw [raw_promote,show unpack A = _ from unpack_pack epsilon_jump (realize 1 u) l,
      canonical_rank epsilon_jump.large l]
    exact e
  refine ⟨A,?_,k⟩
  rw [← idx_first,← raise_order,k,raw_promote]
  have m : unpack firstCode = .seed := (unpack_pack epsilon_jump .seed True.intro).trans rfl
  rw [m]
  exact v

theorem origin_positive (w : Printable 1 u) (v : coreBound < u.val E) :
    ∃ A, 1 + origin (u.val E) = idx A ∧ raw (promote A) = u.val E := by
  obtain ⟨A,l,h⟩ := positive_source w v
  refine ⟨A,?_,h⟩
  rw [← h,origin_eq]
  have t := Order.succ_le_iff.mpr l
  change (0:K) + 1 ≤ idx A at t
  rw [zero_add] at t
  exact Ordinal.add_sub_cancel_of_le t

theorem origin_strict (l : Printable 1 u) (r : Printable 1 v) (b : coreBound < u.val E)
    (q : u.val E < v.val E) : origin (u.val E) < origin (v.val E) := by
  obtain ⟨A,m,s⟩ := origin_positive l b
  obtain ⟨B,n,t⟩ := origin_positive r (b.trans q)
  apply (isNormal_add_right 1).strictMono.lt_iff_lt.mp
  rw [m,n,← raise_order,s,t]
  exact q

#print axioms raise_order
#print axioms origin_eq
#print axioms positive_source
#print axioms origin_strict

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

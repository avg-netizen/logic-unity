import LogicUnity.CrossRepo.PointerCoverTypeMarkOrder

/-!
# The exact operation on tape positions induced by changing base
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

theorem mark_bound (A : QiCode) : idx A ≤ mark (desc A) := by
  apply idx_upper (r := fun X => mark (desc X)) _ A
  intro X Y h
  rw [← desc_eq,← desc_eq Y] at h
  exact (mark_order _ (desc X) (desc Y) (Nat.lt_succ_self _)
    ⟨desc_print X,desc_clean X⟩ ⟨desc_print Y,desc_clean Y⟩).mp h

theorem mark_at_fix (l : Ready 0 u) (v : coreBound < u.val E)
    (h : FixAll (u.val E) E (u.val E)) :
    mark u = gate (origin (u.val E)) := by
  cases u with
  | seed => exact (lt_irrefl _ v).elim
  | move i a b s =>
    cases i with
    | zero =>
      have e := (head_data epsilon_jump 0 a b s).1
      exact (l.parts.2.2.2.2.no_diag epsilon_jump (h.2 _ e)).elim
    | succ => rfl

theorem promote_upper (v : 0 < idx A) :
    idx (promote A) ≤ gate (idx A - 1) := by
  have e := desc_eq (promote A)
  have h := promote_fixed v
  rw [← e] at h
  have w := mark_at_fix ⟨desc_print _,desc_clean _⟩ ((promote_high v).trans_eq e.symm) h
  rw [e,origin_eq] at w
  exact (mark_bound _).trans_eq w

theorem promote_lower (v : 0 < idx A) :
    gate (idx A - 1) ≤ idx (promote A) := by
  have j : 1 ≤ idx A := by
    have w := Order.succ_le_iff.mpr v
    change (0:K) + 1 ≤ idx A at w
    rwa [zero_add] at w
  have e := Ordinal.add_sub_cancel_of_le j
  obtain ⟨B,b⟩ := exists_at ((le_add_self.trans_eq e).trans_lt (idx_lt A))
  choose f w using fun C => exists_at (shifted_lt C)
  have m : ∀ C D, idx C < idx D → idx (promote (f C)) < idx (promote (f D)) := by
    intro C D u
    apply promote_strict
    rw [w,w]
    exact (isNormal_add_right 1).strictMono u
  have q (C : QiCode) : idx (promote (f C)) ∈ Set.range gate := by
    apply promote_gate
    rw [w]
    exact zero_lt_one.trans_le le_self_add
  have y := list_range gate_normal m q B
  have t : f B = A := idx_inj ((w B).trans (by rw [b,e]))
  rwa [b,t] at y

/-- Zero is fixed. Every positive input is uniquely 1 + ξ, with addition on the left. -/
theorem position_promote (v : 0 < idx A) :
    idx (promote A) = gate (idx A - 1) :=
  le_antisymm (promote_upper v) (promote_lower v)

theorem promote_at (h : idx A = 1+x) : idx (promote A) = gate x := by
  rw [position_promote ((zero_lt_one.trans_le le_self_add).trans_eq h.symm),h,Ordinal.add_sub_cancel]

theorem promote_first : promote firstCode = firstCode := by
  have v : raw (promote firstCode) = raw firstCode := by
    rw [raw_promote,raw_first,show unpack firstCode = .seed from
      (unpack_pack epsilon_jump .seed True.intro).trans rfl]
    rfl
  exact idx_inj (le_antisymm (idx_le.mpr v.le) (idx_le.mpr v.ge))

theorem promoted_iff (v : 0 < idx A) :
    (∃ B, promote B = A) ↔ idx A ∈ Set.range gate := by
  constructor
  · rintro ⟨B,rfl⟩
    apply promote_gate
    by_contra! t
    have e := idx_inj ((le_antisymm t zero_le).trans idx_first.symm)
    rw [e,promote_first,idx_first] at v
    exact lt_irrefl _ v
  rintro ⟨x,h⟩
  obtain ⟨C,c⟩ := exists_at ((gate_normal.strictMono.le_apply.trans_eq h).trans_lt (idx_lt A))
  obtain ⟨B,b⟩ := exists_at (shifted_lt C)
  rw [c] at b
  exact ⟨B,idx_inj ((promote_at b).trans h)⟩

#print axioms mark_bound
#print axioms promote_upper
#print axioms promote_lower
#print axioms position_promote
#print axioms promote_at
#print axioms promote_first
#print axioms promoted_iff

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

import LogicUnity.CrossRepo.RoadFiniteProofAudScope

/-!
# FINITE PROOF: the canonical order is a strict linear order, without ranks

"No descending sequence" is a well-order statement only for a linear order. Transitivity is L1. Here the third law is proved: two canonical codes that the comparison does not
separate are equal (`before_tri`). In the library this passes through the ranks of the tapes (`value_injective`); the paper proof has a test, no argument.

Idea: `tidy` removes each equality of an expression with one of its own parts. A reduced expression (`Red`) is therefore not equivalent to its second operand, nor to the first
atom of its sum. If two reduced expressions are equivalent, then the comparison did not answer by a scan, so their stages agree and their operands and sums are equivalent, and
the induction gives equal expressions.

Also here: `valN_nil`, whether the value of a tree is empty does not depend on the stage. With it the predicate `ShapeSubterm` in the proof of (b*) has decidable premises.
-/

namespace LogicUnity.CrossRepo.RoadFiniteProof.Aud

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.RoadFiniteProof.Reduce
open GeminiFiniteProofL2 (cmpCnf cmpCnfExpr cmpCnf_cons_cons cmpCnfExpr_eq_cmpCnf cmpExpr_move_unfold CmpPreorder valN)

/-! ### Reduced expressions -/

mutual
  /-- No part of the expression is equivalent to one of its own parts of the first level. -/
  def Red : Expr → Prop
    | .seed => True
    | .move i a b s => Red a ∧ Red b ∧ RedSum s ∧ cmpExpr (.move i a b s) b ≠ .eq ∧ cmpExpr (.move i a b s) (leading s) ≠ .eq
  def RedSum : Cnf → Prop
    | [] => True
    | (none, _) :: s => RedSum s
    | (some a, _) :: s => Red a ∧ RedSum s
end

theorem red_leading : ∀ {s : Cnf}, RedSum s → Red (leading s)
  | [], _ => trivial
  | (none, _) :: _, _ => trivial
  | (some _, _) :: _, h => h.1

theorem collapse_red {i : ℕ} {a b : Expr} {s : Cnf} (h : Red a) (k : Red b) (l : RedSum s) : Red (collapse i a b s) := by
  unfold collapse
  dsimp only
  split
  · exact k
  · split
    · exact red_leading l
    · exact ⟨h, k, l, ‹_›, ‹_›⟩

mutual
  theorem tidy_red : ∀ e : Expr, Red (tidy e)
    | .seed => trivial
    | .move _ a b s => collapse_red (tidy_red a) (tidy_red b) (tidySum_red s)
  theorem tidySum_red : ∀ s : Cnf, RedSum (tidySum s)
    | [] => trivial
    | (none, _) :: s => tidySum_red s
    | (some a, _) :: s => ⟨tidy_red a, tidySum_red s⟩
end

theorem opt_eq {o o' : Option Expr} {e e' : NONote} (h : cmpOptExp o e o' e' = .eq) :
    e = e' ∧ (o = none ∧ o' = none ∨ ∃ a b, o = some a ∧ o' = some b ∧ cmpExpr a b = .eq) := by
  cases o <;> cases o'
  · exact ⟨(CmpPreorder.cmpNONote_eq_iff _ _).mp h, .inl ⟨rfl, rfl⟩⟩
  · cases h
  · cases h
  · rename_i a b
    simp only [cmpOptExp, cmpHead] at h
    cases k : cmpExpr a b <;> rw [k] at h
    · cases h
    · exact ⟨(CmpPreorder.cmpNONote_eq_iff _ _).mp h, .inr ⟨a, b, rfl, rfl, k⟩⟩
    · cases h

theorem cnfExpr_eq {c : Cnf} {v : Expr} (h : cmpCnfExpr c v = .eq) : cmpExpr (leading c) v = .eq := by
  rw [cmpCnfExpr_eq_cmpCnf] at h
  cases c with
  | nil => cases h
  | cons x t =>
    obtain ⟨o, e⟩ := x
    rw [cmpCnf_cons_cons] at h
    cases k : cmpOptExp o e (some v) 0 <;> rw [k] at h <;> try cases h
    obtain ⟨-, h | ⟨a, b, rfl, h, l⟩⟩ := opt_eq k
    · cases h.2
    · cases h; exact l

/-- A scan that answers `eq` finds a component that is equivalent to the target. -/
theorem scan_eq {q v : Expr} {c : Cnf} {r : Ordering}
    (h : (match r with
      | .lt => (match cmpExpr q v with | .gt => Ordering.gt | .eq => cnfIsNilOrd c | .lt => cmpCnfExpr c v)
      | .eq => Ordering.gt
      | .gt => Ordering.gt) = .eq) : cmpExpr q v = .eq ∨ cmpExpr (leading c) v = .eq := by
  cases r <;> try cases h
  dsimp only at h
  cases k : cmpExpr q v <;> rw [k] at h
  · exact .inr (cnfExpr_eq h)
  · exact .inl rfl
  · cases h

theorem scan_eq' {q v : Expr} {c : Cnf} (h : (match cmpExpr q v with | .gt => Ordering.gt | .eq => cnfIsNilOrd c | .lt => cmpCnfExpr c v) = .eq) :
    cmpExpr q v = .eq ∨ cmpExpr (leading c) v = .eq := scan_eq (r := .lt) h

theorem swap_eq {r : Ordering} (h : r.swap = .eq) : r = .eq := by cases r <;> first | rfl | cases h

section
variable (L1 : CmpPreorder)
include L1

theorem red_no {n : ℕ} {p q v : Expr} {c : Cnf} (h : Red (.move n p q c)) (e : cmpExpr (.move n p q c) v = .eq) :
    ¬ (cmpExpr q v = .eq ∨ cmpExpr (leading c) v = .eq) := by
  rintro (k | k)
  · exact h.2.2.2.1 (L1.eq_trans e (L1.eq_symm k))
  · exact h.2.2.2.2 (L1.eq_trans e (L1.eq_symm k))

/-- **Equivalent reduced expressions are equal.** -/
theorem red_pair (m : ℕ) :
    (∀ u v : Expr, u.wt + v.wt < m → Red u → Red v → cmpExpr u v = .eq → u = v) ∧
    (∀ s t : Cnf, cnfWt s + cnfWt t < m → RedSum s → RedSum t → cmpCnf s t = .eq → s = t) := by
  induction m with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨E, C⟩ := ih
    constructor
    · intro u v w ru rv e
      cases u with
      | seed => cases v with | seed => rfl | move => cases e
      | move n p q c =>
        cases v with
        | seed => cases e
        | move n' p' q' c' =>
          have nu := red_no L1 ru e
          have nv := red_no L1 rv (L1.eq_symm e)
          rw [cmpExpr_move_unfold] at e
          dsimp only at e
          simp only [Expr.wt] at w
          split at e
          · exact absurd (scan_eq e) nu
          split at e
          · exact absurd (scan_eq (swap_eq e)) nv
          have en : n = n' := by omega
          subst en
          cases kp : cmpExpr p p' <;> rw [kp] at e <;> dsimp only at e
          · exact absurd (scan_eq' e) nu
          · cases kq : cmpExpr q q' <;> rw [kq] at e <;> dsimp only at e
            · exact absurd (.inr (cnfExpr_eq e)) nu
            · rw [E p p' (by omega) ru.1 rv.1 kp, E q q' (by omega) ru.2.1 rv.2.1 kq, C c c' (by omega) ru.2.2.1 rv.2.2.1 e]
            · exact absurd (.inr (cnfExpr_eq (swap_eq e))) nv
          · exact absurd (scan_eq' (swap_eq e)) nv
    · intro s t w rs rt e
      cases s with
      | nil => cases t with | nil => rfl | cons => cases e
      | cons x s =>
        cases t with
        | nil => cases e
        | cons y t =>
          obtain ⟨o, f⟩ := x
          obtain ⟨o', f'⟩ := y
          rw [cmpCnf_cons_cons] at e
          cases k : cmpOptExp o f o' f' <;> rw [k] at e <;> try cases e
          dsimp only at e
          obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, l⟩⟩ := opt_eq k
          · simp only [cnfWt] at w
            rw [C s t (by omega) rs rt e]
          · simp only [cnfWt] at w
            rw [E a b (by omega) rs.1 rt.1 l, C s t (by omega) rs.2 rt.2 e]

theorem red_unique {u v : Expr} (h : Red u) (k : Red v) (e : cmpExpr u v = .eq) : u = v :=
  (red_pair L1 (u.wt + v.wt + 1)).1 u v (Nat.lt_succ_self _) h k e
end

/-! ### The order of the canonical codes -/

/-- Equivalent sources, legal or not, have the same canonical form. -/
theorem canonical_unique {p q : Mixed} (e : p.cmp q = .eq) : canonical p = canonical q := by
  have L1 := GeminiFiniteProofWired.cmpPreorder
  have e : cmpExpr (p.toExpr 0) (q.toExpr 0) = .eq := e
  have : form p = form q := red_unique L1 (tidy_red _) (tidy_red _) (L1.eq_trans (GeminiFiniteProofL2.tidy_eq L1 _) (L1.eq_trans e (L1.eq_symm (GeminiFiniteProofL2.tidy_eq L1 _))))
  unfold canonical; rw [this]

/-- A canonical code is the tape printed from its own parse. -/
theorem code_eq (u : QiCode) : emitTape (epsStep 5) (Parse.source (epsStep 5) u.val) = u.val := by
  have h : (Parse.decode (epsStep 5) u.val).map (emitTape (epsStep 5)) = some u.val := u.property
  obtain ⟨p, e, k⟩ := Option.map_eq_some_iff.mp h
  rw [Parse.source, e]; exact k

/-- **Trichotomy**: canonical codes that the comparison does not separate are equal. -/
theorem before_tri (u v : QiCode) : before u v ∨ u = v ∨ before v u := by
  have L1 := GeminiFiniteProofWired.cmpPreorder
  cases h : cmpExpr ((unpack u).toExpr 0) ((unpack v).toExpr 0) with
  | lt => exact .inl h
  | gt => exact .inr (.inr (show cmpExpr _ _ = .lt by rw [L1.skew, h]; rfl))
  | eq =>
    have e : (Parse.source (epsStep 5) u.val).cmp (Parse.source (epsStep 5) v.val) = .eq :=
      L1.eq_trans (L1.eq_symm (unpack_eq u)) (L1.eq_trans h (unpack_eq v))
    refine .inr (.inl (Subtype.ext ?_))
    rw [← code_eq u, ← code_eq v, emitTape, emitTape, canonical_unique e]

theorem before_irrefl (u : QiCode) : ¬ before u u := by
  intro h
  have h : cmpExpr ((unpack u).toExpr 0) ((unpack u).toExpr 0) = .lt := h
  rw [GeminiFiniteProofWired.cmpPreorder.refl] at h; cases h

/-- **The canonical order is a strict linear order**, without ranks. -/
theorem before_linear : (∀ u : QiCode, ¬ before u u) ∧ (∀ u v w : QiCode, before u v → before v w → before u w) ∧ ∀ u v : QiCode, before u v ∨ u = v ∨ before v u :=
  ⟨before_irrefl, before_trans_free, before_tri⟩

/-! ### The formula of (b*) -/

theorem mulPow_nil (s : Cnf) (f : NONote) : cnfMulPow s f = [] ↔ s = [] := by
  cases s with
  | nil => simp [cnfMulPow]
  | cons x s => obtain ⟨o, e⟩ := x; simp only [cnfMulPow]; split <;> simp

theorem addOnto_nil (o : Option Expr) (e : NONote) (ys : Cnf) (h : ys ≠ []) (xs : Cnf) : cnfAddOnto o e ys xs ≠ [] := by
  cases xs with
  | nil => exact h
  | cons x xs => obtain ⟨o', e'⟩ := x; simp only [cnfAddOnto]; split; exacts [h, by simp]

theorem add_nil (xs ys : Cnf) : cnfAdd xs ys = [] ↔ xs = [] ∧ ys = [] := by
  cases ys with
  | nil => simp [cnfAdd]
  | cons y ys => obtain ⟨o, e⟩ := y; simpa [cnfAdd] using addOnto_nil o e _ (List.cons_ne_nil _ _) xs

/-- **Whether the value of a tree is empty does not depend on the stage.** So the premise "for every n" of `ShapeSubterm.mul` is a decidable one. -/
theorem valN_nil (x : Four) (n m : ℕ) : valN n x = [] ↔ valN m x = [] := by
  induction x generalizing n m with
  | atom p => simp [valN]
  | branch j x y z a b c =>
    simp only [valN]
    split
    · rw [add_nil, add_nil, a n m, b n m]
    split
    · rw [mulPow_nil, mulPow_nil, a n m]
    split
    · simp
    · exact c _ _

theorem valN_all (x : Four) : (∀ n, valN n x ≠ []) ↔ valN 0 x ≠ [] := ⟨fun h => h 0, fun h n k => h ((valN_nil x n 0).mp k)⟩

end LogicUnity.CrossRepo.RoadFiniteProof.Aud

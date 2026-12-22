import LogicUnity.CrossRepo.PointerCoverTypeEnumerate

/-!
# Every nontrivial change of base supplies an actual quaternary position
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

def promote (A : QiCode) : QiCode :=
  ⟨emitTape (epsStep 5) (.raise (unpack A)),
    standard_emit epsilon_jump (p := .raise (unpack A)) (unpack_data epsilon_jump A).1⟩

theorem raw_promote (A : QiCode) : raw (promote A) = (unpack A).rank (largeOn E) :=
  (value_pack epsilon_jump (p := .raise (unpack A))
    (unpack_data epsilon_jump A).1).trans (Mixed.rank_raise _)

theorem promote_strict (v : idx A < idx B) : idx (promote A) < idx (promote B) := by
  rw [idx_iff,raw_promote,raw_promote]
  exact (rank_lt_base_invariant epsilon_jump epsilon_jump.large _ _).mp (idx_iff.mp v)

theorem promote_high (v : 0 < idx A) : coreBound < raw (promote A) := by
  have r : raw firstCode < raw A := idx_iff.mp (idx_first.trans_lt v)
  rw [raw_first] at r
  rw [raw_promote]
  exact (rank_lt_base_invariant epsilon_jump epsilon_jump.large .seed (unpack A)).mp r

theorem higher_fix (h : Printable 1 e) (l : coreBound < e.val E) : FixAll (e.val E) E (e.val E) := by
  cases e with
  | seed => exact ((lt_irrefl _) l).elim
  | move i a b s =>
    have j := support epsilon_jump i
    have k := (head_data epsilon_jump i a b s).2
    have v := base_fix_of_sec _ j.normal (j.eps.pos 0) (b.val_pos epsilon_jump) k
    exact stage_large_mem epsilon_jump (n₁ := 0) (n₂ := i) h.1 ⟨_,v⟩

theorem promote_fixed (v : 0 < idx A) :
    FixAll (raw (promote A)) E (raw (promote A)) := by
  have h := toExpr_printable (unpack_data epsilon_jump A).1 1
  have w : ((unpack A).toExpr 1).val E = raw (promote A) :=
    (Mixed.toExpr_spec epsilon_jump (unpack A) 1).2.trans (raw_promote A).symm
  rw [← w]
  exact higher_fix h ((promote_high v).trans_eq w.symm)

theorem all_inside (v : FixAll (raw D) E (raw D)) (l : idx A < idx D) (u : idx B < idx D)
    (w : weight xs < raw D) : idx (step A B xs) < idx D := by
  have t := idx_iff.mp l
  have q := sectionAfter_cmp_of_diag epsilon_jump.normal epsilon_jump.eps t (v.2 _ t)
    (b := raw B) (c := weight xs)
  rw [idx_iff,step_val]
  exact (q.2.2 (idx_iff.mp u)).1 w

theorem gate_position (v : FixAll (raw D) E (raw D)) (l : 0 < idx D) :
    idx D ∈ Set.range gate := by
  have r : idx firstCode < idx D := idx_first.trans_lt l
  have s : Room (idx D) := by
    intro C h
    apply all_inside v r r
    rw [weight_cons,weight_one]
    exact raw_add (idx_iff.mp h) (idx_iff.mp h)
  apply gate_closed (s.limit l (idx_lt D).le)
  intro a x b y c z
  obtain ⟨A,rfl⟩ := exists_at (x.trans (idx_lt D))
  obtain ⟨B,rfl⟩ := exists_at (y.trans (idx_lt D))
  obtain ⟨C,rfl⟩ := exists_at (z.trans (idx_lt D))
  exact (tall A B C).trans_lt (all_inside v x y (by rw [weight_one];exact idx_iff.mp z))

theorem promote_gate (v : 0 < idx A) : idx (promote A) ∈ Set.range gate :=
  gate_position (promote_fixed v) (zero_le.trans_lt (promote_strict (idx_first.trans_lt v)))

#print axioms promote_strict
#print axioms promote_fixed
#print axioms all_inside
#print axioms gate_position
#print axioms promote_gate

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

import LogicUnity.CrossRepo.HeightWilkenTraceFocusCopy
import LogicUnity.CrossRepo.HeightChainUpperCompile

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

open HeightChainUpper (Stack Replay FreeSplit Pieces pieces compile)
open RnChainVeblenCube (chainValue)
open RnSerialCalibration (rows2_rows1)
open RnAnFamily (rows1_between)
open RnAllRowCore313 (rowTwo_between_of_rowOne)
open scoped Classical

variable {S U V : Finset O} {f g : O → O} {w z : O}
variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a : Trace}
variable {R : Rows} {A B : ℕ → O}

/-!
# Keeping track of the image of a distinguished point

These refinements of the join and wrap lemmas from
`HeightChainUpperReplay` expose the restrictions of the output map
to each piece. The combined replay can then identify any marked
coordinate, even in the interior.
-/

theorem join_mark (hR : presents (· ≤ 2) false R)
    (p : Replay R A B i U u v f) (q : Replay R A B i V v z g)
    (h : FreeSplit R U V) (uv : u ≤ v) (vz : v ≤ z) :
    ∃ e, Replay R A B i (U ∪ V) u z e ∧ (∀ x ∈ U, e x = f x) ∧ (∀ x ∈ V, e x = g x) := by
  let e := fun x => if x ∈ U then f x else g x
  have l (x) (a : x ∈ U) : e x = f x := if_pos a
  have r (x) (a : x ∈ V) : e x = g x :=
    if_neg (fun b => (h x b x a).1.ne rfl)
  refine ⟨e,⟨?_,?_,?_⟩,l,r⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with a|a
    · rw [l x a]
      exact ⟨(p.bounds x a).1,(p.bounds x a).2.trans vz⟩
    · rw [r x a]
      exact ⟨uv.trans_lt (q.bounds x a).1,(q.bounds x a).2⟩
  · intro x hx y hy xy
    rcases Finset.mem_union.mp hx with a|a <;> rcases Finset.mem_union.mp hy with b|b
    · rw [l x a,l y b]; exact p.pairs x a y b xy
    · rw [l x a,r y b]
      exact ⟨(p.bounds x a).2.trans_lt (q.bounds y b).1,
        fun w => ((h x a y b).2 w).elim,fun w => ((h x a y b).2 (rows2_rows1 hR w)).elim⟩
    · exact (xy.asymm (h y b x a).1).elim
    · rw [r x a,r y b]; exact q.pairs x a y b xy
  · intro x hx
    rcases Finset.mem_union.mp hx with b|b
    · rw [l x b]; exact p.links x b
    · rw [r x b]; exact q.links x b

theorem wrap_mark (hR : presents (· ≤ 2) false R)
    (p : Replay R (install A j c) (install B j b) (j+1) U b z f)
    (old : ∀ k < i, A k < c)
    (cut : ∀ k < i, R 2 (A k) c → k < j)
    (body : ∀ x ∈ U, c < x ∧ R 1 c x)
    (ub : u < b) (bz : b ≤ z) (reach : R 1 b z) (links : Links R B j b) :
    ∃ e, Replay R A B i (insert c U) u z e ∧ e c = b ∧ ∀ x ∈ U, e x = f x := by
  let e := fun x => if x = c then b else f x
  have l : e c = b := if_pos rfl
  have r (x) (a : x ∈ U) : e x = f x := if_neg (body x a).1.ne'
  refine ⟨e,⟨?_,?_,?_⟩,l,r⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|a
    · rw [l]; exact ⟨ub,bz⟩
    rw [r x a]
    exact ⟨ub.trans (p.bounds x a).1,(p.bounds x a).2⟩
  · intro x hx y hy xy
    have a : y ∈ U := by
      rcases Finset.mem_insert.mp hy with eq|a
      · subst y
        rcases Finset.mem_insert.mp hx with rfl|d
        · exact (lt_irrefl _ xy).elim
        exact (xy.asymm (body x d).1).elim
      exact a
    rw [r y a]
    rcases Finset.mem_insert.mp hx with rfl|d
    · rw [l]
      have k := p.links y a j (Nat.lt_succ_self j)
      rw [install_same,install_same] at k
      exact ⟨(p.bounds y a).1,fun _ => rows1_between hR (p.bounds y a).1.le
        (p.bounds y a).2 reach,k⟩
    rw [r x d]; exact p.pairs x d y a xy
  · intro x hx k ki t
    rcases Finset.mem_insert.mp hx with rfl|a
    · rw [l]; exact (links k (cut k ki t)).2
    have kj := cut k ki (rowTwo_between_of_rowOne hR (by decide) le_rfl t
      (body x a).2 (old k ki).le (body x a).1.le)
    have g := p.links x a k (Nat.lt_succ_of_lt kj)
    rw [install_before kj,install_before kj] at g
    rw [r x a]
    exact g t

theorem combine_mark (hR : presents (· ≤ 2) false R)
    (q : Pieces R S U V c d)
    (p : Replay R (install A j c) (install B j b) (j+1) U b e f)
    (r : Replay R A B i V w z g)
    (old : ∀ k < i, A k < c)
    (cut : ∀ k < i, R 2 (A k) c → k < j)
    (vb : v < b) (be : b ≤ e) (reach : R 1 b e) (links : Links R B j b)
    (ew : e ≤ w) (wz : w ≤ z) :
    ∃ h, Replay R A B i S v z h ∧ h c = b ∧ (∀ x ∈ U, h x = f x) ∧
      (∀ x ∈ V, h x = g x) := by
  obtain ⟨k,t,hc,hu⟩ := wrap_mark hR p old cut
    (fun x hx => ⟨(q.interval x hx).1,(q.interval x hx).2.2⟩) vb be reach links
  have m : Replay R A B i (insert c U) v w k :=
    ⟨fun x hx => ⟨(t.bounds x hx).1,(t.bounds x hx).2.trans ew⟩,t.pairs,t.links⟩
  obtain ⟨h,s,l,a⟩ := join_mark hR m r q.split ((vb.le.trans be).trans ew) wz
  rw [q.eq] at s
  exact ⟨h,s,(l c (Finset.mem_insert_self ..)).trans hc,
    fun x hx => (l _ (Finset.mem_insert_of_mem hx)).trans (hu _ hx),a⟩

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.combine_mark


import LogicUnity.CrossRepo.GlobalMove

/-! Raise one unbounded source in arbitrary finite diagrams while
fixing all earlier parameters. Above the source we can start with
arbitrary fresh unbounded points, then restore the exact bounded caps. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows} {p q : O}

/-- Only the effect at and below p is prescribed. -/
def RaisesAt (p q x y : O) : Prop := (x < p → y=x) ∧ (x=p → y=q)

private theorem cap_fixed_below (hR : presents (· ≤ 1) true R)
    (P : p∈unboundedRowOne R) {ι : Type*} [LinearOrder ι] {f g : ι→O}
    {t : EpsTerm ι} {i : ι} (tv : t.Valid f)
    (cap : RowOneExactCap R (f i) (t.val f)) (low : f i<p)
    (fixed : ∀ j, f j<p → g j=f j) : t.val g=t.val f := by
  have small : t.val f<p := by
    by_contra! large
    have hit := (cap.2 _ low.le).mpr large
    have next := rowOne_transitive hR le_rfl hit (P _ (large.trans (le_succ _)))
    exact (lt_succ _).not_ge ((cap.2 _ (cap.1.trans (le_succ _))).mp next)
  apply EpsTerm.val_congr_support
  exact fun j hj=>fixed j ((EpsTerm.atom_le_val _ tv hj).trans_lt small)

theorem raise_unbounded_anchor (hR : presents (· ≤ 1) true R)
    (P : p∈unboundedRowOne R) (Q : q∈unboundedRowOne R) (pq : p≤q)
    (F : Finset O) :
    ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω:O)^g i = g i) ∧
      (∀ i, RaisesAt p q i.val.val (g i)) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω : O)^x=x →
        (R 1 x y ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g y))) := by
  have ub : ¬ BddAbove (unboundedRowOne R) := by
    rw [←iv6_all_levels_eq_unbounded hR]
    rintro ⟨x,hx⟩
    obtain ⟨y,xy,hy⟩ := iv6_intersection_unbounded hR le_rfl x
    exact xy.not_ge (hx hy)
  apply signed_epsilon_placement hR F (RaisesAt p q)
  intro ι _ _ f S U t fm fe tv caps unb orig
  let g (i : ι) := if f i<p then f i else if f i=p then q
    else enumOrd (unboundedRowOne R) (q+f i)
  have low (i : ι) (h : f i<p) : g i=f i := if_pos h
  have atp (i : ι) (h : f i=p) : g i=q := by simp [g,h]
  have high (i : ι) (h : p<f i) : g i=enumOrd (unboundedRowOne R) (q+f i) := by
    simp [g,h.not_gt,h.ne']
  have above (i : ι) (h : p<f i) : q<g i := by
    rw [high i h]
    exact (lt_add_of_pos_right _ (zero_le.trans_lt h)).trans_le (le_enumOrd_self ub)
  have gm : StrictMono g := by
    intro i j ij
    have lt := fm ij
    rcases lt_trichotomy (f j) p with h|h|h
    · rwa [low j h,low i (lt.trans h)]
    · rw [atp j h,low i (lt.trans_eq h)]
      exact (lt.trans_eq h).trans_le pq
    rcases lt_trichotomy (f i) p with k|k|k
    · rw [low i k]
      exact (k.le.trans pq).trans_lt (above j h)
    · rw [atp i k]
      exact above j h
    rw [high i k,high j h]
    exact enumOrd_strictMono ub (add_lt_add_right lt _)
  have fresh (i : ι) (pi : p≤f i) : g i∈unboundedRowOne R := by
    rcases pi.eq_or_lt with h|h
    · rwa [atp i h.symm]
    rw [high i h]
    exact enumOrd_mem ub _
  have ge (i : ι) : (ω:O)^g i=g i := by
    rcases lt_or_ge (f i) p with h|h
    · rw [low i h]; exact fe i
    exact unbounded_subset_all_levels hR (fresh i h) 0
  have pos (i : ι) (hi : i∈S∪U) : R 1 (g i) ((t i).val g) := by
    have le : g i≤(t i).val g := le_of_not_gt
      ((EpsTerm.lt_transport fm gm fe ge (tv i hi)
        (show (EpsTerm.eps i).Valid f from trivial)
        (EpsTerm.transfer_valid fm gm fe ge _ (tv i hi))
        (show (EpsTerm.eps i).Valid g from trivial)).not.mp
        (presented_row_le hR le_rfl (orig i hi)).not_gt)
    rcases lt_or_ge (f i) p with lt|big
    · rcases Finset.mem_union.mp hi with h|h
      · rw [cap_fixed_below hR P (tv i hi) (caps i h) lt low,low i lt]
        exact orig i hi
      exact (show g i∈unboundedRowOne R by rw [low i lt]; exact unb i h) _ le
    exact fresh i big _ le
  obtain ⟨k,km,ke,kp,_,fix,up,minimal⟩ := positive_minimal (p:=q) (S∪U) t gm ge pos
  have L (i : ι) (h : f i<p) : k i=f i :=
    (fix i ((low i h).trans_le (h.le.trans pq))).trans (low i h)
  refine ⟨k,km,ke,fun i=>⟨L i,fun h=>(fix i (atp i h).le).trans (atp i h)⟩,kp,?_⟩
  intro i hi
  have si := Finset.mem_union_left U hi
  rcases lt_trichotomy (f i) p with h|h|h
  · rw [cap_fixed_below hR P (tv i si) (caps i hi) h L,L i h]
    exact caps i hi
  · have cap := caps i hi
    have all : f i∈unboundedRowOne R := h.symm ▸ P
    exact ((lt_succ _).not_ge ((cap.2 _ (cap.1.trans (le_succ _))).mp
      (all _ (cap.1.trans (le_succ _))))).elim
  exact selected_exact_of_minimal hR (S∪U) t fm fe tv orig km ke kp minimal
    i si (caps i hi) (up i (above i h))

end LogicUnity.CrossRepo

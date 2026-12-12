import LogicUnity.CrossRepo.ShortList
import LogicUnity.CrossRepo.ShortCaps
import LogicUnity.CrossRepo.ShortTransport
import LogicUnity.CrossRepo.MovingPrefix
import LogicUnity.CrossRepo.TowerEval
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

private theorem bounded_ne_unbounded {a b : O} (c : RowOneExactCap R a b)
    (U : a ∈ unboundedRowOne R) : False :=
  (lt_succ _).not_ge ((c.2 _ (c.1.trans (le_succ _))).mp
    (U _ (c.1.trans (le_succ _))))

/-- Prescribe the entire initial segment of epsilon atoms up to r.
Only the points above r are free to change during minimization. -/
theorem raise_moving_prefix {r : O} {H : O → O} (hR : presents (· ≤ 1) true R)
    (P : p∈unboundedRowOne R) (Q : q∈unboundedRowOne R) (D : MovingPrefix p q r H)
    (F : Finset O) :
    ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω:O)^g i = g i) ∧
      (∀ i, i.val.val ≤ r → g i = H i.val.val) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω : O)^x=x →
        (R 1 x y ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g y))) := by
  have ub : ¬ BddAbove (unboundedRowOne R) := by
    rw [←iv6_all_levels_eq_unbounded hR]
    rintro ⟨x,hx⟩
    obtain ⟨y,xy,hy⟩ := iv6_intersection_unbounded hR le_rfl x
    exact xy.not_ge (hx hy)

  apply signed_epsilon_placement hR F (fun i y => i ≤ r → y = H i)
  intro ι _ _ f S U t fm fe tv caps unb orig
  let g (i : ι) := if f i ≤ r then H (f i)
    else enumOrd (unboundedRowOne R) (H r + f i)
  have pre (i : ι) (h : f i ≤ r) : g i = H (f i) := if_pos h
  have low (i : ι) (h : f i < p) : g i = f i :=
    (pre i (h.le.trans D.le)).trans (D.low _ h)
  have high (i : ι) (h : r < f i) : g i = enumOrd (unboundedRowOne R) (H r + f i) :=
    if_neg h.not_ge
  have below (i : ι) (h : f i ≤ r) : g i ≤ H r := by
    rw [pre i h]
    exact D.mono.monotone (show (⟨f i,fe i⟩ : EpsilonAtom) ≤ ⟨r,D.re⟩ from h)
  have above (i : ι) (h : r < f i) : H r < g i := by
    rw [high i h]
    exact (lt_add_of_pos_right _ (zero_le.trans_lt h)).trans_le (le_enumOrd_self ub)
  have gm : StrictMono g := by
    intro i j ij
    have lt := fm ij
    rcases le_or_gt (f j) r with h|h
    · rw [pre j h,pre i (lt.le.trans h)]
      exact D.mono (show (⟨f i,fe i⟩ : EpsilonAtom) < ⟨f j,fe j⟩ from lt)
    rcases le_or_gt (f i) r with k|k
    · exact (below i k).trans_lt (above j h)
    rw [high i k,high j h]
    exact enumOrd_strictMono ub (add_lt_add_right lt _)
  have fresh (i : ι) (h : r < f i) : g i ∈ unboundedRowOne R := by
    rw [high i h]
    exact enumOrd_mem ub _
  have ge (i : ι) : (ω:O)^g i=g i := by
    rcases le_or_gt (f i) r with h|h
    · rw [pre i h]; exact D.eps ⟨f i,fe i⟩
    exact unbounded_subset_all_levels hR (fresh i h) 0
  have middle {k : ι → O} (fixed : ∀ j, f j ≤ r → k j = H (f j))
      (i : ι) (si : i∈S) (pi : p < f i) (ir : f i ≤ r) :
      RowOneExactCap R (k i) ((t i).val k) := by
    obtain ⟨l,li,C,dst⟩ := D.exact_caps hR (fe i) pi ir
    have A := caps i si
    have eq : f i+f i+l = (t i).val f := le_antisymm
      ((A.2 _ C.1).mp ((C.2 _ C.1).mpr le_rfl))
      ((C.2 _ A.1).mp ((A.2 _ A.1).mpr le_rfl))
    have vf := tv i (Finset.mem_union_left U si)
    have small (j : ι) (hj : j ∈ (t i).support) : f j ≤ r := by
      by_contra! large
      have Pj : IsPrincipal (·+·) (f j) := (fe j) ▸ isPrincipal_add_omega0_opow _
      have ij := ir.trans_lt large
      exact (Pj (Pj ij ij) (li.trans_lt ij)).not_ge
        ((EpsTerm.atom_le_val _ vf hj).trans_eq eq.symm)
    have atom : liftEps (atomMap H) (f i) = H (f i) :=
      liftEps_atom _ ⟨f i,fe i⟩
    rw [liftEps_eval D.mono D.eps fm fe vf fixed small,←eq,
      liftEps_add D.mono D.eps,liftEps_add D.mono D.eps,atom,fixed i ir]
    exact dst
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

    rcases lt_or_ge r (f i) with h|h
    · exact fresh i h _ le
    rcases big.eq_or_lt with eq|pi
    · rw [pre i h,←eq,D.atp] at le ⊢
      exact Q _ le
    rcases Finset.mem_union.mp hi with si|ui
    · exact ((middle pre i si pi h).2 _ le).mpr le_rfl
    obtain ⟨_,_,C,_⟩ := D.exact_caps hR (fe i) pi h
    exact (bounded_ne_unbounded C (unb i ui)).elim
  obtain ⟨k,km,ke,kp,_,fix,up,minimal⟩ := positive_minimal (p:=H r) (S∪U) t gm ge pos
  have K (i : ι) (h : f i ≤ r) : k i = H (f i) :=
    (fix i (below i h)).trans (pre i h)
  have L (i : ι) (h : f i < p) : k i = f i :=
    (K i (h.le.trans D.le)).trans (D.low _ h)
  refine ⟨k,km,ke,K,kp,?_⟩
  intro i hi
  have si := Finset.mem_union_left U hi
  rcases lt_trichotomy (f i) p with h|h|h
  · rw [cap_fixed_below hR P (tv i si) (caps i hi) h L,L i h]
    exact caps i hi
  · exact (bounded_ne_unbounded (caps i hi) (h.symm ▸ P)).elim
  rcases le_or_gt (f i) r with ir|ir
  · exact middle K i hi h ir
  exact selected_exact_of_minimal hR (S∪U) t fm fe tv orig km ke kp minimal
    i si (caps i hi) (up i (above i ir))

theorem raise_short_prefix {r : O} {H : O → O} (hR : presents (· ≤ 1) true R)
    (P : p∈unboundedRowOne R) (Q : q∈unboundedRowOne R) (_pq : p≤q) (D : ShortShift p q r H)
    (F : Finset O) :
    ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω:O)^g i = g i) ∧
      (∀ i, i.val.val ≤ r → g i = H i.val.val) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω : O)^x=x →
        (R 1 x y ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g y))) := by
  let G (i : O) := if i ≤ r then H i else ε_ (H r+i)
  have pre (i : O) (h : i ≤ r) : G i = H i := if_pos h
  have L (i : O) (ip : i<p) : G i=i := (pre i (ip.le.trans D.le)).trans (D.low _ ip)
  have M : MovingPrefix p q r G := by
    refine ⟨D.le,D.re,L,(pre p D.le).trans D.atp,?_,?_,?_⟩
    · intro i j ij
      change G i.val < G j.val
      change i.val < j.val at ij
      rcases le_or_gt j.val r with jr|jr
      · rw [pre _ jr,pre _ (ij.le.trans jr)]
        exact D.mono ⟨i.property,ij.le.trans jr⟩ ⟨j.property,jr⟩ ij
      rw [show G j.val = ε_ (H r+j.val) from if_neg jr.not_ge]
      rcases le_or_gt i.val r with ir|ir
      · rw [pre _ ir]
        exact (D.mono.monotoneOn ⟨i.property,ir⟩ ⟨D.re,le_rfl⟩ ir).trans_lt
          ((lt_add_of_pos_right _ (epsilon_pos j.property)).trans_le (right_le_veblen 1 _))
      rw [show G i.val = ε_ (H r+i.val) from if_neg ir.not_ge]
      exact (isNormal_veblen 1).strictMono (add_lt_add_right ij _)
    · intro i
      unfold atomMap G
      split
      · exact D.eps _ i.property ‹_›
      · exact omega0_opow_epsilon _
    intro i ie pi ir
    obtain ⟨l,lp,src,dst⟩ := D.pairs _ ie pi ir
    have fix : liftEps (atomMap G) l=l := by
      refine (EpsTerm.val_congr_support _ ?_).trans (EpsTerm.val_code l)
      intro j hj
      have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hj
      rw [EpsTerm.val_code] at le
      exact L _ (le.trans_lt lp)
    exact Or.inl ⟨l,lp.trans pi,src,by rw [fix,pre _ ir]; exact dst⟩
  obtain ⟨E,g,gm,ge,K,B,V⟩ := raise_moving_prefix hR P Q M F
  exact ⟨E,g,gm,ge,fun i hi => (K i hi).trans (pre _ hi),B,V⟩

theorem raise_unbounded_anchor (hR : presents (· ≤ 1) true R)
    (P : p∈unboundedRowOne R) (Q : q∈unboundedRowOne R) (pq : p≤q)
    (F : Finset O) :
    ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω:O)^g i = g i) ∧
      (∀ i, RaisesAt p q i.val.val (g i)) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω : O)^x=x →
        (R 1 x y ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g y))) := by

  let H := fun i => if i < p then i else q
  have D : ShortShift p q p H := by
    refine ⟨le_rfl,unbounded_subset_all_levels hR P 0,fun _ l => if_pos l,
      if_neg (lt_irrefl _),?_,?_,fun _ _ l h => (l.not_ge h).elim⟩
    · intro i _ j hj lt
      have ip := lt.trans_le hj.2
      simp only [H,if_pos ip]
      split
      · exact lt
      · exact ip.trans_le pq
    · intro i e _
      unfold H
      split
      · exact e
      · exact unbounded_subset_all_levels hR Q 0
  obtain ⟨E,g,gm,ge,K,B,V⟩ := raise_short_prefix hR P Q pq D F
  refine ⟨E,g,gm,ge,fun i => ⟨fun l => (K i l.le).trans (D.low _ l),?_⟩,B,V⟩
  intro e
  rw [K i e.le,e,D.atp]

end LogicUnity.CrossRepo

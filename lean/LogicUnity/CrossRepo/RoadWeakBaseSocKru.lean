import LogicUnity.CrossRepo.RoadWeakBaseKruTree

/-!
# WEAK BASE: Kruskal's theorem with labels, for the printed embedding and for the one of the remark

`Kem Q 0` is the printed embedding of trees with labels: a tree without subtrees goes by its root only to a tree without subtrees. `Kem Q e`, e ≠ 0, drops this clause. `KTl.remark` (`RoadWeakBaseKruTree`) goes from the printed relation to the weaker one.
* **`ktl_iff : KTl 𝔐 e n ↔ KTl 𝔐 0 n`**, in every model of RCA₀, for all numbers e, n of the model.
The proof puts into each label a mark that says whether the node has subtrees. Marked labels are compared by the old label and by equality of the mark; this is again wqo (`wqo_mk`: one of the two marks occurs infinitely often), and an embedding
of the marked trees in the weaker sense is an embedding of the trees in the printed sense (`fe_mk`).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
namespace Kru
open RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false

/-- The labels with a mark 0 or 1. -/
def MkD (D : Set 𝔐.N) : Set 𝔐.N := {x | x = pair (fst x) (snd x) ∧ fst x ∈ D ∧ snd x ≤ 1}
/-- The old labels are compared, and the marks are equal. -/
def MkL (L : Set 𝔐.N) : Set 𝔐.N := {p | pair (fst (fst p)) (fst (snd p)) ∈ L ∧ snd (fst p) = snd (snd p)}
theorem mkL {L : Set 𝔐.N} {x y : 𝔐.N} : Less (MkL L) x y ↔ Less L (fst x) (fst y) ∧ snd x = snd y := by
  unfold Less MkL; simp only [Set.mem_setOf_eq, fst_pair, snd_pair]
/-- The quasi-order of marked labels. -/
def MkQ (Q : QO 𝔐) : QO 𝔐 where
  D := MkD Q.D
  L := MkL Q.L
  memD := by have := Q.memD; exact set0 (by rdd)
  memL := by have := Q.memL; exact set0 (by rdd)
  refl x h := mkL.mpr ⟨Q.refl _ h.2.1, rfl⟩
  trans x y z hx hy hz h k := mkL.mpr ⟨Q.trans _ _ _ hx.2.1 hy.2.1 hz.2.1 (mkL.mp h).1 (mkL.mp k).1, (mkL.mp h).2.trans (mkL.mp k).2⟩

/-- **Marked labels are wqo if the labels are.** -/
theorem wqo_mk {Q : QO 𝔐} (w : Wqo Q) : Wqo (MkQ Q) := by
  intro G g d
  have hg : Fn fun v : Fin 1 → 𝔐.N => g.val (v 0) := ⟨(IsFun.graph g (.var 1) (.var 0)).of_iff fun _ => eq_comm⟩
  -- a subsequence along which the mark is constant is enough
  have key (h : 𝔐.N → 𝔐.N) (hh : Fn fun v : Fin 1 → 𝔐.N => h (v 0)) (mo : ∀ i j, i < j → h i < h j) (c : ∀ i j, snd (g.val (h i)) = snd (g.val (h j))) : ∃ i j, i < j ∧ Less (MkQ Q).L (g.val i) (g.val j) := by
    have f : IsFun (relSet fun x y : 𝔐.N => y = fst (g.val (h x))) := ⟨relSet_mem (by rdd [hg.app1, hh.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
    have e (x : 𝔐.N) : f.val x = fst (g.val (h x)) := mem_relSet (R := fun x y => y = fst (g.val (h x))).mp (f.pair_val x)
    obtain ⟨i, j, l, k⟩ := w _ f fun n => by rw [e]; exact (d _).2.1
    rw [e, e] at k
    exact ⟨h i, h j, mo _ _ l, mkL.mpr ⟨k, c i j⟩⟩
  by_cases A : ∃ N, ∀ n, N ≤ n → snd (g.val n) = 0
  · obtain ⟨N, A⟩ := A
    exact key (fun n => N + n) (by rdd) (fun i j l => add_lt_add_right l N) fun i j => by rw [A _ le_self_add, A _ le_self_add]
  · have B (N : 𝔐.N) : ∃ n, N ≤ n ∧ snd (g.val n) = 1 := by
      by_contra c
      refine A ⟨N, fun n h => ?_⟩
      rcases zero_or_succ (snd (g.val n)) with e | ⟨m, e⟩
      · exact e
      · have l := (d n).2.2
        have : m = 0 := by
          by_contra m0
          rw [e] at l
          exact absurd ((lt_succ_self m).trans_le l) fun q => m0 (le_antisymm ((lt_succ_le _ _).mp (by rwa [_root_.zero_add])) _root_.zero_le)
        exact absurd ⟨n, h, by rw [e, this, _root_.zero_add]⟩ c
    obtain ⟨a, -, ha⟩ := B 0
    obtain ⟨H, h', -, hs⟩ := rec_ex (R := fun _ y y' => y < y' ∧ snd (g.val y') = 1) (by rdd [hg.app1]) (P := fun y => y = y) (by rdd) (a := a) rfl fun _ y _ => by
      obtain ⟨n, p, q⟩ := B (y + 1); exact ⟨n, rfl, (succ_le _ _).mp p, q⟩
    obtain ⟨h, hh, hs⟩ : ∃ h : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => h (v 0)) ∧ ∀ n, h n < h (n + 1) ∧ snd (g.val (h (n + 1))) = 1 := ⟨fun x => h'.val x, ⟨(IsFun.graph h' (.var 1) (.var 0)).of_iff fun _ => eq_comm⟩, fun n => (hs n).2⟩
    refine key (fun n => h (n + 1)) (by rdd [hh.app1]) (fun i j l => ?_) fun i j => by rw [(hs i).2, (hs j).2]
    have st : ∀ j i, i < j → h i < h j := by
      refine fun j => induction (fun j => ∀ i, i < j → h i < h j) (Sig0.sig1 (by rdd [hh.app1])) (fun i q => absurd q (not_lt_zero _)) (fun j ih i q => ?_) j
      rcases ((lt_succ_le _ _).mp q).lt_or_eq with q | rfl
      · exact (ih i q).trans (hs j).1
      · exact (hs i).1
    exact st _ _ (add_lt_add_left l 1)

/-! ### Marking the nodes -/

open Classical in
theorem mk_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else cons (cons (pair (hd (hd x)) (if tl (hd x) = 0 then 0 else 1)) (F (tl (hd x)))) (F (tl x)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else cons (cons (pair (hd (hd x)) (if tl (hd x) = 0 then 0 else 1)) (ent s (tl (hd x)))) (ent s (tl x))) (by tdd)
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  split_ifs with x0 c
  · rfl
  · rw [val _ ((tl_le _).trans_lt (hd_lt x0)), val _ (tl_lt x0)]
  · rw [val _ ((tl_le _).trans_lt (hd_lt x0)), val _ (tl_lt x0)]
/-- The list of trees x with a mark at each node: 0 without subtrees, 1 with subtrees. -/
noncomputable def mk (x : 𝔐.N) : 𝔐.N := mk_ex.choose x
theorem fn_mk : Fn fun v : Fin 1 → 𝔐.N => mk (v 0) := mk_ex.choose_spec.1
@[simp] theorem mk_nil : mk (0 : 𝔐.N) = 0 := (mk_ex.choose_spec.2 0).trans (if_pos rfl)
open Classical in
theorem mk_ne {x : 𝔐.N} (h : x ≠ 0) : mk x = cons (cons (pair (hd (hd x)) (if tl (hd x) = 0 then 0 else 1)) (mk (tl (hd x)))) (mk (tl x)) := (mk_ex.choose_spec.2 x).trans (if_neg h)
theorem mk_zero {x : 𝔐.N} : mk x = 0 ↔ x = 0 := ⟨fun h => by_contra fun c => cons_ne _ _ ((mk_ne c).symm.trans h), fun h => by rw [h, mk_nil]⟩
theorem leng_mk (x : 𝔐.N) : leng (mk x) = leng x := by
  refine strong1 (R := fun x => leng (mk x) = leng x) (by rdd [fn_leng.app1, fn_mk.app1]) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, mk_nil]
  · rw [mk_ne x0, leng_cons, ih _ (tl_lt x0), leng_ne x0]
/-- Marked trees have the same branching. -/
theorem fo_mk {Q : QO 𝔐} {n : 𝔐.N} (x : 𝔐.N) : Fo Q.D n x → Fo (MkQ Q).D n (mk x) := by
  refine strong1 (R := fun x => Fo Q.D n x → Fo (MkQ Q).D n (mk x)) (by rdd [(sig_fo Q.memD).ap1, (sig_fo (MkQ Q).memD).ap1, fn_mk.app1]) (fun x ih h => ?_) x
  by_cases x0 : x = 0
  · rw [x0, mk_nil]; exact fo_nil (MkQ Q).memD
  obtain ⟨-, a, l, b, c⟩ := ((fo_iff' Q.memD).mp h).resolve_left x0
  rw [mk_ne x0, fo_cons (MkQ Q).memD, kt_cons, leng_mk]
  refine ⟨⟨⟨by rw [fst_pair, snd_pair], by rwa [fst_pair], ?_⟩, l, ih _ ((tl_le _).trans_lt (hd_lt x0)) b⟩, ih _ (tl_lt x0) c⟩
  rw [snd_pair]; split_ifs
  · exact _root_.zero_le
  · exact le_rfl

/-- **An embedding of the marked trees in the weaker sense is an embedding in the printed sense.** -/
theorem fe_mk {Q : QO 𝔐} {e : 𝔐.N} (x y : 𝔐.N) : Fe (MkQ Q) e (mk x) (mk y) → Fe Q 0 x y := by
  refine sum2 (R := fun x y => Fe (MkQ Q) e (mk x) (mk y) → Fe Q 0 x y) (by rdd [sig_fe.ap2, fn_mk.app1]) (fun x y ih h => ?_) x y
  by_cases x0 : x = 0
  · rw [x0]; exact fe_nil
  by_cases y0 : y = 0
  · rw [y0, mk_nil] at h; exact absurd (mk_zero.mp (fe_zero.mp h)) x0
  have hy : tl (hd y) < y := (tl_le _).trans_lt (hd_lt y0)
  have a0 : mk x ≠ 0 := fun h => x0 (mk_zero.mp h)
  have b0 : mk y ≠ 0 := fun h => y0 (mk_zero.mp h)
  have one : cons (hd (mk x)) 0 = mk (cons (hd x) 0) := by rw [mk_ne (cons_ne _ _), mk_ne x0]; simp only [hd_cons, tl_cons, mk_nil]
  rw [fe_ne a0 b0, Kem, one, show tl (mk y) = mk (tl y) by rw [mk_ne y0, tl_cons], show tl (mk x) = mk (tl x) by rw [mk_ne x0, tl_cons],
    show tl (hd (mk y)) = mk (tl (hd y)) by rw [mk_ne y0, hd_cons, tl_cons], show tl (hd (mk x)) = mk (tl (hd x)) by rw [mk_ne x0, hd_cons, tl_cons]] at h
  rw [fe_ne x0 y0]
  refine h.imp (ih _ _ (add_lt_add_right (tl_lt y0) x)) fun ⟨h, k⟩ => ⟨?_, ih _ _ (add_lt_add (tl_lt x0) (tl_lt y0)) k⟩
  refine Or.imp (ih _ _ (add_lt_add_of_le_of_lt (one_le x0) hy)) (fun ⟨a, _, c⟩ => ?_) h
  have a := mkL.mp a
  rw [mk_ne x0, mk_ne y0] at a
  simp only [hd_cons, fst_pair, snd_pair] at a
  refine ⟨a.1, fun z => .inl ?_, ih _ _ (add_lt_add ((tl_le _).trans_lt (hd_lt x0)) hy) c⟩
  by_contra q
  have := a.2
  rw [if_pos z, if_neg q] at this
  exact succ_ne_zero (0 : 𝔐.N) (by rw [_root_.zero_add]; exact this.symm)

/-- **The two forms of Kruskal's theorem with labels are equivalent**, in every model of RCA₀, for each bound n of the branching: with the printed embedding, and with the one of the remark (e ≠ 0). -/
theorem ktl_iff (e n : 𝔐.N) : KTl 𝔐 e n ↔ KTl 𝔐 0 n := by
  refine ⟨fun H Q w G g d => ?_, fun h => h.remark e⟩
  have hg : Fn fun v : Fin 1 → 𝔐.N => g.val (v 0) := ⟨(IsFun.graph g (.var 1) (.var 0)).of_iff fun _ => eq_comm⟩
  have f : IsFun (relSet fun x y : 𝔐.N => y = hd (mk (cons (g.val x) 0))) := ⟨relSet_mem (by rdd [hg.app1, fn_mk.app1, Fn.hd]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have v (x : 𝔐.N) : f.val x = hd (mk (cons (g.val x) 0)) := mem_relSet (R := fun x y => y = hd (mk (cons (g.val x) 0))).mp (f.pair_val x)
  have r (t : 𝔐.N) : mk (cons t 0) = cons (hd (mk (cons t 0))) 0 := by rw [mk_ne (cons_ne _ _)]; simp only [hd_cons, tl_cons, mk_nil]
  obtain ⟨i, j, l, k⟩ := H (MkQ Q) (wqo_mk w) _ f fun m => by
    have := fo_mk _ ((fo_cons Q.memD).mpr ⟨d m, fo_nil Q.memD⟩)
    rw [r, fo_cons (MkQ Q).memD] at this
    rw [v]; exact this.1
  rw [v, v] at k
  have := fe_mk (Q := Q) (e := e) (cons (g.val i) 0) (cons (g.val j) 0) (by rw [r, r (g.val j)]; exact fe_cons.mpr (.inr ⟨k, fe_nil⟩))
  refine ⟨i, j, l, ?_⟩
  rcases fe_cons.mp this with h | h
  · exact absurd (fe_zero.mp h) (cons_ne _ _)
  · exact h.1

end Kru
end LogicUnity.CrossRepo.WeakBase

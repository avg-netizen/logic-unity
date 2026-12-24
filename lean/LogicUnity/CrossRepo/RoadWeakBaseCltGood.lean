import LogicUnity.CrossRepo.RoadWeakBaseCltTrue
import LogicUnity.CrossRepo.RoadWeakBaseCltOrd

/-!
# WEAK BASE: good orders, no least element, and the rest of the agreement on ℕ

In every model of RCA₀:

* `GoodO D L`: for each m, if the order has an increasing m-tuple, it has a least one. **`good_iff_least`**: these are exactly the linear orders along which every pattern with a copy has a least copy.
* **`no_least_all`**: along ω there are a pattern and two copies of it, each smaller than the other at some place. So a set of copies need not have a least element.

For the model ℕ: `wo_true` (well-orders), `good_true` (good orders), `keeps_true` (the maps that keep copies).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Good orders**: first m elements for each m for which there are m elements. -/
def GoodO (D' L : Set 𝔐.N) : Prop := ∀ m a, Tup D' L m a → ∃ e, LeastTup D' L m e

theorem WO.good {D' L : Set 𝔐.N} (w : WO D' L) : GoodO D' L := fun _ _ h => first_tuple w h

/-- Along a good order every pattern with a copy has a least copy. -/
theorem least_of_good {D' L : Set 𝔐.N} (l : Lin D' L) (G : GoodO D' L) {D c₀ : 𝔐.N} (A : AxD D) (h₀ : CopD D' L D c₀) : ∃ d, LeaD D' L D d := by
  obtain ⟨c, hc⟩ := can_ex A
  have hP := copD_closed nlt_lin A hc.1
  -- the number of seeds
  obtain ⟨m', hm, lm⟩ := sig_least (P := fun m' => ∀ p, p < fst D → ∀ s, s < c + 1 → SeedAt s (ent c p) → s < m') (Sig0.sig1 (by bdd [Fn0.seedAt, Fn0.ent])) (a := c + 1) fun p _ s h _ => h
  have hm' (p s : 𝔐.N) (hp : p < fst D) (h : SeedAt s (ent c p)) : s < m' := hm p hp s (h.lt.trans_le (add_le_add_left (ent_le _ _) 1)) h
  have pl (s : 𝔐.N) (hs : s < m') : ∃ p, p < fst D ∧ SeedAt s (ent c p) := by
    by_contra no
    refine lm s hs fun p hp t _ ht => not_le.mp fun st => ?_
    rcases st.eq_or_lt with rfl | st
    · exact no ⟨p, hp, ht⟩
    · exact no (hc.2.1 p hp t ht.lt ht s st)
  have o := names_lin (nlt_lin (𝔐 := 𝔐))
  have sd {c' : 𝔐.N} (hc' : CopD D' L D c') (p : 𝔐.N) (hp : p < fst D) : (∃ s, SeedAt s (ent c p)) ↔ ∃ s, SeedAt s (ent c' p) := by
    constructor
    · rintro ⟨s, h⟩; obtain ⟨x, -, h'⟩ := hc'.seed l hp (hc.1.sdp hp h (A.2.one p hp)) (A.2.one p hp); exact ⟨x, h'⟩
    · rintro ⟨s, h⟩; obtain ⟨x, -, h'⟩ := hc.1.seed nlt_lin hp (hc'.sdp hp h (A.2.one p hp)) (A.2.one p hp); exact ⟨x, h'⟩
  obtain ⟨a, a1, a2, a3⟩ := exists_seq (R := fun s x => ∃ p, p < fst D ∧ (SeedAt s (ent c p) ∧ SeedAt x (ent c₀ p))) (by bdd [Fn0.seedAt, Fn0.ent]) m' fun s hs => by
    obtain ⟨p, hp, h⟩ := pl s hs
    obtain ⟨x, hx⟩ := (sd h₀ p hp).mp ⟨s, h⟩
    exact ⟨x, p, hp, h, hx⟩
  have ha : Tup D' L m' a := by
    refine ⟨a1, a2, fun i hi => ?_, fun i hi j hj => ?_⟩
    · obtain ⟨p, hp, h, k⟩ := a3 i hi
      obtain ⟨x, hx, k'⟩ := h₀.seed l hp (hc.1.sdp hp h (A.2.one p hp)) (A.2.one p hp)
      exact k.uniq k' ▸ hx
    · obtain ⟨p, hp, h, k⟩ := a3 i hi
      obtain ⟨q, hq, h', k'⟩ := a3 j (hj.trans hi)
      exact (seedAt_lt k' k).mp (h₀.1.inc p hp q ((hc.1.1.lt_iff o hq hp).mp ((seedAt_lt h' h).mpr (nlt.mpr hj))))
  obtain ⟨e, he⟩ := G m' a ha
  obtain ⟨z, h1, h2⟩ := ren_copy nlt_lin l hP (S := EnR e m') (M := fun i j => i = j) (by unfold EnR; bdd [Fn0.ent]) (by bdd) (enR_PI l he.1) eq_PI eq_MC
    (fun p s hp hs => ⟨_, hm' p s (hc.1.1.len ▸ hp) hs, rfl⟩) (fun s x h => h.2 ▸ he.1.dom s h.1) fun p j _ _ => ⟨j, rfl⟩
  have hz := (copD_iff hc.1).mpr h1
  rw [hc.1.1.len] at h2
  refine ⟨z, hz, fun c' hc' p hp => ?_⟩
  refine ren_le ?_ ?_ (h2 p hp) (copy_ren nlt_lin l hP ((copD_iff hc.1).mp hc') p (hc.1.1.len.symm ▸ hp))
  · rintro s u v ⟨a, rfl⟩ ⟨q, hq, b, b'⟩
    exact low_seed l hc.1.1 hc'.1 (sd hc') hc.2 he (hc.1.1.len ▸ hq) b b' a
  · rintro j u v rfl ⟨q, hq, b, b'⟩
    exact low_mark l A hc hc' j q (hc.1.1.len ▸ hq) b v b'.lt b'

/-- **The good orders are exactly the linear orders along which every pattern with a copy has a least copy.** -/
theorem good_iff_least {D' L : Set 𝔐.N} (l : Lin D' L) : (∀ D, AxD D → (∃ c, CopD D' L D c) → ∃ d, LeaD D' L D d) ↔ GoodO D' L := by
  refine ⟨fun H m a ha => ?_, fun G D A ⟨c, hc⟩ => least_of_good l G A hc⟩
  have l₀ := nlt_lin (𝔐 := 𝔐)
  obtain ⟨i, hi, -⟩ := id_first m
  obtain ⟨y, hy⟩ := flat_ex m i
  obtain ⟨D, ⟨A, hD⟩, -⟩ := ax_of_closed l₀ (flat_pat hi.1 hy)
  obtain ⟨c, hc⟩ := flat_ex m a
  obtain ⟨d, p1, p2⟩ := H D A ⟨c, (copD_iff hD).mpr (flat_cop l₀ l hi.1 ha hy hc)⟩
  obtain ⟨e, he, fe⟩ := cop_flat l₀ l hi.1 hy ((copD_iff hD).mp p1)
  refine ⟨e, he, fun e' he' i' hi' lt => ?_⟩
  obtain ⟨c', hc'⟩ := flat_ex m e'
  have ln : fst D = m + 1 + 1 := hD.1.len.symm.trans hy.2.1
  exact p2 c' ((copD_iff hD).mpr (flat_cop l₀ l hi.1 he' hy hc')) (i' + 1 + 1) (ln ▸ add_lt_add_left (add_lt_add_left hi' 1) 1) ((seedAt_lt (hc'.seed hi') (fe.seed hi')).mpr lt)

/-! ### No least element -/

theorem two_ex {a b : 𝔐.N} (h : a < b) : ∃ e, Tup Set.univ (NLt 𝔐) (1 + 1) e ∧ ent e 0 = a ∧ ent e 1 = b := by
  obtain ⟨e, e1, e2, e3⟩ := exists_seq (R := fun i x => (i = 0 ∧ x = a) ∨ (i = 1 ∧ x = b)) (by bdd) (1 + 1) fun i hi => by
    rcases (lt_succ _ _).mp hi with q | rfl
    · exact ⟨a, .inl ⟨lt_one q, rfl⟩⟩
    · exact ⟨b, .inr ⟨rfl, rfl⟩⟩
  have z : ent e 0 = a := ((e3 0 (zero_lt_one'.trans (lt_succ_self _))).resolve_right fun q => zero_lt_one'.ne q.1).2
  have o : ent e 1 = b := ((e3 1 (lt_succ_self _)).resolve_left fun q => zero_lt_one'.ne' q.1).2
  refine ⟨e, ⟨e1, e2, fun _ _ => trivial, fun i hi j hj => ?_⟩, z, o⟩
  rcases (lt_succ _ _).mp hi with q | rfl
  · obtain rfl := lt_one q; exact absurd hj (not_lt_zero j)
  · obtain rfl := lt_one hj; rw [z, o]; exact nlt.mpr h

/-- **A set of copies need not have a least element**, already along ω, in every model of RCA₀. -/
theorem no_least_all : ∃ D c c' : 𝔐.N, AxD D ∧ CopD Set.univ (NLt 𝔐) D c ∧ CopD Set.univ (NLt 𝔐) D c' ∧ (∃ p, p < fst D ∧ Less (NmL (NLt 𝔐)) (ent c p) (ent c' p)) ∧ ∃ p, p < fst D ∧ Less (NmL (NLt 𝔐)) (ent c' p) (ent c p) := by
  have l := nlt_lin (𝔐 := 𝔐)
  obtain ⟨e, he, e0, e1⟩ := two_ex (𝔐 := 𝔐) (a := 0) (b := 1 + 1 + 1) (zero_lt_one'.trans ((lt_succ_self _).trans (lt_succ_self _)))
  obtain ⟨f, hf, f0, f1⟩ := two_ex (𝔐 := 𝔐) (a := 1) (b := 1 + 1) (lt_succ_self _)
  obtain ⟨c, hc⟩ := flat_ex (1 + 1) e
  obtain ⟨d, hd⟩ := flat_ex (1 + 1) f
  obtain ⟨D, ⟨A, hD⟩, -⟩ := ax_of_closed l (flat_pat he hc)
  have ln : fst D = 1 + 1 + 1 + 1 := hD.1.len.symm.trans hc.2.1
  have i0 : (0 : 𝔐.N) < 1 + 1 := zero_lt_one'.trans (lt_succ_self _)
  have i1 : (1 : 𝔐.N) < 1 + 1 := lt_succ_self _
  refine ⟨D, c, d, A, hD, (copD_iff hD).mpr (flat_cop l l he hf hc hd), ⟨0 + 1 + 1, ?_, ?_⟩, ⟨1 + 1 + 1, ?_, ?_⟩⟩
  · rw [ln]; exact add_lt_add_left (add_lt_add_left i0 1) 1
  · refine (seedAt_lt (hc.seed i0) (hd.seed i0)).mpr (nlt.mpr ?_)
    rw [e0, f0]; exact zero_lt_one'
  · rw [ln]; exact add_lt_add_left (add_lt_add_left i1 1) 1
  · refine (seedAt_lt (hd.seed i1) (hc.seed i1)).mpr (nlt.mpr ?_)
    rw [e1, f1]; exact lt_succ_self _

end LogicUnity.CrossRepo.WeakBase

/-! ### The model ℕ -/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase
open LogicUnity.CrossRepo.MainMeasOt (Nor)
open LogicUnity.CrossRepo.MainMeasStr (CopN)
open LogicUnity.CrossRepo.MainBench (Ax)

set_option autoImplicit false

/-- **Well-orders of the model ℕ are well-orders.** -/
theorem wo_true {X : Type} [LinearOrder X] {c : X → ℕ} {D L : Set ℕ} (C : Cod X c D L) : WO (𝔐 := standard) D L ↔ WellFoundedLT X := by
  constructor
  · intro w
    by_contra no
    have : ¬ WellFounded ((· < ·) : X → X → Prop) := fun h => no ⟨h⟩
    rw [RelEmbedding.wellFounded_iff_isEmpty, not_isEmpty_iff] at this
    obtain ⟨x⟩ := this
    have m : ∀ n k, RCA0.pair (𝔐 := standard) n k ∈ relSet (𝔐 := standard) (fun n k : ℕ => c (x n) = k) ↔ c (x n) = k := fun n k => mem_relSet (𝔐 := standard)
    have f : IsFun (𝔐 := standard) (relSet (𝔐 := standard) fun n k : ℕ => c (x n) = k) := ⟨Set.mem_univ _, fun n => ⟨c (x n), (m _ _).mpr rfl⟩, fun n y z h k => ((m _ _).mp h).symm.trans ((m _ _).mp k)⟩
    have v (n : ℕ) : f.val n = c (x n) := f.val_eq.mpr ((m _ _).mpr rfl)
    have s (n : ℕ) : Lt L (f.val (show ℕ from n + 1)) (f.val n) := by
      rw [v n, v (n + 1)]
      exact (C.lt _ _).mpr (x.map_rel_iff.mpr (Nat.lt_succ_self n))
    exact w.nd ⟨_, f, fun n => (C.dom _).mpr ⟨x n, (v n).symm⟩, s⟩
  · intro w
    refine { toLin := C.lin, nd := ?_ }
    rintro ⟨F, f, hd, hl⟩
    choose x hx using fun n : ℕ => (C.dom _).mp (hd n)
    have d (n : ℕ) : x (n + 1) < x n := (C.lt _ _).mp (by rw [hx, hx]; exact hl n)
    exact (RelEmbedding.wellFounded_iff_isEmpty.mp w.wf).false (RelEmbedding.natGT x d)

/-- **Good orders are the good orders.** -/
theorem good_true {X : Type} [LinearOrder X] {c : X → ℕ} {D L : Set ℕ} (C : Cod X c D L) (inj : Function.Injective c) : GoodO (𝔐 := standard) D L ↔ MainMeasStr.Good X := by
  rw [← good_iff_least (𝔐 := standard) C.lin, ← MainMeasStr.least_nor]
  constructor
  · rintro H P AP ⟨x, hx⟩
    obtain ⟨E, ⟨A, e⟩, -⟩ := dp_ax AP
    obtain ⟨s, hs⟩ := tp_ex c x
    obtain ⟨t, ht⟩ := H E A ⟨s, (copD_true C inj e hs).mpr hx⟩
    obtain ⟨y, hy⟩ := C.tup_ex inj (n := P.1) (show Tup (𝔐 := standard) _ _ P.1 t from e.1 ▸ ht.1.1)
    exact ⟨y, (leaD_true C inj e hy).mp ht⟩
  · rintro H E A ⟨s, hs⟩
    obtain ⟨P, ⟨AP, e⟩, -⟩ := ax_dp A
    obtain ⟨x, hx⟩ := C.tup_ex inj (n := P.1) (show Tup (𝔐 := standard) _ _ P.1 s from e.1 ▸ hs.1)
    obtain ⟨y, hy⟩ := H P AP ⟨x, (copD_true C inj e hx).mp hs⟩
    obtain ⟨t, ht⟩ := tp_ex c y
    exact ⟨t, (leaD_true C inj e ht).mpr hy⟩

/-- **The maps that keep copies are the same ones.** -/
theorem keeps_true {X Y : Type} [LinearOrder X] [LinearOrder Y] {c : X → ℕ} {d : Y → ℕ} {D₁ L₁ D₂ L₂ G : Set ℕ} (C : Cod X c D₁ L₁) (E : Cod Y d D₂ L₂) (inj : Function.Injective c) (jnj : Function.Injective d)
    (g : IsFun (𝔐 := standard) G) {g' : Nor X → Nor Y} (h : ∀ (u : ℕ) (M : Nor X), Nc c u M → Nc d (g.val u) (g' M)) :
    KeepsD (𝔐 := standard) D₁ L₁ D₂ L₂ g ↔ ∀ P, Ax P → ∀ x : Fin P.1 → Nor X, CopN P x → CopN P (g' ∘ x) := by
  constructor
  · intro K P AP x hx
    obtain ⟨D, ⟨A, e⟩, -⟩ := dp_ax AP
    obtain ⟨s, hs⟩ := tp_ex c x
    obtain ⟨t, ht, q⟩ := K D s A ((copD_true C inj e hs).mpr hx)
    have T : Tp d t (g' ∘ x) := ⟨ht.1.seq, ht.1.len.trans e.1, fun i => by
      have := q i.1 (show _ < fst (𝔐 := standard) D from (show fst (𝔐 := standard) D = P.1 from e.1).symm ▸ i.2)
      rw [show en t i.1 = g.val (en s i.1) from this]; exact h _ _ (hs.2.2 i)⟩
    exact (copD_true E jnj e T).mp ht
  · intro K D s A hs
    obtain ⟨P, ⟨AP, e⟩, -⟩ := ax_dp A
    have e1 : fst (𝔐 := standard) D = P.1 := e.1
    obtain ⟨x, hx⟩ := C.tup_ex inj (n := P.1) (e1 ▸ hs.1)
    obtain ⟨t, ht⟩ := tp_ex d (g' ∘ x)
    refine ⟨t, (copD_true E jnj e ht).mpr (K P AP x ((copD_true C inj e hx).mp hs)), fun p hp => ?_⟩
    have hp : p < P.1 := e1 ▸ hp
    exact (E.order jnj (ht.2.2 ⟨p, hp⟩) (h _ _ (hx.2.2 ⟨p, hp⟩))).2.mpr rfl

end LogicUnity.CrossRepo.WeakBase.Std

import LogicUnity.CrossRepo.CodexRecoverOrdinal

/-!
# Two-point recovery for arbitrary equal-shift words

A finite family realizes the equality class of any one word at arbitrarily
large inputs. The same holds for equality after a common right composition,
and for equality of shifts. These realizations suffice for all pairs of
equal shift, including mixed words of the same critical point.
-/

namespace LogicUnity.CrossRepo.CodexRecoverPairs

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open GeminiRecoverKappaShiftCoinc CodexRecoverOrdinal
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "O'" => Set.Iio o'

noncomputable abbrev word (z : Self ho) (a : Code) : Self ho :=
  RealizeQiSource.eval Cmp z a

noncomputable abbrev cp (z : Self ho) (a : Code) : O := (Alg).crit (word z a)

/-- The equality class of a selected output, realized on a cofinal set. -/
def HighFiber (z : Self ho) (W : Set Code) (a : Code) (E : Set Code) : Prop :=
  ∀ r : O, ∃ y : O, r < y ∧ ∀ b ∈ W, atPoint z b y = atPoint z a y ↔ b ∈ E

variable {W E : Set Code} {a b : Code}

theorem highFiber_eq (z : Self ho) (hW : W.Finite) (ha : a ∈ W)
    (hE : ∀ b ∈ W, b ∈ E ↔ word z b = word z a) : HighFiber z W a E := by
  intro r
  obtain ⟨y,hy,h⟩ := separates z hW r
  exact ⟨y,hy,fun b hb => (h b hb a ha).trans (hE b hb).symm⟩

theorem highFiber_after (z : Self ho) (hW : W.Finite) (ha : a ∈ W) (u : Code)
    (hE : ∀ b ∈ W, b ∈ E ↔ word z (.comp b u) = word z (.comp a u)) :
    HighFiber z W a E := by
  intro r
  obtain ⟨y,hy,h⟩ := separates z (hW.image (fun b => Code.comp b u)) r
  refine ⟨atPoint z u y, hy.trans_le ((Alg).act_strictMono _).le_apply, fun b hb => ?_⟩
  have e := h (.comp b u) (Set.mem_image_of_mem _ hb) (.comp a u) (Set.mem_image_of_mem _ ha)
  unfold atPoint at e ⊢
  simp only [RealizeQiSource.eval, (Cmp).act_comp] at e
  exact e.trans (hE b hb).symm

theorem highFiber_shift (z : Self ho) (hW : W.Finite) (ha : a ∈ W)
    (hE : ∀ b ∈ W, b ∈ E ↔ codeShift b = codeShift a) : HighFiber z W a E := by
  intro r
  obtain ⟨m,hm⟩ := orbit_cofinal z r
  obtain ⟨n,hn⟩ := (hW.image codeThreshold).bddAbove
  let k := max m n
  have hc (b) (hb : b ∈ W) : codeThreshold b ≤ k :=
    (hn (Set.mem_image_of_mem _ hb)).trans (le_max_right _ _)
  refine ⟨kappa Alg z k, hm.trans_le
    ((GeminiRecoverCompCoinc.kappa_strictMono z).monotone (le_max_left _ _)), fun b hb => ?_⟩
  unfold atPoint
  rw [eval_kappa_eventually z b (hc b hb), eval_kappa_eventually z a (hc a ha),
    (GeminiRecoverCompCoinc.kappa_strictMono z).injective.eq_iff, Nat.add_right_inj, hE b hb]

theorem highFiber_inter (z : Self ho) (hW : W.Finite) (ha : a ∈ W)
    {F : Set Code} (hE : HighFiber z W a E) (hF : HighFiber z W a F) :
    HighFiber z W a (E ∩ F) := by
  obtain ⟨n,hn⟩ := (hW.image codeThreshold).bddAbove
  have hc (b) (hb : b ∈ W) : codeThreshold b ≤ n := hn (Set.mem_image_of_mem _ hb)
  let k := kappa Alg z n
  obtain ⟨x,hx,ex⟩ := hE k
  obtain ⟨y,hy,ey⟩ := hF k
  intro r
  obtain ⟨t,ht,rel⟩ := finite_conjunction z n r ((Set.finite_singleton (levels o y)).insert (levels o x))
  refine ⟨t,ht,fun b hb => ?_⟩
  have level (p : O) : obj z b (levels o p) = obj z a (levels o p) ↔
      atPoint z b p = atPoint z a p := by
    have lb : levels o (atPoint z b p) = obj z b (levels o p) := Horizon.point_index (word z b).val p
    have la : levels o (atPoint z a p) = obj z a (levels o p) := Horizon.point_index (word z a).val p
    rw [← lb, ← la, (levels o).injective.eq_iff]
  rw [rel b a (hc b hb) (hc a ha), Set.forall_mem_insert, level, ex b hb, Set.mem_inter_iff]
  simp only [Set.mem_singleton_iff, forall_eq, level, ey b hb]
  refine and_iff_right_of_imp ?_
  intro h
  obtain ⟨m,hm⟩ := orbit_cofinal z x
  obtain ⟨m',lo,hi⟩ : ∃ m', n ≤ m' ∧ kappa Alg z m' ≤ x ∧ x < kappa Alg z (m'+1) := by
    let j := Nat.find (show ∃ j, x < kappa Alg z j from ⟨m,hm⟩)
    have hj : x < kappa Alg z j := Nat.find_spec (show ∃ j, x < kappa Alg z j from ⟨m,hm⟩)
    have nj : n < j := (GeminiRecoverCompCoinc.kappa_strictMono z).lt_iff_lt.mp (hx.trans hj)
    refine ⟨j-1,by omega,le_of_not_gt ?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩
    exact Nat.find_min (show ∃ j, x < kappa Alg z j from ⟨m,hm⟩) (by omega : j-1 < j)
  have interval (c) (hw : c ∈ W) :
      kappa Alg z (m'+codeShift c) ≤ atPoint z c x ∧
      atPoint z c x < kappa Alg z (m'+1+codeShift c) := by
    rw [← eval_kappa_eventually z c ((hc c hw).trans lo),
      ← eval_kappa_eventually z c ((hc c hw).trans (lo.trans (Nat.le_succ _)))]
    exact ⟨((Alg).act_strictMono _).monotone hi.1, (Alg).act_strictMono _ hi.2⟩
  have eq := (ex b hb).mpr h.1
  have u := interval a ha
  have v := interval b hb
  rw [eq] at v
  have p := (GeminiRecoverCompCoinc.kappa_strictMono z).lt_iff_lt.mp (u.1.trans_lt v.2)
  have q := (GeminiRecoverCompCoinc.kappa_strictMono z).lt_iff_lt.mp (v.1.trans_lt u.2)
  omega

/-- An upward edge with no loops at its lower point transfers whenever
its class of labels can be realized high in the target. -/
theorem transfer_of_highFiber (z : Self ho) (z' : Self ho') (hW : W.Finite) (ha : a ∈ W)
    {x : Fin 2 → O} {P : Pattern (Fin 2)} (hP : Shows Cmp z W P x)
    (i j : Fin 2) (hij : x i < x j)
    (moves : ∀ b ∈ W, x i < atPoint z b (x i))
    (hF : HighFiber z' W a {b | P.move b i j}) :
    Observes Cmp' z' W P := by
  haveI : Nonempty O' := ⟨cp z' a⟩
  obtain ⟨r,hr⟩ := (hW.image (cp z')).bddAbove
  obtain ⟨t,ht,h⟩ := hF r
  have act (b) (hb : b ∈ W) : t < atPoint z' b t :=
    GeminiRecoverCompCoinc.act_gt_self_of_crit_le (word z' b)
      ((hr (Set.mem_image_of_mem _ hb)).trans ht.le)
  let y : Fin 2 → O' := fun k => if k = i then t else atPoint z' a t
  have ne : i ≠ j := fun e => hij.ne (congrArg x e)
  have yi : y i = t := if_pos rfl
  have yj : y j = atPoint z' a t := if_neg ne.symm
  have hlt : y i < y j := by rw [yi,yj]; exact act a ha
  have cases (k : Fin 2) : k = i ∨ k = j := by omega
  refine ⟨y,fun k l => ?_, fun b hb k l => ?_⟩
  · refine Iff.trans ?_ (hP.1 k l)
    rcases cases k with rfl|rfl <;> rcases cases l with rfl|rfl <;>
      simp [hij,hlt,hij.not_gt,hlt.not_gt]
  · change atPoint z' b (y k) = y l ↔ _
    have mi : y i < atPoint z' b (y i) := by rw [yi]; exact act b hb
    have mj' : y j < atPoint z' b (y j) :=
      GeminiRecoverCompCoinc.act_gt_self_of_crit_le (word z' b)
        ((hr (Set.mem_image_of_mem _ hb)).trans ((ht.le.trans yi.ge).trans hlt.le))
    have xi := moves b hb
    have xj : x j < atPoint z b (x j) :=
      GeminiRecoverCompCoinc.act_gt_self_of_crit_le (word z b)
        ((le_of_not_gt (fun h => xi.ne' ((Alg).crit_fix _ _ h))).trans hij.le)
    rcases cases k with hk|hk <;> rcases cases l with hl|hl <;> rw [hk,hl]
    · exact (iff_of_false mi.ne' xi.ne').trans (hP.2 b hb i i)
    · rw [yi,yj]; exact h b hb
    · exact (iff_of_false (hlt.trans mj').ne' (hij.trans xj).ne').trans (hP.2 b hb j i)
    · exact (iff_of_false mj'.ne' xj.ne').trans (hP.2 b hb j j)

/-- No-edge patterns transfer already. Where an edge occurs, it suffices
to realize its class at high points if no word has a loop at the source. -/
theorem transfer_of_high_classes (z : Self ho) (z' : Self ho') (hW : W.Finite)
    (P : Pattern (Fin 2)) (obs : Observes Cmp z W P)
    (classes : ∀ i j, P.lt i j → ∀ a ∈ W, P.move a i j →
      (∀ b ∈ W, ¬ P.move b i i) ∧ HighFiber z' W a {b | P.move b i j}) :
    Observes Cmp' z' W P := by
  by_cases hno : ∀ w ∈ W, ∀ i j : Fin 2, P.lt i j ∨ P.lt j i → ¬ P.move w i j
  · exact (GeminiRecoverMultiPoints.fin_invariant_of_no_edge z z' hW P hno).mp obs
  push Not at hno
  obtain ⟨w,hw,i,j,ord,m⟩ := hno
  obtain ⟨x,hx⟩ := obs
  have edge : atPoint z w (x i) = x j := (hx.2 w hw i j).mpr m
  have lt : P.lt i j := ord.resolve_right (fun h =>
    ((hx.1 j i).mpr h).not_ge (((Alg).act_strictMono _).le_apply.trans_eq edge))
  obtain ⟨no,hF⟩ := classes i j lt w hw m
  refine transfer_of_highFiber z z' hW hw hx i j ((hx.1 i j).mpr lt) ?_ hF
  intro v hv
  exact lt_of_le_of_ne ((Alg).act_strictMono _).le_apply
    (fun e => no v hv ((hx.2 v hv i i).mp e.symm))

theorem word_eq_iff (z : Self ho) (z' : Self ho') (a b : Code) :
    word z a = word z b ↔ word z' a = word z' b :=
  (programs_invariant (levelled z) z (universeLaws ho) z' (universeLaws ho') a b).1

/-- Arbitrary finite sets, with or without repeated descriptions of the
same map. It suffices that only one distinct map gives the upward edge
and no word fixes its source. -/
theorem transfer_single_map (z : Self ho) (z' : Self ho') (hW : W.Finite)
    (P : Pattern (Fin 2)) (obs : Observes Cmp z W P)
    (one : ∀ i j, P.lt i j → ∀ a ∈ W, P.move a i j →
      ∀ b ∈ W, ¬ P.move b i i ∧ (P.move b i j → word z b = word z a)) :
    Observes Cmp' z' W P := by
  apply transfer_of_high_classes z z' hW P obs
  intro i j hlt a ha haij
  have h := one i j hlt a ha haij
  refine ⟨fun b hb => (h b hb).1, highFiber_eq z' hW ha ?_⟩
  intro b hb
  rw [← word_eq_iff z z' b a]
  refine ⟨(h b hb).2, fun e => ?_⟩
  obtain ⟨x,hx⟩ := obs
  apply (hx.2 b hb i j).mp
  change (Alg).act (word z b) _ = _
  rw [e]
  exact (hx.2 a ha i j).mpr haij

/-- For any finite set the exact edge labels may also be specified by
equations after appending an arbitrary common right factor. -/
theorem transfer_after (z : Self ho) (z' : Self ho') (hW : W.Finite)
    (P : Pattern (Fin 2)) (obs : Observes Cmp z W P)
    (after : ∀ i j, P.lt i j → ∀ a ∈ W, P.move a i j →
      ∃ u : Code, ∀ b ∈ W, ¬ P.move b i i ∧
        (P.move b i j ↔ word z (.comp b u) = word z (.comp a u))) :
    Observes Cmp' z' W P := by
  apply transfer_of_high_classes z z' hW P obs
  intro i j hlt a ha haij
  obtain ⟨u,h⟩ := after i j hlt a ha haij
  exact ⟨fun b hb => (h b hb).1, highFiber_after z' hW ha u
    (fun b hb => (h b hb).2.trans (word_eq_iff z z' _ _))⟩

private theorem pair_transfer_same (z : Self ho) (z' : Self ho') {a b : Code}
    (hs : codeShift a = codeShift b) (hc : cp z a = cp z b)
    (P : Pattern (Fin 2)) (obs : Observes Cmp z ({a,b} : Set Code) P) :
    Observes Cmp' z' ({a,b} : Set Code) P := by
  have hW : ({a,b} : Set Code).Finite := (Set.finite_singleton b).insert a
  apply transfer_of_high_classes z z' hW P obs
  obtain ⟨x,hx⟩ := obs
  intro i j hlt w hw m
  have hxij := (hx.1 i j).mpr hlt
  have e : atPoint z w (x i) = x j := (hx.2 w hw i j).mpr m
  have lower : cp z w ≤ x i := by
    by_contra! h
    exact hxij.ne (((Alg).crit_fix (word z w) (x i) h).symm.trans e)
  have cp_eq (v) (hv : v ∈ ({a,b} : Set Code)) : cp z v = cp z b := by
    rcases Set.mem_insert_iff.mp hv with rfl|hv
    · exact hc
    · rw [Set.mem_singleton_iff.mp hv]
  refine ⟨?_,?_⟩
  · intro v hv loop
    have f : atPoint z v (x i) = x i := (hx.2 v hv i i).mpr loop
    exact lower.not_gt (by
      rw [cp_eq w hw, ← cp_eq v hv]
      exact (RoadRecover.fixed_iff (word z v) _).mp f)
  · by_cases all : ∀ v ∈ ({a,b} : Set Code), P.move v i j
    · apply highFiber_shift z' hW hw
      intro v hv
      have sh (u) (hu : u ∈ ({a,b} : Set Code)) : codeShift u = codeShift b := by
        rcases Set.mem_insert_iff.mp hu with rfl|hu
        · exact hs
        · rw [Set.mem_singleton_iff.mp hu]
      exact iff_of_true (all v hv) ((sh v hv).trans (sh w hw).symm)
    · apply highFiber_eq z' hW hw
      intro v hv
      rw [← word_eq_iff z z' v w]
      constructor
      · intro mv
        suffices v = w by rw [this]
        by_contra ne
        apply all
        intro u hu
        change P.move v i j at mv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw hu
        rcases hv with rfl|rfl <;> rcases hw with hw|hw <;> rcases hu with hu|hu <;>
          subst_vars <;> first | exact m | exact mv | contradiction
      · intro eq
        apply (hx.2 v hv i j).mp
        change (Alg).act (word z v) _ = _
        rw [eq]
        exact e

/-- All pairs of equal shift on two arbitrary points in unrelated movers.
There is no separation or critical-point hypothesis. -/
theorem two_equal_shift (z : Self ho) (z' : Self ho') {a b : Code}
    (hs : codeShift a = codeShift b) (P : Pattern (Fin 2)) :
    Observes Cmp z ({a,b} : Set Code) P ↔ Observes Cmp' z' ({a,b} : Set Code) P := by
  by_cases hc : cp z a = cp z b
  · have hc' : cp z' a = cp z' b := by
      have ab := (programs_invariant (levelled z) z (universeLaws ho) z' (universeLaws ho') a b).2
      have ba := (programs_invariant (levelled z) z (universeLaws ho) z' (universeLaws ho') b a).2
      exact le_antisymm (le_of_not_gt fun h => hc.not_gt (ba.mpr h))
        (le_of_not_gt fun h => hc.not_lt (ab.mpr h))
    exact ⟨pair_transfer_same z z' hs hc P, pair_transfer_same z' z hs hc' P⟩
  · exact two_invariant_of_codeShift_eq_crit_ne z z' hs hc P

theorem two_pure (z : Self ho) (z' : Self ho') {a b : Code}
    (ha : IsAppOnly a) (hb : IsAppOnly b) (P : Pattern (Fin 2)) :
    Observes Cmp z ({a,b} : Set Code) P ↔ Observes Cmp' z' ({a,b} : Set Code) P :=
  two_equal_shift z z' ((codeShift_eq_one_of_isAppOnly ha).trans
    (codeShift_eq_one_of_isAppOnly hb).symm) P

/-- The complete two-word residual, with no preliminary separation
requirement. Equal shifts always satisfy both sides. -/
theorem two_iff_coinc (z : Self ho) (z' : Self ho') (a b : Code) :
    (∀ P : Pattern (Fin 2), Observes Cmp z ({a,b} : Set Code) P ↔
        Observes Cmp' z' ({a,b} : Set Code) P) ↔
      ((∃ x : O, max (cp z a) (cp z b) ≤ x ∧ atPoint z a x = atPoint z b x) ↔
       (∃ x : O', max (cp z' a) (cp z' b) ≤ x ∧ atPoint z' a x = atPoint z' b x)) := by
  by_cases hs : codeShift a = codeShift b
  · exact iff_of_true (two_equal_shift z z' hs)
      (iff_of_true (coinc_of_codeShift_eq z hs) (coinc_of_codeShift_eq z' hs))
  · apply GeminiRecoverCompCoinc.two_invariant_pair_iff_coinc z z' a b
    right; right
    let n := max (codeThreshold a) (codeThreshold b)
    let c := rightIter .gen n
    have e : (Alg).crit (word z c) = kappa Alg z n := crit_eval_rightIter Cmp z .gen n
    have g := RealizeQiUniversality.critical (levelled z) z (universeLaws ho) c
    refine ⟨RealizeQiComparison.index (levelled z) c, ?_⟩
    rw [← g, e, eval_kappa_eventually z a (le_max_left _ _),
      eval_kappa_eventually z b (le_max_right _ _)]
    exact fun eq => hs (Nat.add_left_cancel ((GeminiRecoverCompCoinc.kappa_strictMono z).injective eq))

#print axioms highFiber_inter
#print axioms transfer_single_map
#print axioms transfer_after
#print axioms two_equal_shift
#print axioms two_pure
#print axioms two_iff_coinc

end LogicUnity.CrossRepo.CodexRecoverPairs

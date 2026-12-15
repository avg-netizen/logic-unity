import LogicUnity.CrossRepo.RnSharpTargetBound

/-!
# Pure-R₁ ε₀-universality

Every ordinal at or above ε₀ is reached by ε₀ in the semantic pure-R₁
relation of the calculator: `PureR1.R1 ε₀ β` for all `β ≥ ε₀`.

The proof is Carlson's finite-reflection argument. A finite configuration
above ε₀ is an ordered forest for the semantic relation (extraction below
uses only reflexivity-free interval closure and transitivity, so it applies
to arbitrary ordinals, not only to notations). The greedy labels realize
the same forest below ε₀, above every endpoint of the old points below ε₀.
Two semantic realizations of one forest agree on every relation atom.

No numerical pair premise is used.
-/

namespace LogicUnity.CrossRepo.RnFirstPairWitness

open Classical Ordinal R1Calculator R1Calculator.OrderedForest R1Calculator.PureR1
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnLowChains LogicUnity.CrossRepo.RnEpsilonLowerBound
open scoped Ordinal

theorem prefix_cut_aux : ∀ (n : Nat) (p : Fin n → Prop),
    (∀ i j, i ≤ j → p j → p i) →
    ∃ k : Nat, k ≤ n ∧ ∀ i, p i ↔ i.val < k := by
  intro n
  induction n with
  | zero =>
    intro p _
    exact ⟨0, le_rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro p hp
    by_cases h0 : p 0
    · have htail : ∀ i j : Fin n, i ≤ j → p j.succ → p i.succ := by
        intro i j hij hj
        apply hp i.succ j.succ ?_ hj
        change i.val + 1 ≤ j.val + 1
        change i.val ≤ j.val at hij
        omega
      obtain ⟨k, hk, he⟩ := ih (fun i => p i.succ) htail
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact iff_of_true h0 (Nat.zero_lt_succ k)
      · simpa only [Fin.val_succ, Nat.add_lt_add_iff_right] using he j
    · refine ⟨0, Nat.zero_le _, ?_⟩
      intro i
      have hnot : ¬ p i := by
        intro hi
        apply h0
        apply hp 0 i ?_ hi
        change 0 ≤ i.val
        omega
      exact iff_of_false hnot (Nat.not_lt_zero _)

/-- Semantic forest extraction for an arbitrary increasing finite tuple of
ordinals. Unlike the calculator's arithmetic extraction, no notation bound
is required. -/
theorem extract_sorted_R1 : ∀ (n : Nat) (f : Fin n → Ordinal.{0}),
    StrictMono f → ∃ F : Forest, ∃ e : F.size = n,
      RealizesR1 F (fun i => f (Fin.cast e i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hmono
    cases n with
    | zero => exact ⟨.nil, rfl, True.intro⟩
    | succ n =>
      let p : Fin n → Prop := fun i => R1 (f 0) (f i.succ)
      have hp : ∀ i j : Fin n, i ≤ j → p j → p i := by
        intro i j hij hj
        apply R1_between hj
        · apply hmono.monotone
          change 0 ≤ i.val + 1
          omega
        · apply hmono.monotone
          change i.val + 1 ≤ j.val + 1
          change i.val ≤ j.val at hij
          omega
      obtain ⟨k, hk, hcut⟩ := prefix_cut_aux n p hp
      obtain ⟨r, hkr⟩ : ∃ r : Nat, k + r = n := ⟨n - k, Nat.add_sub_of_le hk⟩
      let fc : Fin k → Ordinal.{0} :=
        fun i => f (Fin.cast hkr (Fin.castAdd r i)).succ
      let fr : Fin r → Ordinal.{0} :=
        fun i => f (Fin.cast hkr (Fin.natAdd k i)).succ
      have hfc : StrictMono fc := by
        intro i j hij
        apply hmono
        change i.val + 1 < j.val + 1
        change i.val < j.val at hij
        omega
      have hfr : StrictMono fr := by
        intro i j hij
        apply hmono
        change k + i.val + 1 < k + j.val + 1
        change i.val < j.val at hij
        omega
      have hkn : k < n + 1 := Nat.lt_succ_of_le hk
      have hrn : r < n + 1 := by omega
      obtain ⟨c, hc, hcR⟩ := ih k hkn fc hfc
      obtain ⟨d, hd, hdR⟩ := ih r hrn fr hfr
      subst k
      subst r
      subst n
      dsimp only [p] at hcut
      refine ⟨.cons c d, rfl, ?_⟩
      change RealizesR1 (.cons c d) f
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [fc, Fin.cast_refl, id_eq] using hcR
      · simpa only [fr, Fin.cast_refl, id_eq] using hdR
      · intro i
        refine ⟨hmono ?_, ?_⟩
        · change 0 < i.val + 1
          omega
        · exact (hcut (Fin.castAdd d.size i)).mpr i.isLt
      · intro j
        refine ⟨hmono ?_, ?_⟩
        · change 0 < c.size + j.val + 1
          omega
        · intro h
          have hbad := (hcut (Fin.natAdd c.size j)).mp h
          change c.size + j.val < c.size at hbad
          omega
      · intro i j
        refine ⟨hmono ?_, ?_⟩
        · change i.val + 1 < c.size + j.val + 1
          have hi := i.isLt
          omega
        · intro hij
          have hrootc := (hcut (Fin.castAdd d.size i)).mpr i.isLt
          have hrootd := R1_trans hrootc hij
          have hbad := (hcut (Fin.natAdd c.size j)).mp hrootd
          change c.size + j.val < c.size at hbad
          omega

/-- Every finite set of ordinals, in increasing enumeration, realizes some
ordered forest in the semantic relation. -/
theorem extract_finset_R1 (s : Finset Ordinal.{0}) :
    ∃ F : Forest, ∃ h : s.card = F.size, RealizesR1 F (s.orderEmbOfFin h) := by
  let f : Fin s.card → Ordinal.{0} := s.orderEmbOfFin rfl
  obtain ⟨F, e, hf⟩ := extract_sorted_R1 s.card f (s.orderEmbOfFin rfl).strictMono
  refine ⟨F, e.symm, ?_⟩
  have he : (fun i : Fin F.size => f (Fin.cast e i)) = s.orderEmbOfFin e.symm := by
    funext i
    exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff
      (s := s) (h := rfl) (h' := e.symm) (i := Fin.cast e i) (j := i)).mpr rfl
  simpa only [he] using hf

/-- Two semantic realizations of the same ordered forest agree on every
relation atom, positive, negative and backward. -/
theorem realizesR1_rel_iff : ∀ (F : Forest) (f g : Fin F.size → Ordinal.{0}),
    RealizesR1 F f → RealizesR1 F g →
    ∀ i j, (R1 (f i) (f j) ↔ R1 (g i) (g j))
  | .nil, _, _, _, _ => fun i => Fin.elim0 i
  | .cons c r, f, g, hf, hg => by
      rcases hf with ⟨hfc, hfr, hfrootc, hfrootr, hfcr⟩
      rcases hg with ⟨hgc, hgr, hgrootc, hgrootr, hgcr⟩
      have ihc := realizesR1_rel_iff c _ _ hfc hgc
      have ihr := realizesR1_rel_iff r _ _ hfr hgr
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · exact iff_of_true (R1_refl _) (R1_refl _)
        · refine Fin.addCases ?_ ?_ j
          · intro jc; exact iff_of_true (hfrootc jc).2 (hgrootc jc).2
          · intro jr; exact iff_of_false (hfrootr jr).2 (hgrootr jr).2
      · refine Fin.addCases ?_ ?_ i
        · intro ic j
          refine Fin.cases ?_ (fun j => ?_) j
          · exact iff_of_false
              (fun h => (not_le_of_gt (hfrootc ic).1) (R1_le h))
              (fun h => (not_le_of_gt (hgrootc ic).1) (R1_le h))
          · refine Fin.addCases ?_ ?_ j
            · intro jc; exact ihc ic jc
            · intro jr; exact iff_of_false (hfcr ic jr).2 (hgcr ic jr).2
        · intro ir j
          refine Fin.cases ?_ (fun j => ?_) j
          · exact iff_of_false
              (fun h => (not_le_of_gt (hfrootr ir).1) (R1_le h))
              (fun h => (not_le_of_gt (hgrootr ir).1) (R1_le h))
          · refine Fin.addCases ?_ ?_ j
            · intro jc
              exact iff_of_false
                (fun h => (not_le_of_gt (hfcr jc ir).1) (R1_le h))
                (fun h => (not_le_of_gt (hgcr jc ir).1) (R1_le h))
            · intro jr; exact ihr ir jr

/-- Finitely many points below ε₀ have a common bound below ε₀ for all
their semantic pure-R₁ targets (each point has a computed endpoint). -/
theorem endpoint_bound_finset (X : Finset Ordinal.{0})
    (hX : ∀ x ∈ X, x < ε₀) :
    ∃ c < (ε₀ : Ordinal.{0}), ∀ x ∈ X, ∀ z, R1 x z → z ≤ c := by
  induction X using Finset.induction_on with
  | empty =>
    exact ⟨0, (note_repr_lt_epsilon 0 : _), fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert x s _ ih =>
    obtain ⟨c, hc, hcs⟩ := ih (fun y hy => hX y (Finset.mem_insert_of_mem hy))
    obtain ⟨a, ha⟩ := exists_note_of_lt_epsilon (hX x (Finset.mem_insert_self x s))
    refine ⟨max c (endpointNF a).repr,
      max_lt hc (note_repr_lt_epsilon (endpointNF a).val), ?_⟩
    intro y hy z hz
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [← ha] at hz
      exact (((endpoint_semantic a z).1 hz).2).trans (le_max_right _ _)
    · exact (hcs y hy z hz).trans (le_max_left _ _)

/-- **Pure-R₁ ε₀-universality.** ε₀ reaches every larger ordinal in the
semantic pure-R₁ relation. -/
theorem epsilon_reaches {β : Ordinal.{0}} (hβ : (ε₀ : Ordinal.{0}) ≤ β) :
    R1 ε₀ β := by
  rw [R1_iff_finiteReflection]
  refine ⟨hβ, ?_⟩
  intro F hF
  let X := F.filter (fun x => x < ε₀)
  let Y := F.filter (fun x => (ε₀ : Ordinal.{0}) ≤ x)
  have hX : ∀ x ∈ X, x < ε₀ := fun _ hx => (Finset.mem_filter.mp hx).2
  have hY : ∀ x ∈ Y, (ε₀ : Ordinal.{0}) ≤ x := fun _ hx => (Finset.mem_filter.mp hx).2
  have oldmem {x : Ordinal.{0}} (hx : x ∈ F) (hxa : x < ε₀) : x ∈ X :=
    Finset.mem_filter.mpr ⟨hx, hxa⟩
  have newmem {x : Ordinal.{0}} (hx : x ∈ F) (hxa : ¬ x < ε₀) : x ∈ Y :=
    Finset.mem_filter.mpr ⟨hx, le_of_not_gt hxa⟩
  obtain ⟨c, hc, hcX⟩ := endpoint_bound_finset X hX
  obtain ⟨σ, hσc⟩ := exists_note_of_lt_epsilon hc
  obtain ⟨T, hcard, hv⟩ := extract_finset_R1 Y
  let v : Fin T.size → Ordinal.{0} := Y.orderEmbOfFin hcard
  let z : Fin T.size → Ordinal.{0} := fun i => (T.label σ.val i).repr
  have hzR : RealizesR1 T z := (bridge_level1_semantic T σ.property).2.1
  have hzlo : ∀ i, c < z i := fun i => by
    rw [← hσc]
    exact (Forest.label_bounds T σ.property i).1
  have hzhi : ∀ i, z i < ε₀ := fun i =>
    ((Forest.label_bounds T σ.property i).2).trans_lt (note_repr_lt_epsilon _)
  have hzmono : StrictMono z := Forest.greedy_strictMono T σ.property
  have hvmono : StrictMono v := (Y.orderEmbOfFin hcard).strictMono
  have hrel := realizesR1_rel_iff T z v hzR hv
  let idx : (x : Ordinal.{0}) → x ∈ Y → Fin T.size :=
    fun x hx => (Y.orderIsoOfFin hcard).symm ⟨x, hx⟩
  have hidx (x : Ordinal.{0}) (hx : x ∈ Y) : v (idx x hx) = x :=
    congrArg Subtype.val ((Y.orderIsoOfFin hcard).apply_symm_apply ⟨x, hx⟩)
  let g : Ordinal.{0} → Ordinal.{0} :=
    fun x => if hx : x ∈ Y then z (idx x hx) else x
  have gold {x : Ordinal.{0}} (hx : x ∈ X) : g x = x := by
    have hn : x ∉ Y := fun hy => (not_le_of_gt (hX x hx)) (hY x hy)
    simp only [g, dif_neg hn]
  have gnew {x : Ordinal.{0}} (hx : x ∈ Y) : g x = z (idx x hx) := by
    simp only [g, dif_pos hx]
  have mixed_order {x y : Ordinal.{0}} (hx : x ∈ X) (hy : y ∈ Y) :
      x < y ∧ g x < g y := by
    refine ⟨(hX x hx).trans_le (hY y hy), ?_⟩
    rw [gold hx, gnew hy]
    exact lt_of_le_of_lt (hcX x hx x (R1_refl x)) (hzlo _)
  have mixed_rel {x y : Ordinal.{0}} (hx : x ∈ X) (hy : y ∈ Y) :
      R1 (g x) (g y) ↔ R1 x y := by
    rw [gold hx, gnew hy]
    refine iff_of_false (fun h => (not_le_of_gt (hzlo _)) (hcX x hx _ h)) ?_
    intro h
    exact no_pureR1_predecessor_epsilon (hX x hx)
      (R1_between h (hX x hx).le (hY y hy))
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxa : x < ε₀
    · rw [gold (oldmem hx hxa)]
      exact hxa
    · rw [gnew (newmem hx hxa)]
      exact hzhi _
  · intro x hx hxa
    exact gold (oldmem hx hxa)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    by_cases hxa : x < ε₀
    · by_cases hya : y < ε₀
      · simp only [gold (oldmem hx hxa), gold (oldmem hy hya)]
      · have hm := mixed_order (oldmem hx hxa) (newmem hy hya)
        exact iff_of_false (ne_of_lt hm.2) (ne_of_lt hm.1)
    · by_cases hya : y < ε₀
      · have hm := mixed_order (oldmem hy hya) (newmem hx hxa)
        exact iff_of_false (ne_of_gt hm.2) (ne_of_gt hm.1)
      · rw [gnew (newmem hx hxa), gnew (newmem hy hya)]
        exact hzmono.injective.eq_iff.trans
          (hvmono.injective.eq_iff.symm.trans (by rw [hidx, hidx]))
  · intro x hx y hy
    by_cases hxa : x < ε₀
    · by_cases hya : y < ε₀
      · simp only [gold (oldmem hx hxa), gold (oldmem hy hya)]
      · have hm := mixed_order (oldmem hx hxa) (newmem hy hya)
        exact iff_of_true hm.2 hm.1
    · by_cases hya : y < ε₀
      · have hm := mixed_order (oldmem hy hya) (newmem hx hxa)
        exact iff_of_false (not_lt_of_ge hm.2.le) (not_lt_of_ge hm.1.le)
      · rw [gnew (newmem hx hxa), gnew (newmem hy hya)]
        exact hzmono.lt_iff_lt.trans (hvmono.lt_iff_lt.symm.trans (by rw [hidx, hidx]))
  · intro x hx y hy
    by_cases hxa : x < ε₀
    · by_cases hya : y < ε₀
      · simp only [gold (oldmem hx hxa), gold (oldmem hy hya)]
      · exact mixed_rel (oldmem hx hxa) (newmem hy hya)
    · by_cases hya : y < ε₀
      · have hm := mixed_order (oldmem hy hya) (newmem hx hxa)
        exact iff_of_false
          (fun h => (not_le_of_gt hm.2) (R1_le h))
          (fun h => (not_le_of_gt hm.1) (R1_le h))
      · rw [gnew (newmem hx hxa), gnew (newmem hy hya)]
        simpa only [hidx] using hrel (idx x (newmem hx hxa)) (idx y (newmem hy hya))

end LogicUnity.CrossRepo.RnFirstPairWitness

#print axioms LogicUnity.CrossRepo.RnFirstPairWitness.epsilon_reaches

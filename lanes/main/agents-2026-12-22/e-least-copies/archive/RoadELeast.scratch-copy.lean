import LogicUnity.CrossRepo.JointPinsStageOne

/-! Parameter closure of `E` through least realizations: what the route needs, and where the
second hypothesis can fail.

Setting of `JointPinsCoreLocation`: `S = (iterCore hreg 1).1`, `C = coreLimit hreg`.
The sufficient condition "(a) every realizable demand has a pointwise-least realization, (b) every
point below `S` is a coordinate of one" is `JointPinsCoreLocation.core_of_pl` (A-R1520); it is
restated here in one line as `stageOne_eq_coreLimit_of_least`.  New in this module:

* `core_iff_low`: if every point below `s` is pinned (`Pin`: some finite set containing it has no
  positive map lowering it), then `Core s ↔ Low s`, where `Low s` says that every finite set has a
  positive map that is pointwise at most the identity and has values below `s`.  So of (a) the
  closure uses only `Low S`, and `Low S` is also necessary (`low_of_core`).
* `pin_of_not_selfReach`, `pinDown_of_meet`: if two positive maps of a finite set always have a
  positive map below both the first and the identity (`Meet`, a consequence of (a):
  `meet_of_plAll`), then the first point that is not pinned and not a core point is a limit of
  points that reach it (`SelfReach`).  Hence under (a) the hypothesis (b) is needed only at such
  points: `stageOne_eq_coreLimit_of_selfReach`.
* `E_flat_meet`, `Flat.realizes_min`, `Flat.exists_pointwiseLeast`: rows of width zero and rows
  `E 1 (p,b) (p,c)` with a fixed first pin are closed under the pointwise minimum of two
  instances, so every realizable demand made of such rows has a pointwise-least realization. -/
namespace LogicUnity.CrossRepo.RoadELeast

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-! ### Positive maps, pins, and the two hypotheses -/

/-- A positive map on a finite set: strictly increasing and rows go to rows. -/
structure PosMap (G : Finset Ω) (h : Ω → Ω) : Prop where
  mono : ∀ p ∈ G, ∀ q ∈ G, p < q → h p < h q
  keep : ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ G ∧ v i ∈ G) → E m (h ∘ u) (h ∘ v)

theorem PosMap.id (G : Finset Ω) : PosMap G id :=
  ⟨fun _ _ _ _ l => l, fun _ _ _ e _ => e⟩

theorem PosMap.sub {G H : Finset Ω} {h : Ω → Ω} (r : PosMap G h) (s : H ⊆ G) : PosMap H h :=
  ⟨fun p hp q hq => r.mono p (s hp) q (s hq),
    fun m u v e inH => r.keep m u v e fun i hi => ⟨s (inH i hi).1, s (inH i hi).2⟩⟩

/-- `p` is pinned: some finite set containing `p` has no positive map that lowers `p`. -/
def Pin (p : Ω) : Prop := ∃ V : Finset Ω, p ∈ V ∧ ∀ g, PosMap V g → p ≤ g p

/-- Every finite set has a positive map that is pointwise at most the identity, with values
below `s`. -/
def Low (s : Ω) : Prop := ∀ G : Finset Ω, ∃ h, PosMap G h ∧ ∀ p ∈ G, h p ≤ p ∧ h p < s

/-- Below every positive map of a finite set there is one that is also below the identity. -/
def Meet (Ω : Type u) [LinearOrder Ω] [WellFoundedLT Ω] : Prop :=
  ∀ (G : Finset Ω) (g : Ω → Ω), PosMap G g → ∃ m, PosMap G m ∧ ∀ p ∈ G, m p ≤ g p ∧ m p ≤ p

/-- `q` is not least, and the points that reach `q` are cofinal below `q`. -/
def SelfReach (q : Ω) : Prop := (∃ a, a < q) ∧ ∀ a < q, ∃ r, a < r ∧ r < q ∧ Reach r q

/-- Hypothesis (a): every realizable demand has a pointwise-least realization. -/
def PLAll (Ω : Type u) [LinearOrder Ω] [WellFoundedLT Ω] : Prop :=
  ∀ k (D : PosDemand (k + 1)),
    (∃ v : Fin (k + 1) → Ω, Realizes D v) → ∃ v : Fin (k + 1) → Ω, PointwiseLeast D v

theorem pin_of_leastCoord {k : ℕ} {D : PosDemand k} {i : Fin k} {p : Ω}
    (h : LeastCoord D i p) : Pin p := by
  classical
  obtain ⟨⟨v, hv, rfl⟩, least⟩ := h
  exact ⟨Finset.univ.image v, Finset.mem_image_of_mem v (Finset.mem_univ i), fun g hg =>
    least (g ∘ v) (hv.map (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)) hg.mono hg.keep)⟩

theorem pin_of_pinnedBelow {p : Ω} (h : PinnedBelow p) : Pin p :=
  let ⟨_, _, _, hl⟩ := h
  pin_of_leastCoord hl

theorem pin_of_pointwiseLeast {k : ℕ} {D : PosDemand k} {v : Fin k → Ω}
    (h : PointwiseLeast D v) (i : Fin k) : Pin (v i) :=
  pin_of_leastCoord ⟨⟨v, h.1, rfl⟩, fun w hw => h.2 w hw i⟩

theorem pin_of_isMin {q : Ω} (h : ¬ ∃ a, a < q) : Pin q :=
  ⟨{q}, Finset.mem_singleton_self q, fun g _ => not_lt.mp fun l => h ⟨g q, l⟩⟩

/-- Finitely many pinned points are pinned by one finite set. -/
theorem exists_pinning {P : Finset Ω} (pins : ∀ p ∈ P, Pin p) :
    ∃ W : Finset Ω, ∀ g, PosMap W g → ∀ p ∈ P, p ≤ g p := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, fun _ _ p hp => by simp at hp⟩
  | insert a P _ ih =>
    obtain ⟨W, hW⟩ := ih fun p hp => pins p (Finset.mem_insert_of_mem hp)
    obtain ⟨V, -, hV⟩ := pins a (Finset.mem_insert_self a P)
    refine ⟨W ∪ V, fun g hg p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hV g (hg.sub Finset.subset_union_right)
    · exact hW g (hg.sub Finset.subset_union_left) p hp

/-! ### The closure needs only copies below the identity -/

theorem low_of_core [NoMaxOrder Ω] {s : Ω} (core : Core s) : Low s := by
  intro G
  obtain ⟨h, mono, fix, bound, keep⟩ := core.reflect G
  refine ⟨h, ⟨mono, keep⟩, fun p hp => ⟨?_, bound p hp⟩⟩
  rcases lt_or_ge p s with l | l
  · exact (fix p hp l).le
  · exact (bound p hp).le.trans l

theorem core_of_low {s : Ω} (pins : ∀ p < s, Pin p) (low : Low s) : Core s := by
  classical
  intro c sc
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => sc.le⟩, fun F below => ?_⟩
  obtain ⟨W, hW⟩ := exists_pinning (P := F.filter (· < s))
    fun p hp => pins p (Finset.mem_filter.mp hp).2
  obtain ⟨h, pos, le⟩ := low (F ∪ W)
  have FG : F ⊆ F ∪ W := Finset.subset_union_left
  refine ⟨h, fun p hp q hq => pos.mono p (FG hp) q (FG hq), fun p hp l => ?_,
    fun i _ hy => absurd (below _ hy) (lt_irrefl _), fun p hp => (le p (FG hp)).2,
    fun m u v e inF => pos.keep m u v e fun i hi => ⟨FG (inF i hi).1, FG (inF i hi).2⟩⟩
  exact le_antisymm (le p (FG hp)).1
    (hW h (pos.sub Finset.subset_union_right) p (Finset.mem_filter.mpr ⟨hp, l⟩))

/-- **With every point below `s` pinned, `s` is a core point exactly when every finite set has a
positive map below the identity with values below `s`.** -/
theorem core_iff_low [NoMaxOrder Ω] {s : Ω} (pins : ∀ p < s, Pin p) : Core s ↔ Low s :=
  ⟨low_of_core, core_of_low pins⟩

/-! ### Where a first unpinned point can be -/

/-- **Under `Meet`, a point that is not a core point, whose predecessors are all pinned, and that
is not a limit of points reaching it, is pinned.** -/
theorem pin_of_not_selfReach (meet : Meet Ω) {q : Ω} (pins : ∀ p < q, Pin p)
    (notCore : ¬ Core q) {a : Ω} (aq : a < q) (none : ∀ r, a < r → r < q → ¬ Reach r q) :
    Pin q := by
  classical
  have ex : ∃ c, q < c ∧ ¬ Reach q c := by
    by_contra h
    push Not at h
    exact notCore h
  obtain ⟨c, ⟨qc, nr⟩, least⟩ := wellFounded_lt.has_min {c : Ω | q < c ∧ ¬ Reach q c} ex
  have reach (x : Ω) (qx : q < x) (xc : x < c) : Reach q x := by
    by_contra h
    exact least x ⟨qx, h⟩ xc
  have test : ∃ F : Finset Ω, (∀ p ∈ F, p < c) ∧
      ¬ ∃ h, Response 0 (fun _ => q) (fun _ => c) E E F h := by
    by_contra h
    push Not at h
    exact nr (unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => qc.le⟩, fun F low => h F low⟩)
  obtain ⟨F, low, noResp⟩ := test
  obtain ⟨W, hW⟩ := exists_pinning (P := insert a (F.filter (· < q))) (fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact pins _ aq
    · exact pins p (Finset.mem_filter.mp hp).2)
  refine ⟨insert q (insert a (F ∪ W)), Finset.mem_insert_self _ _, fun g hg => ?_⟩
  by_contra lt
  rw [not_le] at lt
  obtain ⟨m, pos, le⟩ := meet _ g hg
  have qG : q ∈ insert q (insert a (F ∪ W)) := Finset.mem_insert_self _ _
  have aG : a ∈ insert q (insert a (F ∪ W)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have FG : F ⊆ insert q (insert a (F ∪ W)) := fun p hp =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))
  have WG : W ⊆ insert q (insert a (F ∪ W)) := fun p hp =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))
  have mq : m q < q := (le q qG).1.trans_lt lt
  have fixP (p : Ω) (hp : p ∈ insert a (F.filter (· < q)))
      (pG : p ∈ insert q (insert a (F ∪ W))) : m p = p :=
    le_antisymm (le p pG).2 (hW m (pos.sub WG) p hp)
  have amq : a < m q := by
    have := pos.mono a aG q qG aq
    rwa [fixP a (Finset.mem_insert_self _ _) aG] at this
  have high : ∃ x ∈ F, q ≤ m x := by
    by_contra h
    push Not at h
    exact noResp ⟨m, fun p hp r hr => pos.mono p (FG hp) r (FG hr),
      fun p hp l => fixP p (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, l⟩)) (FG hp),
      fun i _ hy => absurd (low _ hy) (lt_irrefl _), fun p hp => h p hp,
      fun k u v e inF => pos.keep k u v e fun i hi => ⟨FG (inF i hi).1, FG (inF i hi).2⟩⟩
  obtain ⟨x, xF, qmx⟩ := high
  have qx : q < x := by
    rcases lt_trichotomy q x with l | e | l
    · exact l
    · subst e
      exact absurd mq (not_lt.mpr qmx)
    · exact absurd ((le x (FG xF)).2.trans_lt l) (not_lt.mpr qmx)
  have row : Reach (m q) (m x) :=
    (pos.keep 0 _ _ (reach x qx (low x xF)) fun _ _ => ⟨qG, FG xF⟩).congr
      (fun _ _ => rfl) (fun _ _ => rfl)
  exact none (m q) amq mq (row.lower mq.le qmx)

/-- **Under `Meet`, if no point below `s` is a core point and every limit of points reaching it
below `s` is pinned, then every point below `s` is pinned.** -/
theorem pinDown_of_meet (meet : Meet Ω) {s : Ω} (noCore : ∀ q < s, ¬ Core q)
    (self : ∀ q < s, SelfReach q → Pin q) : ∀ q < s, Pin q := by
  intro q
  refine wellFounded_lt.induction (C := fun q => q < s → Pin q) q fun q ih qs => ?_
  by_cases sr : SelfReach q
  · exact self q qs sr
  by_cases ne : ∃ a, a < q
  · have far : ∃ a, a < q ∧ ∀ r, a < r → r < q → ¬ Reach r q := by
      by_contra h
      push Not at h
      exact sr ⟨ne, h⟩
    obtain ⟨a, aq, none⟩ := far
    exact pin_of_not_selfReach meet (fun p pq => ih p pq (pq.trans qs)) (noCore q qs) aq none
  · exact pin_of_isMin ne

theorem core_of_meet_low (meet : Meet Ω) {s : Ω} (low : Low s) (noCore : ∀ q < s, ¬ Core q)
    (self : ∀ q < s, SelfReach q → Pin q) : Core s :=
  core_of_low (pinDown_of_meet meet noCore self) low

/-! ### The diagram of a finite set, and what (a) gives -/

/-- The positive diagram of a finite nonempty set is a demand: all rows of every width on its
points.  Realizations of the diagram are the positive maps of the set. -/
theorem exists_diagram (G : Finset Ω) (hne : G.Nonempty) :
    ∃ (k : ℕ) (D : PosDemand (k + 1)) (e : Fin (k + 1) → Ω), Realizes D e ∧ (∀ i, e i ∈ G) ∧
      (∀ p ∈ G, ∃ i, e i = p) ∧
      ∀ w, Realizes D w → ∃ h : Ω → Ω, PosMap G h ∧ ∀ i, h (e i) = w i := by
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
  let e : Fin (k + 1) ↪o Ω := G.orderEmbOfFin hk
  have memG (i : Fin (k + 1)) : e i ∈ G := Finset.orderEmbOfFin_mem G hk i
  have surjG : ∀ p ∈ G, ∃ i : Fin (k + 1), e i = p := by
    intro p hp
    have hmem : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
    exact hmem
  let DG : PosDemand (k + 1) :=
    Finset.univ.filter (fun r : RowReq (k + 1) =>
      E r.1.1 (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
        (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2))
  have realE : Realizes DG e := ⟨e.strictMono, fun r hr => (Finset.mem_filter.mp hr).2⟩
  refine ⟨k, DG, e, realE, memG, surjG, fun w hw => ?_⟩
  let h : Ω → Ω := fun p => if hp : p ∈ G then w (surjG p hp).choose else p
  have he (i : Fin (k + 1)) : h (e i) = w i := by
    have hp : e i ∈ G := memG i
    simp only [h, dif_pos hp]
    rw [e.injective (surjG (e i) hp).choose_spec]
  have hmonoG : ∀ p ∈ G, ∀ q ∈ G, p < q → h p < h q := by
    intro p hp q hq pq
    obtain ⟨i, rfl⟩ := surjG p hp
    obtain ⟨j, rfl⟩ := surjG q hq
    rw [he i, he j]
    exact hw.1 (e.strictMono.lt_iff_lt.mp pq)
  have hkeepG : ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ G ∧ v i ∈ G) → E m (h ∘ u) (h ∘ v) := by
    intro m u v hE inG
    have mk : m < k + 1 := by
      let g : Fin (m + 1) → Fin (k + 1) :=
        fun i => (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose
      have ginj : Function.Injective g := by
        intro i j hij
        have eq1 := (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose_spec
        have eq2 := (surjG (u j.1) (inG j.1 (Nat.le_of_lt_succ j.2)).1).choose_spec
        have ueq : u i.1 = u j.1 := by rw [← eq1, ← eq2]; exact congrArg e hij
        by_contra hne'
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
        · exact (hE.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne ueq
        · exact (hE.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne ueq.symm
      simpa using Fintype.card_le_of_injective g ginj
    let φ : Fin (m + 1) → Fin (k + 1) :=
      fun i => (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose
    let ψ : Fin (m + 1) → Fin (k + 1) :=
      fun i => (surjG (v i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).2).choose
    have eφ (i : ℕ) (hi : i ≤ m) : e (φ ⟨i, Nat.lt_succ_of_le hi⟩) = u i :=
      (surjG (u i) (inG i hi).1).choose_spec
    have eψ (i : ℕ) (hi : i ≤ m) : e (ψ ⟨i, Nat.lt_succ_of_le hi⟩) = v i :=
      (surjG (v i) (inG i hi).2).choose_spec
    let r : RowReq (k + 1) := ⟨⟨m, mk⟩, (φ, ψ)⟩
    have hr : r ∈ DG := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
      refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
      · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eφ i hi).symm
      · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eψ i hi).symm
    refine (hw.2 r hr).congr (fun i hi => ?_) (fun i hi => ?_)
    · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
      rw [← eφ i hi, he]
    · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
      rw [← eψ i hi, he]
  exact ⟨h, ⟨hmonoG, hkeepG⟩, he⟩

/-- A pinned point is the least value of a coordinate of a demand without parameters: `Pin` is
`JointPinsStageOne.PinnedBelow`. -/
theorem pinnedBelow_of_pin {p : Ω} (h : Pin p) : PinnedBelow p := by
  obtain ⟨V, pV, least⟩ := h
  obtain ⟨k, D, e, he, -, surj, lift⟩ := exists_diagram V ⟨p, pV⟩
  obtain ⟨i, rfl⟩ := surj p pV
  refine ⟨k, D, i, ⟨e, he, rfl⟩, fun w hw => ?_⟩
  obtain ⟨g, pos, hg⟩ := lift w hw
  exact (least g pos).trans_eq (hg i)

theorem pin_iff_pinnedBelow {p : Ω} : Pin p ↔ PinnedBelow p :=
  ⟨pinnedBelow_of_pin, pin_of_pinnedBelow⟩

/-- (a) gives a least positive map of every finite set, in particular `Meet`. -/
theorem meet_of_plAll (pl : PLAll Ω) : Meet Ω := by
  classical
  intro G g hg
  rcases G.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, PosMap.id _, by simp⟩
  obtain ⟨k, D, e, he, eG, surj, lift⟩ := exists_diagram G hne
  obtain ⟨w, hw⟩ := pl k D ⟨e, he⟩
  obtain ⟨m, pos, hm⟩ := lift w hw.1
  refine ⟨m, pos, fun p hp => ?_⟩
  obtain ⟨i, rfl⟩ := surj p hp
  rw [hm i]
  exact ⟨hw.2 (g ∘ e) (he.map eG hg.mono hg.keep) i, hw.2 e he i⟩

/-- (a) gives copies below the identity with values below the first stage. -/
theorem low_stageOne_of_plAll (hreg : OmegaRegular Ω) (pl : PLAll Ω) :
    Low (iterCore hreg 1).1 := by
  classical
  intro G
  rcases G.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, PosMap.id _, by simp⟩
  obtain ⟨k, D, e, he, eG, surj, lift⟩ := exists_diagram G hne
  obtain ⟨w, hw⟩ := pl k D ⟨e, he⟩
  obtain ⟨m, pos, hm⟩ := lift w hw.1
  have top : LeastTop D (w (Fin.last k)) :=
    ⟨⟨w, hw.1, rfl⟩, fun u hu => hw.2 u hu (Fin.last k)⟩
  refine ⟨m, pos, fun p hp => ?_⟩
  obtain ⟨i, rfl⟩ := surj p hp
  rw [hm i]
  refine ⟨hw.2 e he i, ?_⟩
  have mem : w i ∈ Set.Iio (iterCore hreg 1).1 := by
    rw [Iio_iterCore_one_eq_leastTops hreg]
    exact Set.mem_iUnion.mpr ⟨⟨k, D⟩, w (Fin.last k), top, hw.1.1.monotone (Fin.le_last i)⟩
  exact mem

/-! ### At the first stage -/

theorem not_core_of_lt_stageOne (hreg : OmegaRegular Ω) {q : Ω} (h : q < (iterCore hreg 1).1) :
    ¬ Core q := fun core => (iterCore_le_core hreg core 1).not_gt h

/-- With every point below `S` pinned: `S = C` exactly when every finite set has a positive map
below the identity with values below `S`. -/
theorem stageOne_eq_coreLimit_iff_low (hreg : OmegaRegular Ω)
    (pins : ∀ p < (iterCore hreg 1).1, Pin p) :
    (iterCore hreg 1).1 = coreLimit hreg ↔ Low (iterCore hreg 1).1 := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rw [iterCore_eq_coreLimit_iff_core hreg 1]
  exact core_iff_low pins

/-- `Low S` is necessary for `S = C`, with no hypothesis. -/
theorem low_of_stageOne_eq_coreLimit (hreg : OmegaRegular Ω)
    (h : (iterCore hreg 1).1 = coreLimit hreg) : Low (iterCore hreg 1).1 := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  exact low_of_core ((iterCore_eq_coreLimit_iff_core hreg 1).mp h)

/-- The sufficient condition of `E-RESIDUAL.md`: (a) and (b) give `S = C`. -/
theorem stageOne_eq_coreLimit_of_least (hreg : OmegaRegular Ω) (a : PLAll Ω)
    (b : ∀ p < (iterCore hreg 1).1, ∃ (k : ℕ) (D : PosDemand k) (v : Fin k → Ω) (i : Fin k),
      PointwiseLeast D v ∧ v i = p) :
    (iterCore hreg 1).1 = coreLimit hreg :=
  (stageOne_eq_coreLimit_iff_low hreg fun p hp => by
    obtain ⟨k, D, v, i, pl, rfl⟩ := b p hp
    exact pin_of_pointwiseLeast pl i).mpr (low_stageOne_of_plAll hreg a)

/-- **Under (a), hypothesis (b) is needed only at limits of points that reach them.** -/
theorem stageOne_eq_coreLimit_of_selfReach (hreg : OmegaRegular Ω) (a : PLAll Ω)
    (self : ∀ q < (iterCore hreg 1).1, SelfReach q → Pin q) :
    (iterCore hreg 1).1 = coreLimit hreg :=
  (iterCore_eq_coreLimit_iff_core hreg 1).mpr
    (core_of_meet_low (meet_of_plAll a) (low_stageOne_of_plAll hreg a)
      (fun _ h => not_core_of_lt_stageOne hreg h) self)

/-- The same with the pinning notion of `JointPinsStageOne`. -/
theorem stageOne_eq_coreLimit_of_selfReach_pinnedBelow (hreg : OmegaRegular Ω) (a : PLAll Ω)
    (self : ∀ q < (iterCore hreg 1).1, SelfReach q → PinnedBelow q) :
    (iterCore hreg 1).1 = coreLimit hreg :=
  stageOne_eq_coreLimit_of_selfReach hreg a fun q hq sr => pin_of_pinnedBelow (self q hq sr)

/-! ### Rows closed under the pointwise minimum -/

theorem E_zero_meet {x y x' y' : ℕ → Ω} (h : E 0 x y) (h' : E 0 x' y') :
    E 0 (fun i => min (x i) (x' i)) (fun i => min (y i) (y' i)) := by
  have r : Reach (x 0) (y 0) := h.congr (fun i hi => by obtain rfl : i = 0 := by omega
                                                        rfl)
    (fun i hi => by obtain rfl : i = 0 := by omega
                    rfl)
  have r' : Reach (x' 0) (y' 0) := h'.congr (fun i hi => by obtain rfl : i = 0 := by omega
                                                            rfl)
    (fun i hi => by obtain rfl : i = 0 := by omega
                    rfl)
  have le := r.shape.le 0 le_rfl
  have le' := r'.shape.le 0 le_rfl
  have key : Reach (min (x 0) (x' 0)) (min (y 0) (y' 0)) := by
    rcases le_total (x 0) (x' 0) with l | l
    · rw [min_eq_left l]
      exact r.lower (le_min le (l.trans le')) (min_le_left _ _)
    · rw [min_eq_right l]
      exact r'.lower (le_min (l.trans le) le') (min_le_right _ _)
  exact key.congr (fun i hi => by obtain rfl : i = 0 := by omega
                                  rfl)
    (fun i hi => by obtain rfl : i = 0 := by omega
                    rfl)

theorem E_one_fixed_meet_aux {x y x' y' : ℕ → Ω} (h : E 1 x y) (h' : E 1 x' y')
    (e : x 0 = y 0) (e' : x' 0 = y' 0) (b : x 1 ≤ x' 1) :
    E 1 (fun i => min (x i) (x' i)) (fun i => min (y i) (y' i)) := by
  have x01 : x 0 < x 1 := h.shape.left 0 1 (by omega) le_rfl
  have y01 : y 0 < y 1 := h.shape.right 0 1 (by omega) le_rfl
  have x01' : x' 0 < x' 1 := h'.shape.left 0 1 (by omega) le_rfl
  have y01' : y' 0 < y' 1 := h'.shape.right 0 1 (by omega) le_rfl
  refine unfold_E.mpr ⟨⟨?_, ?_, fun i hi => min_le_min (h.shape.le i hi) (h'.shape.le i hi)⟩,
    fun F low => ?_⟩
  · intro i j ij j1
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact lt_min ((min_le_left _ _).trans_lt x01) ((min_le_right _ _).trans_lt x01')
  · intro i j ij j1
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact lt_min ((min_le_left _ _).trans_lt y01) ((min_le_right _ _).trans_lt y01')
  · have low' : ∀ p ∈ F, p < min (y 1) (y' 1) := low
    obtain ⟨f, r⟩ := h.respond F fun p hp => (low' p hp).trans_le (min_le_left _ _)
    refine ⟨f, r.mono, fun p hp l => r.fix p hp (lt_of_lt_of_le l (min_le_left _ _)), ?_, ?_,
      r.keep⟩
    · intro i hi hy
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · have hy' : min (x 0) (x' 0) ∈ F := by
          have : min (y 0) (y' 0) ∈ F := hy
          rwa [← e, ← e'] at this
        have goal : f (min (x 0) (x' 0)) = min (x 0) (x' 0) := by
          rcases (min_le_left (x 0) (x' 0)).eq_or_lt with q | q
          · rw [q] at hy' ⊢
            have := r.pin 0 (by omega) (e ▸ hy')
            rwa [← e] at this
          · exact r.fix _ hy' q
        show f (min (y 0) (y' 0)) = min (x 0) (x' 0)
        rw [← e, ← e']
        exact goal
      · exact absurd (low' _ hy) (lt_irrefl _)
    · intro p hp
      show f p < min (x 1) (x' 1)
      rw [min_eq_left b]
      exact r.bound p hp

/-- **Rows of width zero, and rows of width one with a fixed first pin, are closed under the
pointwise minimum of two instances.** -/
theorem E_flat_meet {n : ℕ} {x y x' y' : ℕ → Ω} (h : E n x y) (h' : E n x' y')
    (flat : n = 0 ∨ (n = 1 ∧ x 0 = y 0 ∧ x' 0 = y' 0)) :
    E n (fun i => min (x i) (x' i)) (fun i => min (y i) (y' i)) := by
  rcases flat with rfl | ⟨rfl, e, e'⟩
  · exact E_zero_meet h h'
  rcases le_total (x 1) (x' 1) with b | b
  · exact E_one_fixed_meet_aux h h' e e' b
  · exact (E_one_fixed_meet_aux h' h e' e b).congr (fun i _ => min_comm _ _)
      (fun i _ => min_comm _ _)

/-- A demand all of whose rows have width zero, or width one with the same first point on both
sides. -/
def Flat {k : ℕ} (D : PosDemand k) : Prop :=
  ∀ r ∈ D, r.1.1 = 0 ∨
    (r.1.1 = 1 ∧ r.2.1 ⟨0, Nat.succ_pos _⟩ = r.2.2 ⟨0, Nat.succ_pos _⟩)

theorem Flat.realizes_min {k : ℕ} {D : PosDemand k} (flat : Flat D) {v w : Fin k → Ω}
    (hv : Realizes D v) (hw : Realizes D w) : Realizes D (fun i => min (v i) (w i)) := by
  refine ⟨fun i j ij => lt_min ((min_le_left _ _).trans_lt (hv.1 ij))
    ((min_le_right _ _).trans_lt (hw.1 ij)), fun r hr => ?_⟩
  have zero (u : Fin k → Ω) (d : Ω) (φ : Fin (r.1.1 + 1) → Fin k) :
      padIdx u d φ 0 = u (φ ⟨0, Nat.succ_pos _⟩) := by
    simp only [padIdx, dif_pos (Nat.succ_pos _)]
  have key := E_flat_meet (hv.2 r hr) (hw.2 r hr) (by
    rcases flat r hr with z | ⟨o, fx⟩
    · exact Or.inl z
    · exact Or.inr ⟨o, by rw [zero, zero, fx], by rw [zero, zero, fx]⟩)
  refine key.congr (fun i hi => ?_) (fun i hi => ?_)
  · simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi)]
  · simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi)]

theorem exists_least_of_meet {k : ℕ} {P : (Fin k → Ω) → Prop}
    (hne : ∃ f, P f) (hmeet : ∀ f g, P f → P g → P (fun i => min (f i) (g i))) :
    ∃ f, P f ∧ ∀ g, P g → ∀ i, f i ≤ g i := by
  classical
  have localMin (i : Fin k) : ∃ f, P f ∧ ∀ g, P g → f i ≤ g i := by
    obtain ⟨g, hg⟩ := hne
    obtain ⟨x, ⟨f, hf, rfl⟩, hmin⟩ :=
      wellFounded_lt.has_min {x : Ω | ∃ f, P f ∧ f i = x} ⟨g i, g, hg, rfl⟩
    exact ⟨f, hf, fun g hg => not_lt.mp (hmin (g i) ⟨g, hg, rfl⟩)⟩
  choose w hw hwmin using localMin
  have aux (I : Finset (Fin k)) : ∃ f, P f ∧ ∀ g, P g → ∀ i ∈ I, f i ≤ g i := by
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨f, hf⟩ := hne
      exact ⟨f, hf, by simp⟩
    | insert i I _ ih =>
      obtain ⟨f, hf, hminf⟩ := ih
      refine ⟨_, hmeet f (w i) hf (hw i), fun g hg j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (min_le_right ..).trans (hwmin j g hg)
      · exact (min_le_left ..).trans (hminf g hg j hj)
  obtain ⟨f, hf, hB⟩ := aux Finset.univ
  exact ⟨f, hf, fun g hg i => hB g hg i (Finset.mem_univ i)⟩

/-- **Every realizable flat demand has a pointwise-least realization.** -/
theorem Flat.exists_pointwiseLeast {k : ℕ} {D : PosDemand k} (flat : Flat D)
    (h : ∃ v : Fin k → Ω, Realizes D v) : ∃ v : Fin k → Ω, PointwiseLeast D v :=
  exists_least_of_meet h fun _ _ hf hg => flat.realizes_min hf hg

end LogicUnity.CrossRepo.RoadELeast

#print axioms LogicUnity.CrossRepo.RoadELeast.core_iff_low
#print axioms LogicUnity.CrossRepo.RoadELeast.pin_of_not_selfReach
#print axioms LogicUnity.CrossRepo.RoadELeast.pinDown_of_meet
#print axioms LogicUnity.CrossRepo.RoadELeast.core_of_meet_low
#print axioms LogicUnity.CrossRepo.RoadELeast.exists_diagram
#print axioms LogicUnity.CrossRepo.RoadELeast.meet_of_plAll
#print axioms LogicUnity.CrossRepo.RoadELeast.low_stageOne_of_plAll
#print axioms LogicUnity.CrossRepo.RoadELeast.stageOne_eq_coreLimit_iff_low
#print axioms LogicUnity.CrossRepo.RoadELeast.low_of_stageOne_eq_coreLimit
#print axioms LogicUnity.CrossRepo.RoadELeast.stageOne_eq_coreLimit_of_least
#print axioms LogicUnity.CrossRepo.RoadELeast.stageOne_eq_coreLimit_of_selfReach
#print axioms LogicUnity.CrossRepo.RoadELeast.pin_iff_pinnedBelow
#print axioms LogicUnity.CrossRepo.RoadELeast.stageOne_eq_coreLimit_of_selfReach_pinnedBelow
#print axioms LogicUnity.CrossRepo.RoadELeast.E_flat_meet
#print axioms LogicUnity.CrossRepo.RoadELeast.Flat.realizes_min
#print axioms LogicUnity.CrossRepo.RoadELeast.Flat.exists_pointwiseLeast

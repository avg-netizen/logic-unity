import LogicUnity.CrossRepo.RoadCrossRootMainTrackFamilies
import LogicUnity.CrossRepo.RealizeOrbitSeparation

/-!
# Track A: the theorem that every common construction carries between the families

The rows of a pattern are tested on the names of a family with the definitions of A-R1672: the actor moves the
first name of the row and fixes every lower name of the family, and it sends each entry to the one that the
step requires. In every family with the laws the same tapes are realized, on marks and on all other names, with
one actor for each row or with one actor for a whole deck as well.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy RawBLPWellFormed
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison RealizeLaverLists
open RealizeTapeRecognition (Admitted read)
open RealizeOrbitTapes (OrbitTape)
open AppMixedSuffix (valid_bounded)

universe u v

/-! ### Rows on the names of a family -/

/-- x is the lowest name moved by the arrow c. -/
def Family.FirstMove (F : Family.{u}) (c : Code) (x : F.Name) : Prop :=
  ¬ F.same (F.act c x) x ∧ ∀ y, F.below y x → F.same (F.act c y) y

/-- The arrow c acts on the names xs as a row with step l. One and the same c serves all entries. -/
def Family.RowTest (F : Family.{u}) (c : Code) (xs : List F.Name) (l : ℕ) : Prop :=
  (∃ h : 0 < xs.length, F.FirstMove c xs[0]) ∧
    ∀ i (h : i+l < xs.length), F.same (F.act c (xs[i]'(by omega))) xs[i+l]

/-- The names π realize the tape G: they increase, and each row has an actor. -/
def Family.Holds (F : Family.{u}) (G : Pat) (π : ℕ → F.Name) : Prop :=
  Valid G ∧ (∀ i k, i < k → k < G.length+2 → F.below (π i) (π k)) ∧
    ∀ r ∈ G, ∃ c, F.RowTest c (r.1.map π) r.2

/-- One more actor visits all names of the tape in turn. -/
def Family.Traversed (F : Family.{u}) (G : Pat) (π : ℕ → F.Name) : Prop :=
  F.Holds G π ∧ ∃ c, F.RowTest c ((List.range (G.length+2)).map π) 1

variable {H : Leveled} {F : Family.{u}}

theorem point_mono (c : Code) : StrictMono (point H c) := (initial H).act_strictMono _

theorem point_fixed (c : Code) (n : ℕ) : point H c n = n ↔ n < index H c := by
  rw [← crit_build]
  refine ⟨fun h => ?_,(initial H).crit_fix _ _⟩
  by_contra! l
  have up (k : ℕ) (r : (initial H).crit (build H c) ≤ k) : k < point H c k := by
    induction k, r using Nat.le_induction with
    | base => exact (initial H).crit_lt _
    | succ k _ ih => exact (Nat.succ_le_of_lt ih).trans_lt (point_mono c (Nat.lt_succ_self k))
  exact (up n l).ne' h

theorem index_carry (w : List ℕ) (c : Code) : index H (carry w c) = slots H w (index H c) := by
  rw [← crit_build,build_carry,← crit_build]
  exact (self_match H).run_crit w (build H c)

/-- An arrow fixes exactly the names below its critical mark, in every family with the laws. -/
theorem Laws.fixed_iff (T : Laws H F) (c : Code) (x : F.Name) :
    F.same (F.act c x) x ↔ F.below x (F.mark (index H c)) := by
  obtain ⟨w,n,e⟩ := T.reached x
  have a : F.same (F.skips w (F.act c x)) (F.mark (point H (carry w c) n)) :=
    T.equiv.trans (T.skips_act w c x) (T.equiv.trans (T.act_same _ e) (T.mark_act _ _))
  have b := T.skips_mark w (index H c)
  rw [← T.skips_same w,← T.skips_below w]
  have p : F.same (F.skips w (F.act c x)) (F.skips w x) ↔ point H (carry w c) n = n := by
    rw [← T.mark_same]
    exact ⟨fun h => T.equiv.trans (T.equiv.symm a) (T.equiv.trans h e),
      fun h => T.equiv.trans a (T.equiv.trans h (T.equiv.symm e))⟩
  have q : F.below (F.skips w x) (F.skips w (F.mark (index H c))) ↔ n < slots H w (index H c) := by
    rw [← T.mark_below]
    exact ⟨T.below_same e b,T.below_same (T.equiv.symm e) (T.equiv.symm b)⟩
  rw [p,q,point_fixed,index_carry]

/-- The lowest name moved is always the critical mark. -/
theorem Laws.first_iff (T : Laws H F) (c : Code) (x : F.Name) :
    F.FirstMove c x ↔ F.same x (F.mark (index H c)) := by
  constructor
  · rintro ⟨m,l⟩
    rcases T.linear x (F.mark (index H c)) with h|h|h
    · exact (m ((T.fixed_iff c x).mpr h)).elim
    · exact h
    · exact (T.apart (T.equiv.refl _) ((T.fixed_iff c _).mp (l _ h))).elim
  intro h
  refine ⟨fun m => T.apart h ((T.fixed_iff c x).mp m),fun y l => ?_⟩
  exact (T.fixed_iff c y).mpr (T.below_same (T.equiv.refl _) h l)

/-- Finitely many names become marks under the same omissions. -/
theorem Laws.common (T : Laws H F) (π : ℕ → F.Name) (N : ℕ) :
    ∃ (w : List ℕ) (d : ℕ → ℕ), ∀ i < N, F.same (F.skips w (π i)) (F.mark (d i)) := by
  induction N with
  | zero => exact ⟨[],id,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨w,d,h⟩ := ih
    obtain ⟨v,n,e⟩ := T.reached (π N)
    let A := (JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces.joinWords w v).1
    let B := (JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces.joinWords w v).2
    refine ⟨A ++ w,fun i => if i = N then slots H B n else slots H A (d i),fun i l => ?_⟩
    rw [F.skips_append]
    dsimp only
    by_cases t : i = N
    · subst t
      rw [if_pos rfl]
      exact T.equiv.trans (T.join w v _) (T.equiv.trans ((T.skips_same _ _ _).mpr e) (T.skips_mark _ _))
    rw [if_neg t]
    exact T.equiv.trans ((T.skips_same _ _ _).mpr (h i (by omega))) (T.skips_mark _ _)

/-- A row on names becomes a row on critical points. The omissions are applied to the names and to the one
actor of the row. -/
theorem Laws.row_iff (T : Laws H F) {w : List ℕ} {π : ℕ → F.Name} {d : ℕ → ℕ} (c : Code) (xs : List ℕ)
    (h : ∀ i ∈ xs, F.same (F.skips w (π i)) (F.mark (d i))) (l : ℕ) :
    F.RowTest c (xs.map π) l ↔ RowActs (initial H) (build H (carry w c)) (xs.map d) l := by
  have first (i : ℕ) (m : i ∈ xs) : F.FirstMove c (π i) ↔ (initial H).crit (build H (carry w c)) = d i := by
    rw [T.first_iff,crit_build,index_carry,← T.skips_same w,eq_comm,← T.mark_same]
    have b := T.skips_mark w (index H c)
    exact ⟨fun k => T.equiv.trans (T.equiv.symm (h i m)) (T.equiv.trans k b),
      fun k => T.equiv.trans (h i m) (T.equiv.trans k (T.equiv.symm b))⟩
  have move (i k : ℕ) (m : i ∈ xs) (n : k ∈ xs) :
      F.same (F.act c (π i)) (π k) ↔ (initial H).act (build H (carry w c)) (d i) = d k := by
    change _ ↔ point H (carry w c) (d i) = d k
    rw [← T.skips_same w,← T.mark_same]
    have b : F.same (F.skips w (F.act c (π i))) (F.mark (point H (carry w c) (d i))) :=
      T.equiv.trans (T.skips_act w c _) (T.equiv.trans (T.act_same _ (h i m)) (T.mark_act _ _))
    exact ⟨fun k' => T.equiv.trans (T.equiv.symm b) (T.equiv.trans k' (h k n)),
      fun k' => T.equiv.trans b (T.equiv.trans k' (T.equiv.symm (h k n)))⟩
  unfold Family.RowTest RowActs
  simp only [List.length_map,List.getElem_map]
  refine and_congr (exists_congr fun p => first _ (List.getElem_mem _)) ?_
  exact forall_congr' fun i => forall_congr' fun p => move _ _ (List.getElem_mem _) (List.getElem_mem _)

theorem gamma_initial (n : ℕ) : RealizeAbstractTables.gamma (initial H) (root H) n = n := by
  have h := crit_build H (numeral n)
  rw [index_numeral] at h
  rw [← h]
  conv_rhs => rw [build,numeral,eval_pure]
  rw [h]
  rfl

theorem row_gamma (xs : List ℕ) : xs.map (RealizeAbstractTables.gamma (initial H) (root H)) = xs := by
  rw [show RealizeAbstractTables.gamma (initial H) (root H) = id from funext gamma_initial,List.map_id]

theorem reading (N : ℕ) (d : ℕ → ℕ) {i : ℕ} (l : i < N) : read ((List.range N).map d) i = d i := by
  rw [show ∀ xs k, read xs k = xs.getD k 0 from fun _ _ => rfl,List.getD_eq_getElem _ _ (by simpa using l),List.getElem_map,
    List.getElem_range]

theorem Laws.holds_chart (T : Laws H F) {G : Pat} {π : ℕ → F.Name} (h : F.Holds G π) {w : List ℕ}
    {d : ℕ → ℕ} (e : ∀ i < G.length+2, F.same (F.skips w (π i)) (F.mark (d i))) :
    Admitted G ((List.range (G.length+2)).map d) := by
  apply (RealizeTapeRecognition.generated (root H) (envelope_laws H) G _).mpr
  refine ⟨h.1,by simp,?_,fun r m => ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i k p q l
    rw [List.mem_range] at p q
    apply (T.mark_below _ _).mp
    exact T.below_same (e i p) (e k q) ((T.skips_below w _ _).mpr (h.2.1 i k l q))
  obtain ⟨c,t⟩ := h.2.2 r m
  have b : ∀ i ∈ r.1, i < G.length+2 := fun i u => Nat.lt_succ_of_le (valid_bounded h.1 r m i u)
  refine ⟨carry w c,?_⟩
  have k := (T.row_iff c r.1 (fun i u => e i (b i u)) r.2).mp t
  have f : r.1.map (RealizeAbstractTables.gamma (initial H) (root H) ∘
      read ((List.range (G.length+2)).map d)) = r.1.map d := by
    apply List.map_congr_left
    intro i u
    rw [Function.comp_apply,gamma_initial,reading _ _ (b i u)]
  rw [f]
  exact k

theorem Laws.chart_holds (T : Laws H F) {G : Pat} {xs : List ℕ} (h : Admitted G xs) :
    F.Holds G (F.mark ∘ read xs) := by
  have g := (RealizeTapeRecognition.generated (root H) (envelope_laws H) G xs).mp h
  refine ⟨h.valid,fun i k l m => (T.mark_below _ _).mpr ?_,fun r m => ?_⟩
  · have p := List.pairwise_iff_getElem.mp h.sorted i k (by rw [h.length]; omega) (by rw [h.length]; omega) l
    rwa [show ∀ xs k, read xs k = xs.getD k 0 from fun _ _ => rfl,
      show ∀ xs k, read xs k = xs.getD k 0 from fun _ _ => rfl,List.getD_eq_getElem _ _ (by rw [h.length]; omega),
      List.getD_eq_getElem _ _ (by rw [h.length]; omega)]
  obtain ⟨c,t⟩ := g.2.2.2 r m
  refine ⟨c,(T.row_iff (w := []) (d := read xs) c r.1 (fun i _ => T.equiv.refl _) r.2).mpr ?_⟩
  have f : r.1.map (RealizeAbstractTables.gamma (initial H) (root H) ∘ read xs) = r.1.map (read xs) :=
    List.map_congr_left fun i _ => gamma_initial _
  rwa [f] at t

/-- **Transport.** In every family with the laws, exactly the tapes with an admitted finite chart are
realized. The names may be any names of the family, not only marks. -/
theorem Laws.realized (T : Laws H F) (G : Pat) : (∃ π, F.Holds G π) ↔ ∃ xs, Admitted G xs := by
  constructor
  · rintro ⟨π,h⟩
    obtain ⟨w,d,e⟩ := T.common π (G.length+2)
    exact ⟨_,T.holds_chart h e⟩
  rintro ⟨xs,h⟩
  exact ⟨_,T.chart_holds h⟩

/-- The same with one actor for all names of the tape. -/
theorem Laws.traversed (T : Laws H F) (G : Pat) : (∃ π, F.Traversed G π) ↔ ∃ xs, OrbitTape G xs := by
  constructor
  · rintro ⟨π,h,c,t⟩
    obtain ⟨w,d,e⟩ := T.common π (G.length+2)
    refine ⟨_,T.holds_chart h e,(RealizeRowSolver.witness_code_iff (root H) (envelope_laws H) _ _).mpr
      ⟨carry w c,?_⟩⟩
    rw [row_gamma]
    exact (T.row_iff c _ (fun i u => e i (List.mem_range.mp u)) 1).mp t
  rintro ⟨xs,h,t⟩
  obtain ⟨c,t⟩ := (RealizeRowSolver.witness_code_iff (root H) (envelope_laws H) _ _).mp t
  rw [row_gamma] at t
  refine ⟨_,T.chart_holds h,c,(T.row_iff (w := []) (d := read xs) c _ (fun i _ => T.equiv.refl _) 1).mpr ?_⟩
  have f : (List.range (G.length+2)).map (read xs) = xs := RealizeObservers.positions_read h.length
  rw [f]
  exact t

/-- Two families with the laws realize the same tapes. -/
theorem Laws.transfer {F' : Family.{v}} (T : Laws H F) (T' : Laws H F') (G : Pat) :
    ((∃ π, F.Holds G π) ↔ ∃ π, F'.Holds G π) ∧ ((∃ π, F.Traversed G π) ↔ ∃ π, F'.Traversed G π) :=
  ⟨(T.realized G).trans (T'.realized G).symm,(T.traversed G).trans (T'.traversed G).symm⟩

/-- **One actor for several places is a demand of its own.** On the marks `pins` each row of the tape
`RealizeOrbitSeparation.tape` has an actor, and no single actor visits all of them. So a common construction
has to preserve which entries share an actor. -/
theorem Laws.shared_actor (T : Laws H F) :
    F.Holds RealizeOrbitSeparation.tape (F.mark ∘ read RealizeOrbitSeparation.pins) ∧
      ¬ F.Traversed RealizeOrbitSeparation.tape (F.mark ∘ read RealizeOrbitSeparation.pins) := by
  have s := RealizeOrbitSeparation.separated
  refine ⟨T.chart_holds s.1,fun ⟨_,c,t⟩ => s.2 ⟨s.1,?_⟩⟩
  apply (RealizeRowSolver.witness_code_iff (root H) (envelope_laws H) _ _).mpr
  refine ⟨c,?_⟩
  rw [row_gamma]
  have k := (T.row_iff (w := []) (d := read RealizeOrbitSeparation.pins) c _
    (fun i _ => T.equiv.refl _) 1).mp t
  have f : (List.range (RealizeOrbitSeparation.tape.length+2)).map (read RealizeOrbitSeparation.pins) =
      RealizeOrbitSeparation.pins := RealizeObservers.positions_read s.1.length
  rw [f] at k
  exact k

/-- For the idempotents the tests are those of A-R1672. -/
theorem idempotents_holds (G : Pat) :
    (∃ π, (idempotents H).Holds G π) ↔ ∃ π, RealizeObservers.Holds G π :=
  ((idempotents_laws H).realized G).trans (RealizeObservers.realization G).symm

end LogicUnity.CrossRepo.MainTrack

#print axioms LogicUnity.CrossRepo.MainTrack.Laws.realized
#print axioms LogicUnity.CrossRepo.MainTrack.Laws.traversed
#print axioms LogicUnity.CrossRepo.MainTrack.Laws.shared_actor

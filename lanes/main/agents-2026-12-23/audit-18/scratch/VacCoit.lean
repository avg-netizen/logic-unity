import LogicUnity.CrossRepo.RoadCrossRootMainCoitCompare
/-! Audit 18: at which stages a frame already disagrees with itself. Not a library module. -/
set_option autoImplicit false
open Cardinal Ordinal Order Set
open LogicUnity.CrossRepo LogicUnity.CrossRepo.MainCoit SubtleOmega MixedIter
universe u
set_option linter.unusedSectionVars false
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) {I : Type u} [LinearOrder I] [WellFoundedLT I]
theorem empty_small {n : ℕ} (a : Fin n ↪o I) : ¬ Large U (fun _ => (∅ : Set Ω)) a := fun l => by
  obtain ⟨s, m⟩ := l.ne
  exact U.U.empty_notMem m
/-- At a stage with a last index (a successor stage) the frame of the identity alone disagrees with itself. -/
theorem self_last (m : I) (h : ∀ i, i ≤ m) : Disagree U (constFrame ∅) (constFrame ∅) I := by
  let a : Fin 1 ↪o I := OrderEmbedding.ofStrictMono (fun _ => m) fun x y l => by omega
  refine ⟨1, 1, fun s => Ioi (s 0), a, fun _ => ∅, a, ?_, ae_of_forall _ fun s => U.tail _, empty_small U a⟩
  ext o
  constructor
  · rintro ⟨p, q, -⟩
    exfalso
    rcases mem_constFrame U _ p with ⟨i, rfl⟩ | ⟨d, hd, -⟩
    · have : seed (uniform U I) m < seed (uniform U I) i := (lt_iff_ae _ _ _).mpr
        (((show AE (uniform U I) _ from q).inter ((val_seed (uniform U I) i).inter (val_seed (uniform U I) m))).mono fun s e => by
          obtain ⟨e1, e2, e3⟩ := e
          change val _ _ s < val _ _ s
          rw [show val _ (seed _ m) s = s m from e3]; exact e1)
      exact (this.trans_le ((seed_increasing (uniform U I)).monotone (h i))).false
    · exact hd
  · rintro ⟨p, q, -⟩
    obtain ⟨s, m⟩ := (show AE (uniform U I) _ from q).ne
    exact m.elim
/-- At the stage 0 too. -/
theorem self_zero [IsEmpty I] : Disagree U (constFrame ∅) (constFrame ∅) I := by
  refine ⟨0, 0, fun _ => univ, noArg, fun _ => ∅, noArg, ?_, ae_of_forall _ fun _ => Filter.univ_mem, empty_small U _⟩
  have e : ∀ p : (constFrame (∅ : Set Ω)).iter U I, False := fun p => by
    rcases mem_constFrame U _ p with ⟨i, -⟩ | ⟨d, hd, -⟩
    · exact isEmptyElim i
    · exact hd
  ext o
  exact ⟨fun ⟨p, _⟩ => (e p).elim, fun ⟨p, _⟩ => (e p).elim⟩
/-- At a limit stage no frame disagrees with itself: there `countable_stage_fails` speaks about two different frames. -/
theorem self_limit [Nonempty I] [NoMaxOrder I] (F : MainCoit.Frame Ω) : ¬ Disagree U F F I := by
  rintro ⟨n, m, S, a, T, b, e, l, nl⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ j ∈ Finset.univ.image a ∪ Finset.univ.image b, j < i := by
    obtain ⟨j, hj⟩ := (Finset.univ.image a ∪ Finset.univ.image b).exists_le
    obtain ⟨i, hi⟩ := exists_gt j
    exact ⟨i, fun k hk => (hj k hk).trans_lt hi⟩
  have ha : ∀ k, a k < i := fun k => hi _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ k)))
  have hb : ∀ k, b k < i := fun k => hi _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ k)))
  have q : F.pos U (F.seedAt U i) ∈ F.shadow U T b := e ▸ ⟨_, (seed_iff U S a ha).mpr l, rfl⟩
  obtain ⟨p, hp, ep⟩ := q
  obtain rfl : p = F.seedAt U i := typein_injective _ ep
  exact nl ((seed_iff U T b hb).mp hp)
/-- `initial_part` read literally ("the family of each iterate IS a level") gives the statement on the families. -/
theorem families {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ] {θ : Cardinal.{u}} (F : MainCoit.Frame Ω) (H : MainCoit.Frame Λ) (V : NormalMeasure Λ)
    (r : θ.IsRegular) (h : ℵ₀ < θ) (f : #F.fn < θ) (g : #H.fn < θ)
    (G : Set (Set Ordinal.{u}) → Set (Set Ordinal.{u}) → Set (Set Ordinal.{u})) {α β : Ordinal.{u}}
    (s : lev G (measured F U θ) α = named F U θ) (t : lev G (measured H V θ) β = named H V θ) (l : α ≤ β) :
    named F U θ ⊆ named H V θ := by
  have := (initial_part F U H V r h f g G s.subset t.subset l).1
  rwa [s, t] at this
/-- The hypothesis as it stands in the theorem holds for ANY two frames with G = ∅; the conclusion is then ∅ ⊆ ∅. -/
theorem always {θ : Cardinal.{u}} (F : MainCoit.Frame Ω) (N : Set (Set Ordinal.{u})) (α : Ordinal.{u}) : lev (fun _ _ => ∅) N α ⊆ named F U θ := by
  have : lev (fun _ _ => ∅) N α = ∅ := by
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      rw [lev]; simp only [union_empty, iUnion_eq_empty]
      exact fun β => ih β.1 β.2
  rw [this]; exact empty_subset _
#print axioms self_last
#print axioms self_limit

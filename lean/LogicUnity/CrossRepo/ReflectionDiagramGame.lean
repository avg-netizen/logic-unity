import Mathlib.SetTheory.Ordinal.Family

/-! The finite-map game behind a virtual elementary embedding.
This file knows nothing about forcing or syntax. It checks the
normal forms and restriction criteria for arbitrary positions. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramGame

universe u

structure Arena (S Q R : Type u) where
  legal : S → Prop
  move : S → Q → R → S

variable {S Q R : Type u}

inductive Losing (G : Arena S Q R) : S → Prop
  | illegal {s} : ¬ G.legal s → Losing G s
  | trapped {s} (q : Q) : (∀ r, Losing G (G.move s q r)) → Losing G s

def Supports (G : Arena S Q R) (W : Set S) : Prop :=
  ∀ s ∈ W, G.legal s ∧ ∀ q, ∃ r, G.move s q r ∈ W

theorem Supports.not_losing {G : Arena S Q R} {W : Set S} (H : Supports G W)
    {s : S} (hs : s ∈ W) : ¬ Losing G s := by
  intro lose
  induction lose with
  | illegal h => exact h (H _ hs).1
  | trapped q _ ih =>
    obtain ⟨r,hr⟩ := (H _ hs).2 q
    exact ih r hr

theorem not_losing_support (G : Arena S Q R) : Supports G {s | ¬ Losing G s} := by
  classical
  intro s hs
  change ¬ Losing G s at hs
  refine ⟨?_,?_⟩
  · by_contra h
    exact hs (Losing.illegal h)
  · intro q
    by_contra! bad
    exact hs (Losing.trapped q (fun r => Classical.not_not.mp (bad r)))

theorem not_losing_iff_supported (G : Arena S Q R) (s : S) :
    ¬ Losing G s ↔ ∃ W, Supports G W ∧ s ∈ W := by
  constructor
  · intro h
    exact ⟨_,not_losing_support G,h⟩
  · rintro ⟨_,h,hs⟩
    exact h.not_losing hs

/-- Follow a specified countable list of requests while keeping the
whole finite position. In the map game the union of the states
for an exhaustive enumeration is the resulting total map. -/
theorem Supports.play {G : Arena S Q R} {W : Set S} (H : Supports G W)
    {s : S} (hs : s ∈ W) (q : ℕ → Q) :
    ∃ X : ℕ → S, ∃ answers : ℕ → R,
      X 0 = s ∧ (∀ i, X i ∈ W ∧ G.legal (X i)) ∧
        ∀ i, X (i+1) = G.move (X i) (q i) (answers i) := by
  classical
  let response (i : ℕ) (x : W) := Classical.choose ((H _ x.prop).2 (q i))
  let next (i : ℕ) (x : W) : W :=
    ⟨G.move x.val (q i) (response i x),Classical.choose_spec ((H _ x.prop).2 (q i))⟩
  let path : ℕ → W := Nat.rec ⟨s,hs⟩ next
  exact ⟨fun i => (path i).val,fun i => response i (path i),rfl,
    fun i => ⟨(path i).prop,(H _ (path i).prop).1⟩,fun _ => rfl⟩

/-- Staged losing certificates use strictly earlier stages for every
answer. This takes care of limit stages without treating a rank
assignment as a predicate the restricting model already contains. -/
noncomputable def ByRank (G : Arena S Q R) (a : Ordinal.{u}) : S → Prop :=
  wellFounded_lt.fix (C := fun _ : Ordinal.{u} => S → Prop)
    (fun a prev s => ¬ G.legal s ∨
      ∃ q, ∀ r, ∃ b : Ordinal.{u}, ∃ hb : b < a, prev b hb (G.move s q r)) a

theorem byRank_iff (G : Arena S Q R) (a : Ordinal.{u}) (s : S) :
    ByRank G a s ↔ ¬ G.legal s ∨ ∃ q, ∀ r, ∃ b < a, ByRank G b (G.move s q r) := by
  unfold ByRank
  rw [WellFounded.fix_eq]
  simp only [exists_prop]

theorem losing_of_rank {G : Arena S Q R} {a : Ordinal.{u}} {s : S}
    (h : ByRank G a s) : Losing G s := by
  induction a using WellFoundedLT.induction generalizing s with
  | ind a ih =>
    rcases (byRank_iff G a s).1 h with illegal | ⟨q,H⟩
    · exact Losing.illegal illegal
    · exact Losing.trapped q fun r => by
        obtain ⟨b,ba,Hb⟩ := H r
        exact ih b ba Hb

theorem rank_of_losing {G : Arena S Q R} {s : S} (h : Losing G s) :
    ∃ a : Ordinal.{u}, ByRank G a s := by
  classical
  induction h with
  | illegal h => exact ⟨0,(byRank_iff ..).2 (Or.inl h)⟩
  | trapped q _ ih =>
    let f (r : R) := Classical.choose (ih r)
    let g (r : R) := f r + 1
    refine ⟨⨆ r, g r,(byRank_iff ..).2 (Or.inr ⟨q,?_⟩)⟩
    intro r
    exact ⟨f r,(lt_add_one (f r)).trans_le (Ordinal.le_iSup g r),Classical.choose_spec (ih r)⟩

private noncomputable def stage (G : Arena S Q R) (s : S) : Ordinal.{u} := by
  classical
  exact if h : Losing G s then wellFounded_lt.min {a | ByRank G a s} (rank_of_losing h) else 0

private theorem stage_has {G : Arena S Q R} {s : S} (h : Losing G s) :
    ByRank G (stage G s) s := by
  classical
  unfold stage
  rw [dif_pos h]
  exact (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)).prop_min
    (rank_of_losing h)

private theorem stage_le {G : Arena S Q R} {s : S} {a : Ordinal.{u}}
    (h : ByRank G a s) : stage G s ≤ a := by
  classical
  unfold stage
  rw [dif_pos (losing_of_rank h)]
  exact le_of_not_gt ((wellFounded_lt : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)).not_lt_min
    {b | ByRank G b s} h)

/-- A losing strategy certified by a well-founded comparison on
positions, with no requirement that rank ordinals be points of
the interpreting structure. -/
structure Obstruction (G : Arena S Q R) where
  marked : Set S
  below : S → S → Prop
  wf : WellFounded below
  trap : ∀ s ∈ marked, G.legal s → ∃ q, ∀ r, G.legal (G.move s q r) →
    G.move s q r ∈ marked ∧ below (G.move s q r) s

theorem Obstruction.losing {G : Arena S Q R} (O : Obstruction G) :
    ∀ s ∈ O.marked, Losing G s := by
  classical
  intro s
  induction s using O.wf.induction with
  | h s ih =>
    intro hs
    by_cases legal : G.legal s
    · obtain ⟨q,H⟩ := O.trap s hs legal
      apply Losing.trapped q
      intro r
      by_cases okay : G.legal (G.move s q r)
      · exact ih _ (H r okay).2 (H r okay).1
      · exact Losing.illegal okay
    · exact Losing.illegal legal

/-- Choose the **least** rejecting stage; an arbitrary rejecting
request need not decrease rank. -/
noncomputable def losing_obstruction (G : Arena S Q R) : Obstruction G where
  marked := {s | Losing G s}
  below := fun s t => stage G s < stage G t
  wf := InvImage.wf _ wellFounded_lt
  trap := by
    intro s hs good
    rcases (byRank_iff G (stage G s) s).1 (stage_has hs) with illegal | ⟨q,H⟩
    · exact False.elim (illegal good)
    · refine ⟨q,?_⟩
      intro r _
      obtain ⟨b,bs,h⟩ := H r
      exact ⟨losing_of_rank h,(stage_le h).trans_lt bs⟩

/-- Both outcomes have existential certificates: a closed family
of live positions or a rank-labelled obstruction. Incompatible
certificates cannot coexist even if issued in different models
sharing the actual arena and the indicated moves. -/
theorem losing_iff_obstructed (G : Arena S Q R) (s : S) :
    Losing G s ↔ ∃ O : Obstruction G, s ∈ O.marked := by
  constructor
  · intro h
    exact ⟨losing_obstruction G,h⟩
  · rintro ⟨O,h⟩
    exact O.losing s h

theorem supports_iff_no_obstruction (G : Arena S Q R) (s : S) :
    (∃ W, Supports G W ∧ s ∈ W) ↔ ¬ ∃ O : Obstruction G, s ∈ O.marked := by
  rw [← not_losing_iff_supported,losing_iff_obstructed]

/-- Substructures retain some positions and requests. The finite
move operation is inherited, not reinterpreted. -/
structure Cut (G : Arena S Q R) where
  positions : Set S
  queries : Set Q
  answers : Set R
  closed : ∀ s ∈ positions, ∀ q ∈ queries, ∀ r ∈ answers, G.move s q r ∈ positions

def Cut.arena {G : Arena S Q R} (C : Cut G) :
    Arena C.positions C.queries C.answers where
  legal := fun s => G.legal s.val
  move s q r := ⟨G.move s.val q.val r.val,C.closed _ s.prop _ q.prop _ r.prop⟩

theorem Cut.keeps_support {G : Arena S Q R} (C : Cut G) {W : Set S} (H : Supports G W)
    (follow : ∀ s ∈ C.positions, s ∈ W → ∀ q ∈ C.queries,
      ∃ r ∈ C.answers, G.move s q r ∈ W) :
    Supports C.arena {s | s.val ∈ W} := by
  intro s hs
  refine ⟨(H s.val hs).1,?_⟩
  intro q
  obtain ⟨r,hr,good⟩ := follow s.val s.prop hs q.val q.prop
  exact ⟨⟨r,hr⟩,good⟩

def Cut.obstruction {G : Arena S Q R} (C : Cut G) (O : Obstruction G)
    (traps : ∀ s ∈ C.positions, s ∈ O.marked → G.legal s → ∃ q ∈ C.queries,
      ∀ r ∈ C.answers, G.legal (G.move s q r) →
        G.move s q r ∈ O.marked ∧ O.below (G.move s q r) s) :
    Obstruction C.arena where
  marked := {s | s.val ∈ O.marked}
  below := fun s t => O.below s.val t.val
  wf := InvImage.wf _ O.wf
  trap := by
    intro s hs h
    obtain ⟨q,hq,H⟩ := traps s.val s.prop hs h
    exact ⟨⟨q,hq⟩,fun r hr => H r.val r.prop hr⟩

/-- If both one-move schemes are inherited, even a cut omitting most
requests or answers preserves the exact outcome at retained positions. -/
theorem Cut.outcome {G : Arena S Q R} (C : Cut G)
    (follow : ∀ s ∈ C.positions, ¬ Losing G s → ∀ q ∈ C.queries,
      ∃ r ∈ C.answers, ¬ Losing G (G.move s q r))
    (traps : ∀ s ∈ C.positions, s ∈ (losing_obstruction G).marked → G.legal s →
      ∃ q ∈ C.queries, ∀ r ∈ C.answers, G.legal (G.move s q r) →
        G.move s q r ∈ (losing_obstruction G).marked ∧
          (losing_obstruction G).below (G.move s q r) s)
    (s : C.positions) :
    Losing C.arena s ↔ Losing G s.val := by
  constructor
  · intro h
    by_contra global
    have support := C.keeps_support (not_losing_support G) follow
    exact support.not_losing (s := s) global h
  · intro h
    exact (C.obstruction (losing_obstruction G) traps).losing s h

/-- A cut may also change the names of its retained positions,
queries, and answers (for example by an ordinal collapse). -/
structure Reindex (G : Arena S Q R) {S' Q' R' : Type u} (H : Arena S' Q' R') where
  state : S' → S
  query : Q' → Q
  answer : R' → R
  legal : ∀ s, H.legal s ↔ G.legal (state s)
  commute : ∀ s q r, state (H.move s q r) = G.move (state s) (query q) (answer r)

theorem Reindex.outcome {G : Arena S Q R} {S' Q' R' : Type u} {H : Arena S' Q' R'}
    (C : Reindex G H)
    (follow : ∀ s, ¬ Losing G (C.state s) → ∀ q, ∃ r,
      ¬ Losing G (G.move (C.state s) (C.query q) (C.answer r)))
    (traps : ∀ s, C.state s ∈ (losing_obstruction G).marked → H.legal s →
      ∃ q, ∀ r, H.legal (H.move s q r) →
        G.move (C.state s) (C.query q) (C.answer r) ∈ (losing_obstruction G).marked ∧
        (losing_obstruction G).below (G.move (C.state s) (C.query q) (C.answer r)) (C.state s))
    (s : S') : Losing H s ↔ Losing G (C.state s) := by
  constructor
  · intro lose
    by_contra live
    have support : Supports H {s | ¬ Losing G (C.state s)} := by
      intro v hv
      refine ⟨(C.legal v).2 ((not_losing_support G (C.state v) (show ¬ Losing G (C.state v) from hv)).1),?_⟩
      intro q
      obtain ⟨r,hr⟩ := follow v hv q
      exact ⟨r,by change ¬ Losing G (C.state (H.move v q r)); rwa [C.commute]⟩
    exact support.not_losing (s := s) live lose
  · intro lose
    let O := losing_obstruction G
    let O' : Obstruction H := {
      marked := {s | C.state s ∈ O.marked}
      below := fun v w => O.below (C.state v) (C.state w)
      wf := InvImage.wf _ O.wf
      trap := by
        intro v hv hvL
        obtain ⟨q,hq⟩ := traps v hv hvL
        refine ⟨q,fun r hr => ?_⟩
        change C.state (H.move v q r) ∈ O.marked ∧ O.below (C.state (H.move v q r)) (C.state v)
        rw [C.commute]
        exact hq r hr }
    exact O'.losing s lose

theorem Reindex.outcome_of_surjective {G : Arena S Q R} {S' Q' R' : Type u}
    {H : Arena S' Q' R'} (C : Reindex G H)
    (queries : Function.Surjective C.query) (answers : Function.Surjective C.answer) (s : S') :
    Losing H s ↔ Losing G (C.state s) := by
  apply C.outcome
  · intro v hv q
    obtain ⟨r,hr⟩ := (not_losing_support G (C.state v) hv).2 (C.query q)
    obtain ⟨r',rfl⟩ := answers r
    exact ⟨r',hr⟩
  · intro v hv legal
    obtain ⟨q,hq⟩ := (losing_obstruction G).trap (C.state v) hv ((C.legal _).1 legal)
    obtain ⟨q',rfl⟩ := queries q
    refine ⟨q',fun r hr => hq (C.answer r) ?_⟩
    exact (C.commute v q' r) ▸ (C.legal _).1 hr

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramGame

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramGame.Cut.outcome

import LogicUnity.CrossRepo.RoadCrossRootMainTrackTests

/-!
# Track A: the statement for the four families

The four families of the project, as far as the library has arrows for them:

* patterns: the pins of the compiler for patterns of embeddings (A-R1629; not the relation structures of R₂),
* tables: the idempotents of the inverse limit of the Laver tables (A-R1671),
* idempotents: the idempotent ultrafilters on lists of words, with a finite level (A-R1671, A-R1672),
* dilators: the names of the critical predilator over the order ℕ (A-R1745).

`four_common` proves the statement `Common` for them from the totality of F alone. `four_same_iff` says that
the strong form is the same as one open question, `Limit.Exact` for the initial model: does each critical name
over ℕ equal a critical point?
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison RealizeLaverLists
open JointPinsRoom.Full

universe u v w

inductive Kind
  | patterns | tables | idempotents | dilators
  deriving DecidableEq

variable (H : Leveled)

/-- The four families. -/
noncomputable def four : Kind → Family.{0}
  | .patterns => pins (ops H) (root H)
  | .tables => tables H
  | .idempotents => idempotents H
  | .dilators => critical H

/-- The families that are given by finite tables. -/
noncomputable def three (k : {k : Kind // k ≠ .dilators}) : Family.{0} := four H k.val

theorem four_laws (k : Kind) : Laws H (four H k) := by
  cases k with
  | patterns => exact pins_laws H (envelope_laws H)
  | tables => exact tables_laws H
  | idempotents => exact idempotents_laws H
  | dilators => exact critical_laws H

/-- **The statement `Common` holds for the four families.** -/
theorem four_common : Common H (four H) := (common_iff H _).mpr (four_laws H)

/-- The common object is unique as far as the families see it: the maps into the critical names are unique. -/
theorem four_unique (k : Kind) : ∃! f, IsMap (four H k) (critical H) f := (laws_iff H _).mp (four_laws H k)

/-- The same tapes are realized in all four families, and in every other family with the laws. -/
theorem four_tapes (k l : Kind) (G : LogicUnity.TrackA.Raw.Pat) :
    ((∃ π, (four H k).Holds G π) ↔ ∃ π, (four H l).Holds G π) ∧
      ((∃ π, (four H k).Traversed G π) ↔ ∃ π, (four H l).Traversed G π) :=
  (four_laws H k).transfer (four_laws H l) G

variable {H}

/-! ### The strong form -/

/-- A map can be cancelled on the left of another map. -/
theorem IsMap.cancel {F : Family.{u}} {G : Family.{v}} {K : Family.{w}} {g : F.Name → K.Name}
    {q : G.Name → K.Name} {f : F.Name → G.Name} (T : Laws H K) (m : IsMap F K g) (p : IsMap G K q)
    (e : ∀ x, K.same (q (f x)) (g x)) : IsMap F G f := by
  have S := laws_of_map T p
  have s (x y : F.Name) : G.same (f x) (f y) ↔ F.same x y := by
    rw [← p.same,← m.same]
    exact ⟨fun h => T.equiv.trans (T.equiv.symm (e x)) (T.equiv.trans h (e y)),
      fun h => T.equiv.trans (e x) (T.equiv.trans h (T.equiv.symm (e y)))⟩
  have b (x y : F.Name) : G.below (f x) (f y) ↔ F.below x y := by
    rw [← p.below,← m.below]
    exact ⟨T.below_same (e x) (e y),T.below_same (T.equiv.symm (e x)) (T.equiv.symm (e y))⟩
  refine ⟨s,b,?_,?_,?_,?_,?_⟩
  · intro c x
    refine (p.same _ _).mp (T.equiv.trans (e _) (T.equiv.trans (m.act c x) ?_))
    exact T.equiv.trans (T.act_same c (T.equiv.symm (e x))) (T.equiv.symm (p.act c _))
  · intro i x
    refine (p.same _ _).mp (T.equiv.trans (e _) (T.equiv.trans (m.skip i x) ?_))
    exact T.equiv.trans (T.skip_same i (T.equiv.symm (e x))) (T.equiv.symm (p.skip i _))
  · intro n
    exact (p.same _ _).mp (T.equiv.trans (e _) (T.equiv.trans (m.mark n) (T.equiv.symm (p.mark n))))
  · intro x
    ext i
    rw [← p.supp,← m.supp,T.supp_iff,T.supp_iff]
    have t (a : ℕ) := T.skip_same a (e x)
    exact not_congr ⟨fun h => T.equiv.trans (T.equiv.symm (t _)) (T.equiv.trans h (t _)),
      fun h => T.equiv.trans (t _) (T.equiv.trans h (T.equiv.symm (t _)))⟩
  · intro x y z
    rw [S.fresh_iff,(laws_of_map T m).fresh_iff,s,s,b]

/-- Families in which every name is a mark are the same. -/
theorem same_of_marks {ι : Type v} {F : ι → Family.{u}} (T : ∀ i, Laws H (F i))
    (h : ∀ i x, ∃ n, (F i).same x ((F i).mark n)) : Same H F := by
  refine ⟨points H,points_laws H,fun i => ⟨fun x => (h i x).choose,?_,?_⟩⟩
  · refine IsMap.cancel (critical_laws H) (T i).into_map (points_map H) fun x => ?_
    have e := ((T i).into_map.same _ _).mpr (h i x).choose_spec
    exact ((critical_laws H).equiv.trans e ((T i).into_map.mark _)) |> (critical_laws H).equiv.symm
  · intro (n : ℕ)
    refine ⟨(F i).mark n,?_⟩
    exact (((T i).mark_same _ _).mp (h i ((F i).mark n)).choose_spec).symm

/-- **The open question.** Each critical name over ℕ is a critical point iff each family with the laws has
only marks. -/
theorem exact_iff : Limit.Exact (D := initial H) (root H) ↔
    ∀ F : Family.{0}, Laws H F → ∀ x, ∃ n, F.same x (F.mark n) := by
  rw [← Limit.onto_iff]
  constructor
  · intro h F T x
    obtain ⟨n,e⟩ := h (T.into x)
    exact ⟨n,(T.into_map.same _ _).mp (e.symm.trans (T.into_map.mark n).symm)⟩
  · intro h x
    obtain ⟨n,e⟩ := h _ (critical_laws H) x
    exact ⟨n,e.symm⟩

variable (H)

theorem pins_marks (c : (four H .patterns).Name) :
    ∃ n, (four H .patterns).same c ((four H .patterns).mark n) := by
  have m := pins_map H (j := root H) (envelope_laws H)
  exact ⟨index H c,(m.same _ _).mp (m.mark _).symm⟩

theorem tables_marks (p : (tables H).Name) : ∃ n, (tables H).same p ((tables H).mark n) := by
  obtain ⟨n,h⟩ := p.property
  exact ⟨n,Subtype.ext h⟩

theorem idempotents_marks (P : (idempotents H).Name) :
    ∃ n, (idempotents H).same P ((idempotents H).mark n) := by
  have m := idempotents_map H
  obtain ⟨n,h⟩ := tables_marks H ⟨_,idem_edge_of H P⟩
  exact ⟨n,(m.same _ _).mp (h.trans (m.mark n).symm)⟩

/-- **The strong form holds for patterns, tables and idempotents.** -/
theorem three_same : Same H (three H) := by
  refine same_of_marks (fun k => four_laws H k.val) ?_
  rintro ⟨k,h⟩ x
  cases k with
  | patterns => exact pins_marks H x
  | tables => exact tables_marks H x
  | idempotents => exact idempotents_marks H x
  | dilators => exact (h rfl).elim

/-- **The strong form for all four is exactly the open question.** -/
theorem four_same_iff : Same H (four H) ↔ Limit.Exact (D := initial H) (root H) := by
  constructor
  · rintro ⟨T,L,h⟩
    apply (Limit.onto_iff (D := initial H) (root H)).mp
    intro y
    obtain ⟨f,m,-⟩ := h .dilators
    obtain ⟨g,k,o⟩ := h .patterns
    obtain ⟨c,e⟩ := o (f y)
    obtain ⟨n,t⟩ := pins_marks H c
    refine ⟨n,Eq.symm ((m.same y _).mp ?_)⟩
    refine L.equiv.trans (L.equiv.symm e) (L.equiv.trans ((k.same _ _).mpr t) ?_)
    exact L.equiv.trans (k.mark n) (L.equiv.symm (m.mark n))
  · intro h
    exact same_of_marks (four_laws H) fun k x => exact_iff.mp h _ (four_laws H k) x

/-! ### Too weak? -/

/-- The laws are not satisfied for trivial reasons: a family with one name does not have them. -/
theorem one_name_fails {F : Family.{u}} (h : ∀ x y, F.same x y) : ¬ Laws H F := fun T =>
  absurd ((T.mark_same 0 1).mp (h _ _)) (by decide)

/-- What the laws do not see: the critical points of any algebra with Laver's laws on a well-order, for
example of any mover of a rank, form the same family as those of the initial model. -/
theorem movers_same {α : Type} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra.{0,w} α}
    {C : ComposeLaws E} {j : E.A} (L : Laver E C) :
    Same H (fun b : Bool => if b then ordinals H j L else points H) := by
  refine same_of_marks (fun b => ?_) (fun b => ?_)
  · cases b
    · exact points_laws H
    · exact ordinals_laws H L
  · cases b
    · exact fun (n : ℕ) => ⟨n,rfl⟩
    · rintro ⟨_,n,rfl⟩
      exact ⟨n,rfl⟩

/-! ### Product tails -/

section
open RealizeProducts RealizeLaverLimit RealizeObservers
attribute [local instance] Ultrafilter.semigroup

/-- A sequence of words that takes the index n again and again has a name of the n-th mark on its product
tails. -/
theorem tail_name {f : ℕ → Code} {n : ℕ} (h : ∀ m, ∃ i ≥ m, index H (f i) = n) :
    ∃ P : (idempotents H).Name, Tails (packets f) P.val ∧ (idempotents H).same P ((idempotents H).mark n) := by
  obtain ⟨P,a,b,c⟩ := (finite_spectrum H f n).mpr h
  refine ⟨⟨P,RealizeObservers.proper_iff.mpr ⟨n,a,c⟩⟩,b,?_⟩
  have m := idempotents_map H
  exact (m.same _ _).mp ((Subtype.ext c).trans (m.mark n).symm)

/-- If the indices grow strictly, the product tails contain idempotents, and none of them is a name. So the
tails of one sequence are a part of the family of idempotents and not a family. -/
theorem tail_no_name {f : ℕ → Code} (b : StrictMono (index H ∘ f)) :
    (∃ P, FreeIdem P ∧ Tails (packets f) P) ∧
      ∀ P : (idempotents H).Name, ¬ Tails (packets f) P.val := by
  refine ⟨?_,fun P t => P.property.2 (Tails.growing H t b)⟩
  obtain ⟨P,h,t,_⟩ := at_infinity H b
  exact ⟨P,h,t⟩

end

end LogicUnity.CrossRepo.MainTrack

#print axioms LogicUnity.CrossRepo.MainTrack.four_common
#print axioms LogicUnity.CrossRepo.MainTrack.four_unique
#print axioms LogicUnity.CrossRepo.MainTrack.four_tapes
#print axioms LogicUnity.CrossRepo.MainTrack.exact_iff
#print axioms LogicUnity.CrossRepo.MainTrack.three_same
#print axioms LogicUnity.CrossRepo.MainTrack.four_same_iff
#print axioms LogicUnity.CrossRepo.MainTrack.movers_same
#print axioms LogicUnity.CrossRepo.MainTrack.tail_name
#print axioms LogicUnity.CrossRepo.MainTrack.tail_no_name

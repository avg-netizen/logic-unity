import LogicUnity.CrossRepo.ReflectionDiagramVirtual
import Mathlib.ModelTheory.Encoding

/-! Exact restriction of the capped elementary-map game. The closure
conditions specify the elementary witnesses and the two one-move
schemes. No ordinal witnesses for the losing rank need be included. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual

open FirstOrder FirstOrder.Language DiagramRecursion DiagramGame DiagramElementaryGame
open ReflectionCompletion.ShapedFacts

variable {Ω : Type*} [LinearOrder Ω]

def induced (R : Data Ω) (A : Set Ω) : Data A := fun xs l => R (xs.map Subtype.val) l

def pointIn {A : Set Ω} {d : A} (x : Point d) : Point d.val :=
  ⟨x.val.val,x.prop⟩

/-- On a retained cap the clipped relational language is literally the
induced language, prior to any canonical-recursion agreement. -/
def viewIn (R : Data Ω) {A : Set Ω} (d : A) (mode : Bool) :
    @Embedding DiagramLanguage.language (Point d) (Point d.val)
      (DiagramLanguage.structureOf (view (induced R A) d mode))
      (DiagramLanguage.structureOf (view R d.val mode)) := by
  letI := DiagramLanguage.structureOf (view (induced R A) d mode)
  letI := DiagramLanguage.structureOf (view R d.val mode)
  refine ⟨⟨pointIn,fun x y h => by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : Point d.val => z.val) h⟩,?_,?_⟩
  · intro _ f _
    exact Empty.elim f
  · intro n s x
    cases s with
    | lt => rfl
    | row n l =>
      change view R d.val mode (List.ofFn (pointIn ∘ x)) l ↔
        view (induced R A) d mode (List.ofFn x) l
      rw [← List.map_ofFn]
      simp only [view, induced, List.map_map, Function.comp_def, pointIn, List.forall_mem_map]
      rfl

/-- State the bounded-view Tarski–Vaught operations without naming any
expanded predicate family in Lean's first-order syntax. -/
def ViewClosed (R : Data Ω) (A : Set Ω) : Prop :=
  ∀ (d : A) (mode : Bool),
    letI := DiagramLanguage.structureOf (view R d.val mode)
    ∀ (n : ℕ) (φ : DiagramLanguage.language.BoundedFormula Empty (n+1))
      (x : Fin n → Point d) (a : Point d.val),
      φ.Realize default (Fin.snoc (pointIn ∘ x) a) →
        ∃ b : Point d, φ.Realize default (Fin.snoc (pointIn ∘ x) (pointIn b))

noncomputable def viewElementary {R : Data Ω} {A : Set Ω} (H : ViewClosed R A)
    (d : A) (mode : Bool) :
    @ElementaryEmbedding DiagramLanguage.language (Point d) (Point d.val)
      (DiagramLanguage.structureOf (view (induced R A) d mode))
      (DiagramLanguage.structureOf (view R d.val mode)) := by
  letI := DiagramLanguage.structureOf (view (induced R A) d mode)
  letI := DiagramLanguage.structureOf (view R d.val mode)
  exact (viewIn R d mode).toElementaryEmbedding (H d mode)

noncomputable def upperGame (R : Data Ω) {A : Set Ω} (a e c : A) (xs : List A) (l : ℕ) (mode : Bool) :=
  request (view R e.val mode) (view R c.val mode) a.val (xs.map Subtype.val) l

noncomputable def lowerGame (R : Data Ω) {A : Set Ω} (a e c : A) (xs : List A) (l : ℕ) (mode : Bool) :=
  request (view (induced R A) e mode) (view (induced R A) c mode) a xs l

def liftPos {A : Set Ω} {e c : A} (s : Position (Point e) (Point c)) :
    Position (Point e.val) (Point c.val) := s.map (fun p => (pointIn p.1,pointIn p.2))

private theorem allowed_pointIn_iff {A : Set Ω} {e c : A} (a : A) (xs : List A)
    (l : ℕ) (x : Point e) (y : Point c) :
    allowed a xs l x y ↔ allowed a.val (xs.map Subtype.val) l (pointIn x) (pointIn y) := by
  constructor
  · rintro ⟨fix,row,cap⟩
    refine ⟨fun h => congrArg Subtype.val (fix h),?_,fun h => congrArg Subtype.val (cap (Subtype.ext h))⟩
    intro i z hx hz
    rw [List.getElem?_map] at hx hz
    have ex : xs[i]? = some x.val := by
      cases eq : xs[i]? with
      | none => simp [eq] at hx
      | some w =>
        have h : some w.val = some x.val.val := by
          change ((xs[i]?).map Subtype.val) = some x.val.val at hx
          rw [eq,Option.map_some] at hx
          exact hx
        exact congrArg some (Subtype.ext (Option.some.inj h))
    cases eq : xs[i+l]? with
    | none => simp [eq] at hz
    | some w =>
      have wz : w.val = z := Option.some.inj (by simpa only [eq,Option.map_some] using hz)
      exact (congrArg Subtype.val (row i w ex eq)).trans wz
  · rintro ⟨fix,row,cap⟩
    refine ⟨fun h => Subtype.ext (fix h),?_,fun h => Subtype.ext (cap (congrArg Subtype.val h))⟩
    intro i z hx hz
    apply Subtype.ext
    apply row i z.val
    · simp [pointIn,hx]
    · simp [hz]

/-- Restricting the source and target caps preserves the exact legal
positions, including the entire fixed lower cut and the final cap pin. -/
theorem legal_cut_iff {R : Data Ω} {A : Set Ω} (H : ViewClosed R A)
    (a e c : A) (xs : List A) (l : ℕ) (mode : Bool) (s : Position (Point e) (Point c)) :
    (lowerGame R a e c xs l mode).legal s ↔ (upperGame R a e c xs l mode).legal (liftPos s) := by
  letI := DiagramLanguage.structureOf (view (induced R A) e mode)
  letI := DiagramLanguage.structureOf (view (induced R A) c mode)
  letI := DiagramLanguage.structureOf (view R e.val mode)
  letI := DiagramLanguage.structureOf (view R c.val mode)
  have eq : allowed (e := e) (c := c) a xs l =
      fun x y => allowed a.val (xs.map Subtype.val) l (pointIn x) (pointIn y) := by
    funext x y
    exact propext (allowed_pointIn_iff a xs l x y)
  change Legal DiagramLanguage.language (allowed a xs l) s ↔ _
  rw [eq]
  exact legal_lift_iff (viewElementary H e mode) (viewElementary H c mode)
    (allowed a.val (xs.map Subtype.val) l) s

def Closed (R : Data Ω) (A : Set Ω) : Prop :=
  ViewClosed R A ∧
  ∀ (a e c : A) (xs : List A) (l : ℕ) (mode : Bool),
    let G := upperGame R a e c xs l mode
    (∀ s : Position (Point e) (Point c), ¬ Losing G (liftPos s) → ∀ q : Point e,
      ∃ r : Point c, ¬ Losing G (G.move (liftPos s) (pointIn q) (pointIn r))) ∧
    (∀ s : Position (Point e) (Point c), liftPos s ∈ (losing_obstruction G).marked →
      G.legal (liftPos s) → ∃ q : Point e, ∀ r : Point c,
        G.legal (G.move (liftPos s) (pointIn q) (pointIn r)) →
          G.move (liftPos s) (pointIn q) (pointIn r) ∈ (losing_obstruction G).marked ∧
            (losing_obstruction G).below (G.move (liftPos s) (pointIn q) (pointIn r)) (liftPos s))

theorem test_cut_iff {R : Data Ω} {A : Set Ω} (H : Closed R A)
    (a e c : A) (xs : List A) (l : ℕ) (mode : Bool) :
    Test (view (induced R A) e mode) (view (induced R A) c mode) a xs l ↔
      Test (view R e.val mode) (view R c.val mode) a.val (xs.map Subtype.val) l := by
  let C : Reindex (upperGame R a e c xs l mode) (lowerGame R a e c xs l mode) := {
    state := liftPos
    query := pointIn
    answer := pointIn
    legal := legal_cut_iff H.1 a e c xs l mode
    commute _ _ _ := rfl }
  apply not_congr
  apply C.outcome (H.2 a e c xs l mode).1
  intro s hs legal
  obtain ⟨q,hq⟩ := (H.2 a e c xs l mode).2 s hs ((C.legal s).1 legal)
  refine ⟨q,fun r hr => hq r ?_⟩
  exact (C.commute s q r) ▸ (C.legal _).1 hr

theorem candidate_cut_iff {R : Data Ω} {A : Set Ω} (H : Closed R A)
    (c : A) (xs : List A) (l : ℕ) (mode : Bool) :
    Candidate (induced R A) c xs l mode ↔ Candidate R c.val (xs.map Subtype.val) l mode := by
  have shape : Shape xs l ↔ Shape (xs.map Subtype.val) l := by
    simp only [Shape,List.pairwise_map,List.length_map]
    rfl
  have len : (xs.map Subtype.val).length = xs.length := List.length_map _
  constructor
  · rintro ⟨s,n,a,e,ha,he,ec,test⟩
    refine ⟨shape.mp s,by simpa only [len],a.val,e.val,?_ ,?_ ,ec,(test_cut_iff H a e c xs l mode).mp test⟩
    · rw [List.head?_map,ha]
      rfl
    · rw [len,List.getElem?_map,he]
      rfl
  · rintro ⟨s,n,a,e,ha,he,ec,test⟩
    rw [List.head?_map] at ha
    rw [len,List.getElem?_map] at he
    cases head : xs.head? with
    | none => simp [head] at ha
    | some a' =>
      cases roof : xs[xs.length - 1 - l]? with
      | none => simp [roof] at he
      | some e' =>
        have aa : a'.val = a := Option.some.inj (by simpa only [head,Option.map_some] using ha)
        have ee : e'.val = e := Option.some.inj (by simpa only [roof,Option.map_some] using he)
        subst a
        subst e
        exact ⟨shape.mpr s,by simpa only [len] using n,a',e',head,roof,ec,
          (test_cut_iff H a' e' c xs l mode).mpr test⟩

/-- Every capped view of a downward-closed suborder retains all its
points, so both game schemes hold there without Skolem choices. -/
theorem closed_downward (R : Data Ω) {A : Set Ω}
    (down : ∀ x ∈ A, ∀ y < x, y ∈ A) : Closed R A := by
  have onto (d : A) : Function.Surjective (pointIn (d := d)) := by
    intro x
    have covered : x.val ∈ A := by
      rcases lt_or_eq_of_le x.prop with h | h
      · exact down d.val d.prop x.val h
      · exact h.symm ▸ d.prop
    exact ⟨⟨⟨x.val,covered⟩,x.prop⟩,rfl⟩
  refine ⟨?_,?_⟩
  · intro d mode n φ x a good
    obtain ⟨b,rfl⟩ := onto d a
    exact ⟨b,good⟩
  · intro a e c xs l mode
    let G := upperGame R a e c xs l mode
    constructor
    · intro s live q
      obtain ⟨y,hy⟩ := (not_losing_support G (liftPos s) live).2 (pointIn q)
      obtain ⟨r,rfl⟩ := onto c y
      exact ⟨r,hy⟩
    · intro s dead legal
      obtain ⟨q,hq⟩ := (losing_obstruction G).trap (liftPos s) dead legal
      obtain ⟨q',rfl⟩ := onto e q
      exact ⟨q',fun r => hq (pointIn r)⟩

variable [WellFoundedLT Ω]

/-- Exact condensation, not mere preservation of positive rows.
The full virtual diagram restricted to a closed suborder is the full
virtual diagram of that suborder. -/
theorem induced_canonical {A : Set Ω} (H : Closed (DiagramVirtual.Fact (Ω := Ω)) A) :
    induced DiagramVirtual.Fact A = DiagramVirtual.Fact := by
  apply unique
  · intro l
    simp [induced,DiagramVirtual.Fact]
  · intro xs c l hc
    have ends : (xs.map Subtype.val).getLast? = some c.val := by
      rw [List.getLast?_map,hc]
      rfl
    exact (virtual_fact_iff_candidate ends).trans (candidate_cut_iff H c xs l (l != 1)).symm

/-- With a countable closed suborder the inherited virtual diagram has
actual elementary maps for all its accepted rows. -/
theorem induced_ordinary {A : Set Ω} [Countable A] (H : Closed (DiagramVirtual.Fact (Ω := Ω)) A) :
    induced DiagramVirtual.Fact A = DiagramRecursion.Fact :=
  (induced_canonical H).trans fact_eq

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual.test_cut_iff

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual.induced_ordinary

import LogicUnity.CrossRepo.GenLos

/-!
# Adding a common terminal copy of the natural numbers

For an arbitrary presentation of an order by supported functions,
evaluate the old points as before and leave each new point constant.
The old support semilattice and large events stay unchanged.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA

namespace Hierarchy

namespace WithTail

open GenLos

universe v w z r
variable {Ω : Type v} [LinearOrder Ω] {X : Type w} {D : Type z}
  [SemilatticeSup D] [OrderBot D] {P : Type r} [LinearOrder P]
  (E : Pres Ω X D P)

abbrev Plus (Ω : Type*) := Ω ⊕ₗ ℕ

abbrev lo {Ω : Type*} (p : Ω) : Plus Ω := toLex (.inl p)
abbrev hi {Ω : Type*} (n : ℕ) : Plus Ω := toLex (.inr n)

def sample (p : Plus P) (s : X) : Plus Ω :=
  Sum.elim (fun x => lo (E.val x s)) hi (ofLex p)

def support (p : Plus P) : D := Sum.elim E.sup (fun _ => ⊥) (ofLex p)

theorem sample_agree (p : Plus P) {s t : X} (l : E.Agr (support E p) s t) :
    sample E p s = sample E p t := by
  cases p with
  | inl p => exact congrArg lo (E.val_congr p l)
  | inr => rfl

theorem sample_lt_iff (p q : Plus P) :
    p < q ↔ E.AE {s | sample E p s < sample E q s} := by
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      change lo p < lo q ↔ E.AE {s | lo (E.val p s) < lo (E.val q s)}
      simp only [lo,Sum.Lex.inl_lt_inl_iff,E.lt_iff_ae p q]
    | inr q =>
      exact iff_of_true (Sum.Lex.inl_lt_inr p q)
        (E.ae_of_forall fun s => Sum.Lex.inl_lt_inr (E.val p s) q)


  | inr p =>
    cases q with
    | inl q =>
      refine ⟨fun t => (lt_asymm (Sum.Lex.inl_lt_inr ..) t).elim,fun t => ?_⟩
      obtain ⟨s,u⟩ := t.nonempty
      exact (lt_asymm (show sample E (lo q) s < sample E (hi p) s from
        Sum.Lex.inl_lt_inr ..) u).elim
    | inr q =>
      refine ⟨fun t => E.ae_of_forall fun _ => Sum.Lex.inr_lt_inr_iff.mpr
        (Sum.Lex.inr_lt_inr_iff.mp t),fun t => ?_⟩
      obtain ⟨_,u⟩ := t.nonempty
      exact Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mp u)

theorem sample_eq_iff (p q : Plus P) :
    p = q ↔ E.AE {s | sample E p s = sample E q s} := by
  refine ⟨fun t => E.ae_of_forall (fun s => congrArg (sample E · s) t),fun m => ?_⟩
  rcases lt_trichotomy p q with l|e|l
  · obtain ⟨_,t,u⟩ := (m.inter ((sample_lt_iff E p q).mp l)).nonempty
    exact (ne_of_lt u t).elim
  · exact e
  obtain ⟨_,t,u⟩ := (m.inter ((sample_lt_iff E q p).mp l)).nonempty
  exact (ne_of_gt u t).elim

end WithTail


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.WithTail.sample_agree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.WithTail.sample_lt_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.WithTail.sample_eq_iff

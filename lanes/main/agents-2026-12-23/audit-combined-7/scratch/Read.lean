import LogicUnity.CrossRepo.RoadWeakBaseOccCmp

universe u
namespace LogicUnity.CrossRepo.WeakBase
open RCA0
/-- A datum P occurs iff P = (m, s) and there is a closed m-tuple whose five kinds of facts, read place by place, are the entries of s. The conditions on p, q are those of `CopB`. -/
theorem occ_read {𝔐 : Model.{u}} [RCA0 𝔐] {D L : Set 𝔐.N} {B P : 𝔐.N} (h : OccB D L B P) : ∃ y, ClosedB D L B y ∧ P = pair (len y) (snd P) ∧
    (∀ p, p < len y → ((∃ i, i < len (snd P) ∧ ent (snd P) i = pair 0 p) ↔ len (ent y p) = 0)) ∧
    (∀ p p' q q', p ≤ p' → p' < len y → q ≤ q' → q' < len y → ((∃ i, i < len (snd P) ∧ ent (snd P) i = pair 1 (pair (pair p p') (pair q q'))) ↔ EasR D L (ent y p) (ent y p') (ent y q) (ent y q'))) ∧
    (∀ p q, p < q → q < len y → ((∃ i, i < len (snd P) ∧ ent (snd P) i = pair (1 + 1) (pair p q)) ↔ TigR D L (ent y p) (ent y q))) ∧
    (∀ p q, p < len y → q < len y → ((∃ i, i < len (snd P) ∧ ent (snd P) i = pair (1 + 1 + 1) (pair p q)) ↔ AddR L B (ent y p) (ent y q))) ∧
    ∀ q, q < len y → ((∃ i, i < len (snd P) ∧ ent (snd P) i = pair (1 + 1 + 1 + 1) q) ↔ ValR D L B (ent y q)) := by
  obtain ⟨y, c, e, -, f⟩ := h
  exact ⟨y, c, e, fun p hp => (f _).trans (fct_zero hp), fun p p' q q' a hp' b hq' => (f _).trans (fct_eas (a.trans_lt hp') hp' (b.trans_lt hq') hq' a b), fun p q a hq => (f _).trans (fct_tig (a.trans hq) hq a),
    fun p q hp hq => (f _).trans (fct_map hp hq), fun q hq => (f _).trans (fct_val hq)⟩
end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.occ_read

-- Origin: logic-unity, module LogicUnity.TrackA.BridgeSemantic; 52 of 83 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.TrackA.BridgeLevel1
import R1Calculator.Correctness

/-! # BridgeSemantic

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.TrackA:
`RealizesR1`, `bridge_level1_semantic`.
-/

namespace LogicUnity.TrackA

open Ordinal R1Calculator R1Calculator.OrderedForest R1Calculator.PureR1

/-- Exact realization of an ordered forest in the semantic relation `R₁`. -/
def RealizesR1 : (G : Forest) → (Fin G.size → Ordinal.{0}) → Prop
  | .nil, _ => True
  | .cons c r, f =>
      let root := f (0 : Fin (c.size + r.size + 1))
      let fc := fun i : Fin c.size => f (Fin.castAdd r.size i).succ
      let fr := fun i : Fin r.size => f (Fin.natAdd c.size i).succ
      RealizesR1 c fc ∧ RealizesR1 r fr ∧
      (∀ i, root < fc i ∧ R1 root (fc i)) ∧
      (∀ j, root < fr j ∧ ¬ R1 root (fr j)) ∧
      (∀ i j, fc i < fr j ∧ ¬ R1 (fc i) (fr j))

/-- Below a notation, arithmetic and semantic realizations coincide. -/
theorem realizes_iff_R1 (bound : NONote) : ∀ (G : Forest) (f : Fin G.size → Ordinal.{0}),
    (∀ i, f i < bound.repr) → (Forest.Realizes G f ↔ RealizesR1 G f)
  | .nil, _, _ => Iff.rfl
  | .cons c r, f, hf => by
    have ihc := realizes_iff_R1 bound c (fun i => f (Fin.castAdd r.size i).succ) (fun i => hf _)
    have ihr := realizes_iff_R1 bound r (fun i => f (Fin.natAdd c.size i).succ) (fun i => hf _)
    have key : ∀ a b : Ordinal.{0}, b < bound.repr → (ArithmeticR1 a b ↔ R1 a b) :=
      fun a b hb => arithmeticR1_iff_R1_below bound a b hb
    constructor
    · rintro ⟨_, h1, h2, h3, h4, h5⟩
      exact ⟨ihc.1 h1, ihr.1 h2,
        fun i => ⟨(h3 i).1, (key _ _ (hf _)).1 (h3 i).2⟩,
        fun j => ⟨(h4 j).1, fun h => (h4 j).2 ((key _ _ (hf _)).2 h)⟩,
        fun i j => ⟨(h5 i j).1, fun h => (h5 i j).2 ((key _ _ (hf _)).2 h)⟩⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨(key _ _ (hf _)).2 (R1_refl _), ihc.2 h1, ihr.2 h2,
        fun i => ⟨(h3 i).1, (key _ _ (hf _)).2 (h3 i).2⟩,
        fun j => ⟨(h4 j).1, fun h => (h4 j).2 ((key _ _ (hf _)).1 h)⟩,
        fun i j => ⟨(h5 i j).1, fun h => (h5 i j).2 ((key _ _ (hf _)).1 h)⟩⟩

/-- **Bridge B5 at level one, semantic form.** -/
theorem bridge_level1_semantic (G : Forest) {σ : ONote} (hσ : ONote.NF σ) :
    HasRank (ofUp G) G.weight.repr ∧
    RealizesR1 G (fun i => (G.label σ i).repr) ∧
    (∀ (b : NONote) (f : Fin G.size → Ordinal.{0}), RealizesR1 G f →
      (∀ i, σ.repr < f i) → (∀ i, f i < b.repr) →
      σ.repr + (principalSum G.weight).repr ≤ Forest.extent G σ.repr f) ∧
    Forest.extent G σ.repr (fun i => (G.label σ i).repr) =
      σ.repr + (principalSum G.weight).repr := by
  obtain ⟨h1, h2, h3, h4⟩ := bridge_level1 G hσ
  refine ⟨h1, ?_, ?_, h4⟩
  · let b : NONote := successorNote ⟨G.finish σ, Forest.finish_nf G hσ⟩
    have hb : ∀ i, (G.label σ i).repr < b.repr := by
      intro i
      have h := (Forest.label_bounds G hσ i).2
      have hs : b.repr = (G.finish σ).repr + 1 := successorNote_repr _
      rw [hs]
      exact lt_of_le_of_lt h (lt_add_one _)
    exact (realizes_iff_R1 b G _ hb).1 h2
  · intro b f hf hcut hbound
    exact h3 f ((realizes_iff_R1 b G f hbound).2 hf) hcut

end LogicUnity.TrackA

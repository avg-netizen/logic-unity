import LogicUnity.CrossRepo.JointPinsRankRowLift

/-!
# Uniform choice of responses and failed tests

Neither choice can inspect the irrelevant tails of the two rows.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

universe u

namespace Hierarchy

namespace RowLos

open GenLos JointPins
open CompletionLos (Keeps)

universe v w z

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
  {X : Type v} {D : Type w} [SemilatticeSup D] [OrderBot D]
  {P : Type z} [LinearOrder P]
  (G : Pres Ω X D P)

def failed (n : ℕ) (x y : ℕ → Ω) (F : Finset Ω) : Prop :=
  (∀ p ∈ F, p < y n) ∧ ¬ ∃ r, Response n x y E E F r

variable {n : ℕ} {x y : ℕ → Ω}

theorem fail_exists (t : Shape n x y) (h : ¬ E n x y) : ∃ F, failed n x y F := by
  by_contra! u
  exact h (unfold_E.mpr ⟨t,fun F l => Classical.byContradiction fun k => u F ⟨l,k⟩⟩)

theorem resp_eq {a b : ℕ → Ω} (u : ∀ i ≤ n, x i = a i) (v : ∀ i ≤ n, y i = b i)
    (F : Finset Ω) : Response n x y E E F = Response n a b E E F := by
  funext r
  apply propext
  constructor
  · rintro ⟨l,m,k,t,e⟩
    exact ⟨l,u 0 (Nat.zero_le _) ▸ m,fun i hi => u i hi ▸ v i hi ▸ k i hi,u n le_rfl ▸ t,e⟩
  rintro ⟨l,m,k,t,e⟩
  exact ⟨l,(u 0 (Nat.zero_le _)).symm ▸ m,
    fun i hi => (u i hi).symm ▸ (v i hi).symm ▸ k i hi,(u n le_rfl).symm ▸ t,e⟩

theorem failed_eq {a b : ℕ → Ω} (u : ∀ i ≤ n, x i = a i) (v : ∀ i ≤ n, y i = b i) :
    failed n x y = failed n a b := by
  funext F
  unfold failed
  rw [resp_eq u v F,v n le_rfl]

variable [WellFoundedLT P] {a b : ℕ → P} {s t : X}

omit [WellFoundedLT Ω] [WellFoundedLT P] in
theorem agree {N : D} (e : G.ar (pairList n a b) ≤ N) (k : G.Agr N s t) :
    (∀ i ≤ n, vals G a s i = vals G a t i) ∧ (∀ i ≤ n, vals G b s i = vals G b t i) := by
  have f := entries (n:=n) (x:=a) (y:=b) (List.Subset.refl _)
  exact ⟨fun i hi => G.val_supp e k (f i hi).1,fun i hi => G.val_supp e k (f i hi).2⟩

theorem lift_failure (q : Shape n a b) (u : ¬point G n a b) :
    ∃ F : Finset P, G.AE {s | failed n (vals G a s) (vals G b s) (F.image (G.val · s))} := by
  have y : G.AE {s | E n (vals G a s) (vals G b s)}ᶜ :=
    (G.supp_dich (supported G n a b)).resolve_left u
  let R := fun s => Classical.epsilon (failed n (vals G a s) (vals G b s))
  have m (s t) (k : G.Agr (G.ar (pairList n a b)) s t) : R s = R t := by
    obtain ⟨f,g⟩ := agree G (n:=n) (a:=a) (b:=b) le_rfl k
    dsimp only [R]
    rw [failed_eq f g]
  obtain ⟨F,d⟩ := lift_set G R m
  refine ⟨F, ((y.inter (G.mono_ae (pairList n a b))).inter d).mono ?_⟩
  rintro s ⟨⟨v,w⟩,(r : F.image (G.val · s) = R s)⟩
  change failed n (vals G a s) (vals G b s) _
  rw [r]
  exact Classical.epsilon_spec (fail_exists ((shape G (s:=s) (List.Subset.refl _) w).mp q) v)

end RowLos

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.fail_exists
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.resp_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.failed_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.agree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.lift_failure

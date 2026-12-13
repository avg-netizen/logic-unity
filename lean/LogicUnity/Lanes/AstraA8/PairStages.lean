import LogicUnity.Lanes.AstraA8.CarriedPairs

/-! An exact BO test with only a W4 over its own W5. All shorter
translated runs already carry over every allowed receiving history. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}


open LogicUnity.Lanes.AstraA (Named.bo Named.pair)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare Stages.startTape)
open LogicUnity.Lanes.AstraA7.Resumption (rt pt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two
open LogicUnity.Lanes.AstraA9 (w4 w5 w7 frame)
open RawRelativeClosure RawUnderExact
variable {h b k m : ℕ} {D U : Pat}

structure PairStage (P : Pat) (h j : ℕ) (D : Pat) (c : ℕ) : Prop where
  start : Ranked P
  address : P.length+1=h
  high : 3<h
  size : h+1+D.length=c
  inside : Enclosed h (h+1) D
  receiver : Ranked (host P h++D)
  earlier : ∀ k≤j, Carries (host P h) h (h+1) (Floor.bare (k+1))
  actual : Under Floor.F (pairHead P h D c (j+1))
  root : Ranked (pairHead P h D c j++[w5 h (h+1) c (c+(3+2*j))])

def NextPair :=
  ∀ n j, j<n → ∀ D c, PairStage (Floor.bare (n+1)) (5+2*n) j D c →
    Ranked (pairHead (Floor.bare (n+1)) (5+2*n) D c (j+1))

theorem NextPair.carries (t : NextPair) (r : Ranked (Floor.bare (n+1))) (le : j≤n) :
    Carries (host (Floor.bare (n+1)) (5+2*n)) (5+2*n) (5+2*n+1) (Floor.bare (j+1)) := by
  have ad := (bare_call n).1
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact first_pair_carries (by omega) ad r
    | succ j =>
      intro D c eq z rd u
      have len := pairHead_size (j:=j) ad eq
      have a := ih j (by omega) (by omega)
      apply t n j (by omega) D c
      refine ⟨r,ad,by omega,eq,z,rd,fun k l=>ih k (by omega) (by omega),u,?_⟩
      change Under Floor.F (pairHead _ _ _ _ (j+1)) at u
      rw [pair_image] at u
      exact carried_root (by omega) ad a eq z rd
        (floor_pre u (List.prefix_append ..) (by simp;omega))

theorem bo_next_pair : Ranked Named.bo ↔ NextPair := by
  constructor
  · intro bo n j _ D c e
    have rk := (exists_congr (fun α=>(AstraA7.Floor.floor_bo α).symm)).mp bo
    exact AstraA9.ranked_under rk e.actual
  intro t
  apply floor_test.mpr
  intro n r
  have ad := (bare_call n).1
  have hh : 3<5+2*n := by omega
  have g := AstraA9.under_floor _ (floor_cap n).1
  have rd : Ranked (seat (Floor.bare (n+1)) (5+2*n)) := by
    have pre : seat (Floor.bare (n+1)) (5+2*n) <+: top (Floor.bare (n+1)) (5+2*n) :=
      List.prefix_append ..
    have y := AstraA9.under_floor _ (floor_pre (floor_cap n).1 pre (by simp [seat]))
    have v := y.valid
    have s := y.stable
    unfold seat at v s ⊢
    rw [List.append_assoc] at v s ⊢
    exact ((strong_root hh).child (pointer _ _) hh rfl).apply ad v s r
  rw [←seat_iff hh ad r g.valid g.stable,(home_step hh ad g.valid g.stable).2]
  exact t.carries r le_rfl [pt (5+2*n) (5+2*n+1)] _ rfl ⟨[],by simp,by simp⟩ rd (floor_home n)

#print axioms NextPair.carries
#print axioms bo_next_pair
end LogicUnity.Lanes.AstraA8.Transform


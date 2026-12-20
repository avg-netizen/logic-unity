import LogicUnity.CrossRepo.JointPinsFullCriticalJump

/-!
# Common images for arbitrary finite lists of critical points

Match one more point by moving the smaller new entry to the larger.
All previously matched points lie strictly below that move.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
open Proofs.III25 RealizeAbstractRestriction
namespace Critical
variable {X : Type v} [LinearOrder X] [WellFoundedLT X]
  {B : EmbeddingAlgebra.{v,w} X} (z : B.A) {i j m n : ℕ}
local notation "g" => gamma B z

/-- Every transition is specified by two indices, and starts on or
above the protected cut r. -/
inductive Route (z : B.A) (r : ℕ) : (X → X) → Prop
  | nil : Route z r id
  | push {f i j} (h : Route z r f) (a : r ≤ i) (b : i < j) :
      Route z r (B.act (jump (B:=B) z i j) ∘ f)

variable {z} {r : ℕ} {f h : X → X}

theorem Route.mono (u : Route (B:=B) z r f) : StrictMono f := by
  induction u with
  | nil => exact strictMono_id
  | push _ _ _ ih => exact (B.act_strictMono _).comp ih

theorem Route.fixed (u : Route (B:=B) z r f) {x : X} (l : x < g r) : f x = x := by
  induction u with
  | nil => rfl
  | push _ a b ih =>
    rw [Function.comp_apply,ih]
    apply B.crit_fix
    rw [cut z b]
    exact l.trans_le ((strict B z).monotone a)

theorem Route.lands (L : Leveled) (u : Route (B:=B) z r f) (n : ℕ) :
    ∃ i, f (g n) = g i := by
  induction u with
  | nil => exact ⟨n,rfl⟩
  | push _ _ _ ih =>
    obtain ⟨i,e⟩ := ih
    rw [Function.comp_apply,e]
    exact ⟨_,RealizeAbstractTables.acts B z L _ i⟩

variable {p q : ℕ → ℕ}

theorem advance (L : Leveled) (u : Route (B:=B) z r f) (v : Route (B:=B) z r h)
    (a : StrictMono p) (e : r ≤ p n)
    (equal : ∀ k < n, f (g (p k)) = h (g (q k)))
    (l : f (g (p n)) < h (g (q n))) :
    ∃ t, Route (B:=B) z r t ∧ ∀ k < n+1, t (g (p k)) = h (g (q k)) := by
  obtain ⟨i,b⟩ := u.lands L (p n)
  obtain ⟨j,c⟩ := v.lands L (q n)
  have first : r ≤ i := (strict B z).le_iff_le.mp
    (((strict B z).monotone e).trans ((u.mono.le_apply).trans_eq b))
  have last : i < j := (strict B z).lt_iff_lt.mp (b.symm.trans_lt (l.trans_eq c))
  refine ⟨_,u.push first last,fun k hk => ?_⟩
  rw [Function.comp_apply]
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|d
  · rw [b,c,sends z last]
  refine (B.crit_fix _ _ ?_).trans (equal k d)
  rw [cut z last,←b]
  exact u.mono (strict B z (a d))

variable (z) in
theorem sync (L : Leveled) (r n : ℕ) (a : StrictMono p) (b : StrictMono q)
    (l : r ≤ p 0) (m : r ≤ q 0) :
    ∃ f h, Route (B:=B) z r f ∧ Route (B:=B) z r h ∧
      ∀ k < n, f (g (p k)) = h (g (q k)) := by
  induction n with
  | zero => exact ⟨id,id,.nil,.nil,by simp⟩
  | succ n ih =>
    obtain ⟨f,h,u,v,c⟩ := ih
    rcases lt_trichotomy (f (g (p n))) (h (g (q n))) with d|d|d
    · obtain ⟨t,w,o⟩ := advance L u v a (l.trans (a.monotone (Nat.zero_le n))) c d
      exact ⟨t,h,w,v,o⟩
    · refine ⟨f,h,u,v,fun k hk => ?_⟩
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|i
      · exact d
      · exact c _ i
    · obtain ⟨t,w,o⟩ := advance L v u b (m.trans (b.monotone (Nat.zero_le n)))
        (fun k h => (c k h).symm) d
      exact ⟨f,t,u,w,fun k hk => (o k hk).symm⟩


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.Route.mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.Route.fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.Route.lands
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.advance
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.sync

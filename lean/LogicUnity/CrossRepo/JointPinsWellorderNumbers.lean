import LogicUnity.CrossRepo.JointPinsWellorderInterval

/-!
# Numerical probe transport and strict decrease

No order limit is supposed well founded here. All calculations below
take place on the original natural-number action.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)


local notation "D₀" => (initial L)
local notation "j₀" => (root L)
local notation "σ" => fun n => sig L (uL n)

open RealizeQiLeast (initial_gamma)

theorem probe_initial (m : ℕ) (t : LTerm) :
    probe D₀ (uWord D₀ j₀ m) (term D₀ j₀ t) = probeNumber L m t := by
  rw [probe_value L,initial_gamma]

theorem probe_natural {i m : ℕ} (b : i ≤ m) (t : LTerm) :
    action L (uL i) (probeNumber L m t) =
      probeNumber L (m+1) (.dot (uL i) t) := by
  rw [←probe_initial,←probe_initial,←moves_nat,term,u_eval,
      ←Products.Abstract.jj (B:=D₀) j₀ b,probe,probe,←(D₀).ld,
      (D₀).crit_app,(D₀).act_app]

theorem probe_lower {m : ℕ} {t : LTerm} (u : 0 < depthAt (sig L (uL m)) t) :
    sig L (uL (m+1)) < probeNumber L m t := by
  let z := term D₀ j₀ t
  let J := uWord D₀ j₀ m
  have e : (D₀).crit J = sig L (uL m) := (crit_uWord _ _ _).trans (address_nat L m)
  have a : (D₀).crit z < (D₀).crit J := by
    rw [e,identifies D₀ j₀ L,initial_gamma]
    refine lt_of_not_ge fun g => ?_
    unfold depthAt at u
    rw [(sig_zero L _ _).mpr g,Nat.sub_self] at u
    exact (lt_irrefl _ u)
  have c : (D₀).crit J ≤ kappa D₀ z m := (crit_uWord _ _ _).trans_le (kappa_term _ _ _ _)
  obtain ⟨i,l,w⟩ := orbit_cross _ a _ c
  have b := (D₀).act_app J z (kappa D₀ z i)
  rw [(D₀).crit_fix _ _ l] at b
  have h : (D₀).act J ((D₀).crit J) < probe D₀ J z :=
    ((((D₀).act_strictMono J).monotone w).trans_eq b.symm).trans_lt ((D₀).act_strictMono _ l)
  dsimp only [z,J] at h
  rw [probe_initial,crit_uWord,address_nat,moves_nat,orbit_move L le_rfl] at h
  exact h

theorem probe_upper (m : ℕ) :
    probeNumber L m .gen < sig L (uL (m+2)) := by
  let J := uWord D₀ j₀ m
  have h := (D₀).act_strictMono ((D₀).app J (term D₀ j₀ .gen)) ((D₀).crit_lt J)
  rw [(D₀).act_app] at h
  change probe D₀ (uWord D₀ j₀ m) (term D₀ j₀ .gen) <
    (D₀).act (uWord D₀ j₀ m) ((D₀).act j₀ ((D₀).crit (uWord D₀ j₀ m))) at h
  rw [probe_initial,crit_uWord,←kappa,moves_nat,address_nat,orbit_move L (Nat.le_succ m)] at h
  exact h

def advance (m : ℕ) (t : LTerm) := LTerm.dot (.dot (uL m) t) .gen

theorem probe_advance {m : ℕ} {t : LTerm} (u : 0 < depthAt (sig L (uL m)) t) :
    probeNumber L (m+1) (advance m t) < action L (uL m) (probeNumber L m t) := by
  rw [probe_natural L le_rfl,advance,probe_numerical]
  exact (probe_lower L u).le

theorem depth_advance {m d : ℕ} {t : LTerm} (h : depthAt (sig L (uL m)) t = d+1) :
    depthAt (sig L (uL (m+1))) (advance m t) = d := by
  have q := AppMovingObserver.reverse_observer_critical_cap L (uL m) t
  dsimp only at q
  rw [orbit_move L le_rfl] at q
  exact spin_one (q.trans h)

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.probe_natural
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.probe_lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.probe_advance
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.depth_advance

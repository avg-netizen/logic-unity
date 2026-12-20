import LogicUnity.CrossRepo.JointPinsWellorderCheck

/-!
# Exact direction of the probe comparison

Let c be the critical point of J and suppose c = g(a), a < c.
The probe drops from x to x · g exactly when x(a) ≥ c.
Otherwise, if J · x moves c, the probe strictly increases.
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


variable {J g x : B.A} {d : α}

theorem probe_down (l : d < B.crit J) (u : B.act g d ≤ B.crit J)
    (w : B.crit J ≤ B.act x d) :
    probe B J (B.app x g) < probe B J x := by
  let z := B.app J x
  let k := B.crit J
  have a : k < B.act z d := by
    have e := B.act_app J x d
    rw [B.crit_fix _ _ l] at e
    exact (B.crit_lt J).trans_le (((B.act_strictMono J).monotone w).trans_eq e.symm)
  have b : k < B.act z k := a.trans (B.act_strictMono z l)
  have e : B.act (B.app z g) k < B.act z k :=
    (B.act_strictMono _ a).trans_le
      ((B.act_app _ _ _).trans_le ((B.act_strictMono z).monotone u))
  let t := B.app z J
  have f : B.crit t = B.act z k := B.crit_app _ _
  rw [probe,B.ld,B.ld z]
  change B.act (B.app t (B.app z g)) k < B.act z k
  have h := B.act_app t (B.app z g) k
  rw [B.crit_fix t _ (b.trans_eq f.symm),B.crit_fix t _ (e.trans_eq f.symm)] at h
  exact h.trans_lt e

theorem probe_up (l : d < B.crit J) (u : B.crit J ≤ B.act g d)
    (w : B.act x d < B.crit J) (m : B.crit J < probe B J x) :
    probe B J x < probe B J (B.app x g) := by
  let z := B.app J x
  let k := B.crit J
  have a : B.act z d < k := by
    have e := B.act_app J x d
    rw [B.crit_fix _ _ l,B.crit_fix _ _ w] at e
    exact e.trans_lt w
  have e : B.act z k < B.act (B.app z g) k :=
    (((B.act_strictMono z).monotone u).trans_eq (B.act_app _ _ _).symm).trans_lt
      (B.act_strictMono _ a)
  let t := B.app z J
  have f : B.crit t = B.act z k := B.crit_app _ _
  rw [probe,probe,B.ld,B.ld z]
  change B.act z k < B.act (B.app t (B.app z g)) k
  have h := B.act_app t (B.app z g) k
  rw [B.crit_fix t _ (m.trans_eq f.symm)] at h
  exact e.trans_le ((B.act_strictMono t).le_apply.trans_eq h.symm)

theorem probe_iff (l : d < B.crit J) (u : B.act g d = B.crit J) :
    probe B J (B.app x g) < probe B J x ↔ B.crit J ≤ B.act x d := by
  refine ⟨fun h => ?_,probe_down l u.le⟩
  by_contra! w
  have m : B.crit J < probe B J x := (B.act_strictMono _).le_apply.trans_lt h
  exact (probe_up l u.ge w m).not_ge h.le

local notation "I₀" => initial L
local notation "j₀" => root L
open RealizeQiLeast (initial_gamma)

theorem probe_numerical (i : ℕ) (t : LTerm) :
    probeNumber L (i+1) (.dot t .gen) < probeNumber L (i+1) t ↔
      sig L (uL (i+1)) ≤ action L t (sig L (uL i)) := by
  let J := uWord I₀ j₀ (i+1)
  have s : kappa I₀ j₀ i < (I₀).crit J := by
    rw [crit_uWord]
    exact kappa_lt_succ _ _ _
  have h : (I₀).act j₀ (kappa I₀ j₀ i) = (I₀).crit J := (crit_uWord I₀ j₀ (i+1)).symm
  have v := probe_iff (x:=term I₀ j₀ t) s h
  change probe I₀ J (term I₀ j₀ (.dot t .gen)) < _ ↔ _ at v
  dsimp only [J] at v
  rw [probe_value L,probe_value L,initial_gamma,initial_gamma,crit_uWord,address_nat L,
    address L _ _ i,acts,initial_gamma] at v
  exact v

theorem sig_single (n : ℕ) : sig L (dyadic n) = n := by
  have e := identifies I₀ j₀ L (dyadic n)
  change gamma I₀ j₀ n = _ at e
  exact (strict _ _).injective e.symm

theorem probe_at_iff (i : ℕ) :
    ProbeAt L (i+1) ↔ sig L (uL (i+1)) = sig L (uL i) + 1 := by
  have lt : sig L (uL i) < sig L (uL (i+1)) := by
    rw [←address_nat L,←address_nat L]
    exact kappa_lt_succ _ _ _
  constructor
  · intro h
    by_contra e
    let t := dyadic (sig L (uL i)+1)
    have b : sig L t = sig L (uL i) + 1 := sig_single L _
    have z := (probe_numerical L i t).mp (h t (by omega))
    rw [action_fix L t (by omega)] at z
    omega
  intro e t b
  apply (probe_numerical L i t).mpr
  rw [e]
  have inc (n : ℕ) (s : sig L t ≤ n) : n < action L t n := by
    induction s with
    | refl => exact action_moves L t
    | step _ ih =>
      exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (action_mono L t (Nat.lt_succ_self _))
  exact inc _ (by omega)

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.probe_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.probe_up
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.probe_numerical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.probe_at_iff

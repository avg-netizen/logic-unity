import LogicUnity.CrossRepo.BOPathCalibrateFixed

/-!
# The estimate is stable under all Veblen sections below the BO rank

An earlier coefficient can use the same position. Over that new base
the smaller positions can use any coefficient below the test point.
The latter comparison uses additive principality of the last term.
-/

namespace LogicUnity.CrossRepo.BOPath.Calibration
open Ordinal Wilken2021 Wilken2021W22Witness
open WilkenBridgeRelativeGammaZero WilkenBridgeRelativeSvoAndLvo
open HeightRelBaseWilkenMuTower (nest_lt_thetaLimSup_of_ladder)
open Above.Product
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (Diag FixAll diag_normal sec_zero_coef mem_range_sec)
open scoped Ordinal
open Order (IsNormal)
private abbrev O := Ordinal.{0}
variable {x y a b π ρ α β γ δ s t u : O} {F G : O → O}

local notation "X" => baseΩ (1:O)
local notation "K" => X 1
local notation "N" => nest X 2 1
local notation "J" => coreBound
local notation "M" => K ^ K

def Controls (π : O) := ∀ ⦃F α s⦄, Estimate F α s → ∀ ⦃b⦄, b<J →
  Estimate (level π F b) (α+term π b) (support s π b)

theorem Estimate.all_fixed (h : Estimate F α s)
    (ind : ∀ ρ<π, Controls ρ) (k : Band β t) (p : α<β) (l : x<J)
    (z : s<upper β t x) (m : ∀ ρ<π, ρ<upper β t x)
    (w : ∀ ρ<π, ∀ y<upper β t x, α+term ρ y<β) :
    FixAll π F (upper β t x) := by
  refine ⟨h.fixed k p l z,?_⟩
  intro ρ r
  have n := diag_normal ρ h.norm h.pos
  refine le_antisymm ?_ n.strictMono.le_apply
  rw [n.le_iff_forall_le (eps_limit (k.eps l))]
  intro y v
  have q := ind ρ r h (v.trans (k.small l))
  have a : support s ρ y<upper β t x := max_lt z (max_lt (m ρ r) v)
  exact ((q.norm.monotone zero_le).trans_eq (q.fixed k (w ρ r y v) l a))

theorem controls (π : O) (p : π<J) : Controls π := by
  induction π using Ordinal.lt_wf.induction with
  | h π ih =>
    have j : ∀ ρ<π, Controls ρ := fun ρ r=>ih ρ r (r.trans p)
    intro F α s h b l
    induction b using Ordinal.lt_wf.induction with
    | h b ib =>
      have k := h.toBand.extend p l
      rcases eq_or_ne b 0 with rfl|u
      · rw [level,sec_zero_coef]
        refine ⟨k,h.norm,h.pos,?_⟩
        intro x r
        have a := (support_parts (k.above r)).1
        exact (h.upper_le r).trans (h.toBand.compare k
          (lt_add_of_pos_right _ ((ladder.pos 1).trans_le (term_large _ _))) r a
          (le_add_self.trans_lt (k.tail r))).le
      apply k.enumerate (TransfiniteVeblenCodeSem.sec_normal _ h.norm h.pos _)
        (TransfiniteVeblenCodeSem.sec_pos _ h.norm h.pos _)
      intro x r
      apply (mem_range_sec π h.norm h.pos u).mpr
      intro a g
      obtain ⟨f,v,q⟩ := support_parts (k.above r)
      have d : support s π a<upper (α+term π b) (support s π b) x :=
        max_lt f (max_lt v (g.trans q))
      exact (ib a g (g.trans l)).all_fixed j k ((isNormal_add_right _).strictMono
        (term_mono π g)) r d (fun _ m=>m.trans v) (fun _ m _ y=>level_below m g (y.trans (k.small r)))

theorem level_core (p : π<J) (l : b<J) : level π omegaPower b J=J :=
  (controls π p base l).core

theorem level_inside (p : π<J) (l : b<J) (r : x<J) : level π omegaPower b x<J :=
  (controls π p base l).small r

end LogicUnity.CrossRepo.BOPath.Calibration

#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Estimate.all_fixed
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.controls
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.level_core
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.level_inside

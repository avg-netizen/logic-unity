import LogicUnity.CrossRepo.DotRecoverFullOrbitFiniteBound
import LogicUnity.CrossRepo.RealizeRestrictionTable
import LogicUnity.CrossRepo.RoadRecoverRank
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace LogicUnity.CrossRepo.DotRecoverFullActualOrbitBound
open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables
open AppDyadicCritical
open DotRecoverFullOrbitFiniteBound
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : Self ho)
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => gamma Alg z
local notation "κ" => kappa Alg z
local notation "O" => Set.Iio o

/-- Every critical iterate is a named table critical point,
and its name index is a strictly increasing natural sequence. -/
theorem kappa_address (n : ℕ) :
    κ n=γ (RealizeQiComparison.index (levelled z) (RealizeQiComparison.pure (uL n))) := by
  rw [←crit_uWord,←u_eval,←RealizeQiUniversality.eval_pure (C:=Cmp) (j:=z)]
  exact RealizeQiUniversality.critical (levelled z) z (universeLaws ho) _

theorem gamma_le_kappa (n : ℕ) : γ n≤κ n := by
  let p (k : ℕ) := RealizeQiComparison.index (levelled z) (RealizeQiComparison.pure (uL k))
  have H : StrictMono p := by
    intro i j L
    apply (RealizeAbstractTables.strict Alg z).lt_iff_lt.mp
    change γ (p i)<γ (p j)
    rw [←kappa_address z i,←kappa_address z j]
    exact kappa_strictMono Alg z L
  rw [kappa_address z]
  exact (RealizeAbstractTables.strict Alg z).monotone (H.le_apply (x:=n))

/-- Representative alphabet from the next finite table. -/
abbrev Letters (m : ℕ) := Fin (2^(m+1))
noncomputable def letter (m : ℕ) (a : Letters m) : O → O :=
  (Alg).act (num Alg z (a.val+1))
def label (m : ℕ) (t : LTerm) : Letters m :=
  ⟨evalL (m+1) t-1,by have H := (evalL_range (m+1) t).2; have P := (evalL_range (m+1) t).1;omega⟩

theorem label_value (m : ℕ) (t : LTerm) : (label m t).val+1=evalL (m+1) t := by
  have P := (evalL_range (m+1) t).1
  change evalL (m+1) t-1+1=_
  omega

theorem match_letter (m : ℕ) (t : LTerm) (x : O) :
    Match (γ m) ((Alg).act (term Alg z t) x) (letter z m (label m t) x) := by
  have E := RealizeAbstractTables.table Alg z (m+1) (RealizeAbstractTables.strict Alg z (Nat.lt_succ_self m)) t
  unfold letter
  rw [label_value]
  exact E.act x

theorem run_append {K : Type*} (f : K → O → O) (x : O) (l r : List K) :
    DotRecoverFullOrbitFiniteBound.run f x (l++r)=
      DotRecoverFullOrbitFiniteBound.run f (DotRecoverFullOrbitFiniteBound.run f x l) r := by
  induction l generalizing x with
  | nil => rfl
  | cons a l IH => exact IH (f a x)

theorem run_reverse (l : List LTerm) (x : O) :
    DotRecoverFullOrbitFiniteBound.run (fun t=>(Alg).act (term Alg z t)) x l.reverse=
      RealizeLaverLists.run Alg (l.map (term Alg z)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons t l IH =>
    rw [List.reverse_cons,run_append,IH]
    rfl

theorem factors_action (w : Code) (x : O) :
    (Alg).act (RealizeQiSource.eval Cmp z w) x=
      RealizeLaverLists.run Alg ((RealizeQiFactors.factors w).map (term Alg z)) x := by
  have H := RealizeLaverLists.extend_act (L:=universeLaws ho)
    (f:=id) (h:=fun _ _=>rfl) (d:=id) (fun _ _=>rfl)
    (RealizeQiSource.eval (RealizeLaverLists.composition Alg) (RealizeLaverLists.single Alg z) w) x
  simp only [id_eq] at H
  rw [RealizeQiFactors.project z (universeLaws ho),RealizeQiFactors.reassemble Alg z w] at H
  exact H

theorem factor_replace (m : ℕ) (l : List LTerm) (x : O) :
    Match (γ m)
      (DotRecoverFullOrbitFiniteBound.run (fun t=>(Alg).act (term Alg z t)) x l)
      (DotRecoverFullOrbitFiniteBound.run (letter z m) x (l.map (label m))) := by
  induction l generalizing x with
  | nil => exact Match.refl _ _
  | cons t l IH =>
    intro Low
    have A : (Alg).act (term Alg z t) x≤
        DotRecoverFullOrbitFiniteBound.run (fun t=>(Alg).act (term Alg z t)) x (t::l) :=
      run_ge _ (fun t x=>((Alg).act_strictMono (term Alg z t)).le_apply (x:=x)) ((Alg).act (term Alg z t) x) l
    have B : letter z m (label m t) x≤
        DotRecoverFullOrbitFiniteBound.run (letter z m) x ((t::l).map (label m)) :=
      run_ge (letter z m) (fun a x=>((Alg).act_strictMono (num Alg z (a.val+1))).le_apply (x:=x)) (letter z m (label m t) x) (l.map (label m))
    have C := match_letter z m t x (Low.elim (fun H=>Or.inl (A.trans H)) (fun H=>Or.inr (B.trans H)))
    change DotRecoverFullOrbitFiniteBound.run _ ((Alg).act (term Alg z t) x) l=
      DotRecoverFullOrbitFiniteBound.run _ (letter z m (label m t) x) (l.map (label m))
    change (DotRecoverFullOrbitFiniteBound.run _ ((Alg).act (term Alg z t) x) l≤γ m ∨
      DotRecoverFullOrbitFiniteBound.run _ (letter z m (label m t) x) (l.map (label m))≤γ m) at Low
    rw [C] at Low ⊢
    exact IH _ Low

/-- Uniform pumping: every moving representative exceeds the
cap after m+1 copies. This number is independent of the mover
and of the chosen ordinal point. -/
theorem pump (m : ℕ) (a : Letters m) (x : O) (H : x<letter z m a x) :
    γ m<(letter z m a)^[m+1] x := by
  let g := num Alg z (a.val+1)
  have L : (Alg).crit g≤x := le_of_not_gt (fun C=>H.ne ((Alg).crit_fix g x C).symm)
  have E (n : ℕ) : kappa Alg g n≤((Alg).act g)^[n] x := by
    induction n with
    | zero => exact L
    | succ n IH => rw [kappa,Function.iterate_succ_apply'];exact ((Alg).act_strictMono g).monotone IH
  have K : κ (m+1)≤kappa Alg g (m+1) := kappa_term Alg z _ _
  exact ((RealizeAbstractTables.strict Alg z (Nat.lt_succ_self m)).trans_le (gamma_le_kappa z (m+1))).trans_le
    (K.trans (E (m+1)))

/-- Global finite bounded-word representation, valid at every
ordinal simultaneously. At most 2^(m+1)*(m+1) pure letters
suffice at cap γ_m; the representation is independent of the
input point. -/
theorem bounded_word (m : ℕ) (w : Code) :
    ∃ l : List (Letters m),l.length≤2^(m+1)*(m+1) ∧
      ∀ x,Match (γ m) ((Alg).act (RealizeQiSource.eval Cmp z w) x)
        (DotRecoverFullOrbitFiniteBound.run (letter z m) x l) := by
  let l := (RealizeQiFactors.factors w).reverse
  obtain ⟨s,S,H⟩:=global_bound (letter z m)
    (fun a=>((Alg).act_strictMono (num Alg z (a.val+1))).monotone)
    (fun a x=>((Alg).act_strictMono (num Alg z (a.val+1))).le_apply (x:=x))
    (γ m) (m+1) (pump z m) (l.map (label m))
  refine ⟨s,by simpa [Letters] using S,fun x=>?_⟩
  have E := factor_replace z m l x
  have R := run_reverse z (RealizeQiFactors.factors w) x
  change DotRecoverFullOrbitFiniteBound.run _ x l=_ at R
  rw [R,←factors_action z w x] at E
  exact E.trans (H x)

#print axioms kappa_address
#print axioms factors_action
#print axioms pump
#print axioms bounded_word
end LogicUnity.CrossRepo.DotRecoverFullActualOrbitBound

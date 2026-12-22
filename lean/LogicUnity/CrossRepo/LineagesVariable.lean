import LogicUnity.CrossRepo.LineagesLocality

/-!
# One effective membership and comparison algorithm with the level supplied as data
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}
open RnBeyondCoreOmegaPowOmegaSq
variable {n k : ℕ}
open RnII3Canonical313 RnGeneralCoreHierarchy HeightWilkenTrace
open Proofs.Dec5.F (exists_firstStrictPair firstStrictPair_horizon)
open RnGeneralKappaRecursion
variable {r m : ℕ}
variable {L p q : Ord}
open Proofs.N56 (existsB existsB_spec forallB forallB_spec primrec_existsB primrec_forallB)
variable {c s i j : ℕ} {δ : Ord}
variable {N : ℕ} {α : Type} [Primcodable α]
set_option maxHeartbeats 1500000

abbrev Query := (ℕ × List Bool) × ℕ

theorem variable_span : Computable₂ spanTest := by
  let op (_ : ℕ) (v : List Bool) := cutBool (fetch v) (fun c => size c == 1)
  have z : Computable (fun q : Query => q.1.2) := Computable.snd.comp Computable.fst
  have G : Computable₂ (fun q : Query => fetch q.1.2) :=
    (fetch_comp.comp (z.comp Computable.fst) Computable.snd).to₂
  have T : Computable₂ (fun _ : Query => fun c => size c == 1) :=
    ((Primrec.beq.comp (primrec_size.comp Primrec.snd) (Primrec.const 1)).to_comp).to₂
  refine computable_iterate (step := op) radius_pr.to_comp Small
    (fun _ => small_of_le le_rfl) (fun _ _ b => b.2) primrec_firstArenaBool.to_comp
    (pre_cut G T Computable.snd) ?_
  intro N n x l v w
  exact cut_local l w

theorem variable_level : Computable₂ levelTest := by
  let op (n : ℕ) (v : List Bool) := cutBool (restartBelowLimit (fetch v)) (addRoot (spanTest (n+1)))
  have z : Computable (fun q : Query => q.1.2) := Computable.snd.comp Computable.fst
  have u : Computable (fun q : Query => q.1.1+1) :=
    Primrec.succ.to_comp.comp (Computable.fst.comp Computable.fst)
  have G : Computable₂ (fun q : Query × ℕ => fetch q.1.1.2) :=
    (fetch_comp.comp (z.comp (Computable.fst.comp Computable.fst)) Computable.snd).to₂
  have r : Computable₂ (fun q : Query => restartBelowLimit (fetch q.1.2)) :=
    (pre_run G Computable.snd).to₂
  have t : Computable₂ (fun q : Query => spanTest (q.1.1+1)) :=
    (variable_span.comp (u.comp Computable.fst) Computable.snd).to₂
  refine computable_iterate (step := op) radius_pr.to_comp Small
    (fun _ => small_of_le le_rfl) (fun _ _ b => b.2) primrec_firstArenaBool.to_comp
    (pre_cut r (pre_root t) Computable.snd) ?_
  intro N n x l v w
  exact cut_local l (fun _ a => restart_local a w)

theorem variable_run : Computable₂ runTest := by
  have f : Computable₂ (fun q : ℕ × ℕ => levelTest q.1) :=
    (variable_level.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  exact (pre_run f Computable.snd).to₂

def cachedStep (n : ℕ) (v : List Bool) (x : ℕ) : Bool :=
  bif runTest n x.unpair.2 then
    cycleCompare (levelTest n) (fun p => fetch v (Nat.pair p.1 p.2)) x.unpair.1 x.unpair.2
  else levelTest (n+1) x.unpair.1

theorem comp_cachedStep :
    Computable (fun q : Query => cachedStep q.1.1 q.1.2 q.2) := by
  have u : Computable (fun q : Query => q.1.1) := Computable.fst.comp Computable.fst
  have z : Computable (fun q : Query => q.1.2) := Computable.snd.comp Computable.fst
  have C : Computable (fun q : Query => q.2.unpair.1) :=
    Computable.fst.comp (Primrec.unpair.to_comp.comp Computable.snd)
  have D : Computable (fun q : Query => q.2.unpair.2) :=
    Computable.snd.comp (Primrec.unpair.to_comp.comp Computable.snd)
  have f : Computable₂ (fun q : Query => levelTest q.1.1) :=
    (variable_level.comp (u.comp Computable.fst) Computable.snd).to₂
  have g : Computable₂ (fun q : Query => fun p : ℕ × ℕ => fetch q.1.2 (Nat.pair p.1 p.2)) :=
    (fetch_comp.comp (z.comp Computable.fst)
      (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))).to₂
  exact Computable.cond (variable_run.comp u D) (pre_compare f g C D)
    (variable_level.comp (Primrec.succ.to_comp.comp u) C)

theorem variable_compare : Computable₂ levelCompare := by
  have V : Computable₂ (fun n x => levelCompare n (Nat.unpair x)) := by
    refine computable_iterate (limit := fun x => Nat.pair (radius x) (radius x))
      (Primrec₂.natPair.comp radius_pr radius_pr).to_comp SmallPair small_pair pair_bound
      (computable_compare3.comp Primrec.unpair.to_comp) comp_cachedStep ?_
    intro N n x u v w
    have E (a b) (s : Small N a) (t : Small N b) :
        fetch v (Nat.pair a b) = levelCompare n (a,b) := by
      have L : SmallPair N (Nat.pair a b) := by simp [SmallPair,s,t]
      simpa only [Nat.unpair_pair] using w _ L
    simp only [cachedStep,levelCompare,runTest]
    rw [compare_local (t := fun p => fetch v (Nat.pair p.1 p.2)) (v := levelCompare n) u.1 u.2 E]
  apply (V.comp Computable.fst (Primrec₂.natPair.to_comp.comp
    (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))).of_eq
  intro q
  simp

#print axioms variable_span
#print axioms variable_level
#print axioms variable_run
#print axioms variable_compare

end
end LogicUnity.CrossRepo.Lineages

import LogicUnity.CrossRepo.LineagesRadius
import LogicUnity.CrossRepo.LineagesLevelCompare

/-!
# Uniform computability of the bounded prefix tables with a variable local test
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

variable {fit : α → ℕ → Bool} {code len : α → ℕ}

theorem pre_step {prev : α → List Bool}
    (F : Computable₂ fit) (C : Computable code) (P : Computable prev) (J : Computable len) :
    Computable (fun x => prefixFitStep (fit x) (code x) (prev x) (len x)) := by
  let T := α × ℕ
  have c : Computable (fun q : T => code q.1) := C.comp Computable.fst
  have z : Computable (fun q : T => len q.1) := J.comp Computable.fst
  have s : Computable (fun q : T => q.2) := Computable.snd
  have a := (primrec_intervalCode 3).to_comp.comp (c.pair ((Computable.const 0).pair z))
  have b := (primrec_intervalCode 3).to_comp.comp
    (c.pair (s.pair (Primrec.nat_sub.to_comp.comp z s)))
  have u := primrec_safeCutBool.to_comp.comp a s
  have v := fetch_comp.comp (P.comp Computable.fst) s
  have t := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp u v)
    (Primrec.or.to_comp.comp (Primrec.beq.to_comp.comp s z) (F.comp Computable.fst b))
  have h := computable_existsB (Primrec.succ.to_comp.comp J) t.to₂
  apply (Computable.cond (Primrec.beq.to_comp.comp J (Computable.const 0))
    (Computable.const true) h).of_eq
  intro q
  by_cases e : len q = 0 <;> simp [prefixFitStep,e,fetch]

theorem pre_table (F : Computable₂ fit) (C : Computable code) (J : Computable len) :
    Computable (fun x => prefixFitTable (fit x) (code x) (len x)) := by
  have L := (Primrec.succ.comp primrec_size).to_comp.comp C
  have base : Computable (fun x => (List.range (size (code x)+1)).map (fun j => decide (j=0))) :=
    computable_range_map L ((Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide.to_comp).to₂
  let step (x : α) (v : ℕ × List Bool) :=
    (List.range (size (code x)+1)).map (prefixFitStep (fit x) (code x) v.2)
  have grow : Computable₂ step := by
    let U := α × ℕ × List Bool
    have q : Computable (fun y : U × ℕ => y.1.1) := Computable.fst.comp Computable.fst
    have y : Computable (fun z : U × ℕ => z.1.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.fst)
    have f : Computable₂ (fun x : U × ℕ => fit x.1.1) :=
      (F.comp (q.comp Computable.fst) Computable.snd).to₂
    exact (computable_range_map (L.comp Computable.fst)
      (pre_step f (C.comp q) y Computable.snd).to₂).to₂
  apply (Computable.nat_rec (h := step) J base grow).of_eq
  intro x
  induction len x with
  | zero => rfl
  | succ i ih => exact congrArg (fun v => step x (i,v)) ih

theorem pre_run (F : Computable₂ fit) (C : Computable code) :
    Computable (fun x => restartBelowLimit (fit x) (code x)) :=
  fetch_comp.comp (pre_table F C (primrec_size.to_comp.comp C)) (primrec_size.to_comp.comp C)

theorem pre_cut {allow : α → ℕ → Bool} (F : Computable₂ fit)
    (B : Computable₂ allow) (C : Computable code) :
    Computable (fun x => cutBool (fit x) (allow x) (code x)) := by
  let T := α × ℕ
  have c : Computable (fun q : T => code q.1) := C.comp Computable.fst
  have s : Computable (fun q : T => q.2) := Computable.snd
  have a := (primrec_intervalCode 3).to_comp.comp (c.pair ((Computable.const 0).pair s))
  have b := (primrec_suffixCode 3).to_comp.comp c s
  have l := Primrec.or.to_comp.comp (Primrec.beq.to_comp.comp s (Computable.const 0))
    (F.comp Computable.fst a)
  have r := Primrec.or.to_comp.comp (Primrec.beq.to_comp.comp s (primrec_size.to_comp.comp c))
    (B.comp Computable.fst b)
  exact computable_existsB ((Primrec.succ.comp primrec_size).to_comp.comp C)
    (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (primrec_safeCutBool.to_comp.comp c s) l) r).to₂

#print axioms pre_table
#print axioms pre_run
#print axioms pre_cut

end
end LogicUnity.CrossRepo.Lineages

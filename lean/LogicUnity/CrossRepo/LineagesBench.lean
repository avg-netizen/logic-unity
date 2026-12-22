import LogicUnity.CrossRepo.LineagesParameters

/-!
# Computing with variable membership and comparison parameters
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

variable {fit : α → ℕ → Bool} {test : α → ℕ × ℕ → Bool} {code len side : α → ℕ}

theorem pre_bench {allow : α → ℕ → Bool} (F : Computable₂ fit)
    (G : Computable₂ allow) (C : Computable code) (M : Computable len) :
    Computable (fun x => benchmarkCheck (fit x) (allow x) (code x) (len x)) := by
  let T := α × ℕ
  have c : Computable (fun q : T => code q.1) := C.comp Computable.fst
  have s : Computable (fun q : T => q.2) := Computable.snd
  have b := (primrec_suffixCode 3).to_comp.comp c s
  have l := fetch_comp.comp ((pre_table F C M).comp Computable.fst) s
  have r := Primrec.or.to_comp.comp (Primrec.beq.to_comp.comp s (primrec_size.to_comp.comp c))
    (G.comp Computable.fst b)
  exact computable_existsB ((Primrec.succ.comp primrec_size).to_comp.comp C)
    (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (primrec_safeCutBool.to_comp.comp c s) l) r).to₂

theorem pre_local (F : Computable₂ fit) (G : Computable₂ test) (C : Computable code) :
    Computable₂ (fun x => localTest (fit x) (test x) (code x)) := by
  have e : Computable (fun q : α × ℕ => code q.1) := C.comp Computable.fst
  exact (Primrec.and.to_comp.comp (F.comp Computable.fst Computable.snd)
    (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp (F.comp Computable.fst e))
      (G.comp Computable.fst (Computable.snd.pair e)))).to₂

theorem pre_compare (F : Computable₂ fit) (G : Computable₂ test)
    (C : Computable code) (D : Computable side) :
    Computable (fun x => cycleCompare (fit x) (test x) (code x) (side x)) := by
  let V := (α × ℕ) × ℕ
  have H := primrec_size.to_comp.comp D
  unfold cycleCompare
  apply computable_forallB H
  change Computable (fun p : α × ℕ => forallB (size (side p.1)) _)
  apply computable_forallB (H.comp Computable.fst)
  have u : Computable (fun q : V => q.1.1) := Computable.fst.comp Computable.fst
  have m : Computable (fun q : V => q.1.2) := Computable.snd.comp Computable.fst
  have e := (primrec_suffixCode 3).to_comp.comp (D.comp u) Computable.snd
  have f : Computable₂ (fun q : V => fit q.1.1) :=
    (F.comp (u.comp Computable.fst) Computable.snd).to₂
  have g : Computable₂ (fun q : V => test q.1.1) :=
    (G.comp (u.comp Computable.fst) Computable.snd).to₂
  have B := pre_local f g e
  exact (Primrec.or.to_comp.comp
    (Primrec.not.to_comp.comp (pre_bench f B (D.comp u) m)) (pre_bench f B (C.comp u) m)).to₂

theorem pre_root (F : Computable₂ fit) :
    Computable₂ (fun x => addRoot (fit x)) := by
  have a : Computable (fun q : α × ℕ => q.1) := Computable.fst
  have c : Computable (fun q : α × ℕ => q.2) := Computable.snd
  exact (Primrec.or.to_comp.comp (F.comp a c)
    (Primrec.and.to_comp.comp (light_primrec.to_comp.comp c)
      (Primrec.or.to_comp.comp (Primrec.beq.to_comp.comp (primrec_size.to_comp.comp c)
        (Computable.const 1))
        (F.comp a ((primrec_suffixCode 3).to_comp.comp c (Computable.const 1)))))).to₂

#print axioms pre_compare
#print axioms pre_root

end
end LogicUnity.CrossRepo.Lineages

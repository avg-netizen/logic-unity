import LogicUnity.CrossRepo.LineagesFit

/-!
# A computable table for iteration on inputs closed under the required subqueries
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

def fetch (v : List Bool) (i : ℕ) := v.getD i false

def cache (m : ℕ) (f : ℕ → Bool) : List Bool := (List.range (m+1)).map f

theorem fetch_cache (f : ℕ → Bool) (l : i ≤ m) : fetch (cache m f) i = f i :=
  range_map_lookup f false (Nat.lt_succ_of_le l)

theorem fetch_comp : Computable₂ fetch := (Primrec.list_getD false).to_comp

theorem comp_cache {f : α → ℕ → Bool} {m : α → ℕ} (F : Computable₂ f) (M : Computable m) :
    Computable (fun x => cache (m x) (f x)) :=
  computable_range_map (Primrec.succ.to_comp.comp M) F

/-- It suffices that the truncated table gives the right next row on the
queries made at this input. No correctness is needed outside its domain. -/
theorem computable_iterate {f : ℕ → ℕ → Bool} {limit : ℕ → ℕ}
    (L : Computable limit) (D : ℕ → ℕ → Prop) (good : ∀ x, D x x)
    (p : ∀ N i, D N i → i ≤ limit N) (F : Computable (f 0))
    {step : ℕ → List Bool → ℕ → Bool}
    (S : Computable (fun q : (ℕ × List Bool) × ℕ => step q.1.1 q.1.2 q.2))
    (ok : ∀ N n x, D N x → ∀ v, (∀ i, D N i → fetch v i = f n i) → step n v x = f (n+1) x) :
    Computable₂ f := by
  let go (N : ℕ) (v : ℕ × List Bool) := cache (limit N) (step v.1 v.2)
  have base : Computable (fun N => cache (limit N) (f 0)) :=
    comp_cache (f := fun _ => f 0) (F.comp Computable.snd).to₂ L
  have grow : Computable₂ go := by
    let T := ℕ × ℕ × List Bool
    have arg : Computable (fun q : T × ℕ => (q.1.2,q.2)) :=
      (Computable.snd.comp Computable.fst).pair Computable.snd
    exact (comp_cache (f := fun q : T => step q.2.1 q.2.2) (S.comp arg).to₂
      (L.comp Computable.fst)).to₂
  let rows (N : ℕ) (n : ℕ) : List Bool :=
    Nat.rec (cache (limit N) (f 0)) (fun k v => go N (k,v)) n
  have C : Computable (fun q : ℕ × ℕ => rows q.2 q.1) := by
    apply (Computable.nat_rec (h := fun (q : ℕ × ℕ) v => go q.2 v)
      Computable.fst (base.comp Computable.snd)
      (grow.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂).of_eq
    intro q
    rfl
  have eq (x n i : ℕ) (u : D x i) : fetch (rows x n) i = f n i := by
    induction n generalizing i with
    | zero => exact fetch_cache _ (p x i u)
    | succ n ih =>
      change fetch (cache (limit x) (step n (rows x n))) i = _
      rw [fetch_cache _ (p x i u)]
      exact ok x n i u _ ih
  apply (fetch_comp.comp C Computable.snd).of_eq
  intro q
  exact eq _ _ _ (good q.2)

#print axioms computable_iterate

end
end LogicUnity.CrossRepo.Lineages

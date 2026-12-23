import LogicUnity.CrossRepo.RoadCrossRootGenBudget
import LogicUnity.CrossRepo.RoadCrossRootLeafDigits

/-!
# CROSS-ROOT: the budget that a leaf of a given number of rows needs

* `pathLeaf_enough`: `pathLeaf epsStep n` reads `U` with `tapeFuel (U.length+3)`, if with any `n`.
* `expo_enough`, `leafG_enough`, `smallG_enough`: the same for the parser of blocks and for the two
  leaf readers of the recursive class, with the budget `rowsFuel U.length`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (pathLeaf readName expo cutAt selfAlt nextAlt pureAlt)
variable {k m n L : ℕ} {U : Pat}

/-- The budget for a block with at most `L` rows. -/
def rowsFuel (L : ℕ) : ℕ := tapeFuel (L+3)

theorem rowsFuel_mono {L M : ℕ} (h : L ≤ M) : rowsFuel L ≤ rowsFuel M := tapeFuel_mono (by omega)

theorem pathLeaf_enough {A : Tm} (l : U.length ≤ L) (h : pathLeaf epsStep n U = some A) :
    pathLeaf epsStep (rowsFuel L) U = some A := by
  have g := epsilon_jump
  refine pathLeaf_mono (rowsFuel_mono l) ?_
  have len : (stem++U).length = U.length+3 := by
    rw [List.length_append,show stem.length = 3 from rfl]; omega
  unfold Tm.pathLeaf at h ⊢
  split at h
  next c =>
    rw [if_pos c]
    obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,_,x,rx,_⟩ := endpointE_sound g hi
    have e := endpointE_enough g hi
    obtain ⟨r,q⟩ := digitsOf_enough g w rx (Nat.lt_succ_self _)
    rw [len] at e q
    rw [rowsFuel,e,Option.bind_some]
    unfold Tm.readName at h ⊢
    obtain ⟨r',hr,h⟩ := Option.bind_eq_some_iff.mp h
    have a : digitsOf epsStep _ (max n (tapeFuel (U.length+3))) _ = some r' :=
      dloop_mono (le_max_left _ _) (le_max_left _ _) hr
    have b : digitsOf epsStep _ (max n (tapeFuel (U.length+3))) _ = some r :=
      dloop_mono (le_max_right _ _) (le_max_right _ _) q
    obtain rfl : r' = r := Option.some.inj (a.symm.trans b)
    rw [q]; exact h
  next => cases h

/-- `Below` on blocks with at most `L` rows. -/
def BelowL (L : ℕ) (r r' : Pat → Option Tm) : Prop :=
  ∀ U A, U.length ≤ L → r U = some A → r' U = some A

/-- `r` on short blocks only. -/
def short (L : ℕ) (r : Pat → Option Tm) (U : Pat) : Option Tm := if U.length ≤ L then r U else none

theorem BelowL.short {r r' : Pat → Option Tm} (h : BelowL L r r') : Below (short L r) r' := by
  intro U A e
  unfold Gen.short at e
  split at e
  next l => exact h U A l e
  next => cases e

theorem cutAt_short (r : Pat → Option Tm) (l : U.length ≤ L) (i : ℕ) :
    cutAt (short L r) U i = cutAt r U i := by
  have a : short L r (U.take i) = r (U.take i) := if_pos (by rw [List.length_take]; omega)
  have b : ∀ p d, short L r (Tm.unlayer p d (U.drop i)) = r (Tm.unlayer p d (U.drop i)) :=
    fun p d => if_pos (by rw [Tm.unlayer,List.length_map,List.length_drop]; omega)
  have c : ∀ p d, short L r (Tm.unlayer p d ((U.drop i).drop 2)) =
      r (Tm.unlayer p d ((U.drop i).drop 2)) :=
    fun p d => if_pos (by rw [Tm.unlayer,List.length_map,List.length_drop,List.length_drop]; omega)
  unfold Tm.cutAt
  dsimp only
  rw [a,b,b,c]

theorem expo_enough (n L : ℕ) : ∀ k, BelowL L (expo (pathLeaf epsStep n) k)
    (expo (pathLeaf epsStep (rowsFuel L)) k)
  | 0, _, _, _, h => by cases h
  | k+1, U, A, l, h => by
    have ih := expo_enough n L k
    have s : (expo (pathLeaf epsStep (rowsFuel L)) (k+1) U).isSome = true := by
      have e : (expo (pathLeaf epsStep n) (k+1) U).isSome = true := by rw [h]; rfl
      unfold Tm.expo at e ⊢
      by_cases c1 : U = []
      · rw [if_pos c1]; rfl
      rw [if_neg c1] at e ⊢
      by_cases c2 : U = rootZero
      · rw [if_pos c2]; rfl
      rw [if_neg c2] at e ⊢
      have sub : ∀ {V : Pat} {q : Tm → Tm}, V.length ≤ L →
          ((expo (pathLeaf epsStep n) k V).map q).isSome = true →
          ((expo (pathLeaf epsStep (rowsFuel L)) k V).map q).isSome = true := by
        intro V q lV e
        rw [Option.isSome_map] at e ⊢
        obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp e
        rw [ih _ _ lV hA]; rfl
      exact isOr e (fun e => isOr e (fun e => isOr e (fun e => isOr e id
        (fun e => isIf e (sub (by rw [List.length_dropLast]; omega))))
        (fun e => isIf e (sub (by rw [List.length_take]; omega))))
        (firstSome_below (fun i e => cutAt_below ih.short i (by rw [cutAt_short _ l]; exact e)) _))
        (fun e => by
          obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp e
          show (pathLeaf epsStep (rowsFuel L) U).isSome = true
          rw [pathLeaf_enough l hB]; rfl)
    obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp s
    have rA := Tm.expo_reads (fun h => Tm.pathLeaf_sound epsilon_jump n h) _ h
    have rB := Tm.expo_reads (fun h => Tm.pathLeaf_sound epsilon_jump _ h) _ hB
    rw [hB,Tm.val_inj rB.1 rA.1 (rB.unique rA.2)]

/-- **A small block is read with the budget of its number of rows, or with none.** -/
theorem smallG_enough {t : NONote} (l : U.length ≤ L) (h : smallG n U = some t) :
    smallG (rowsFuel L) U = some t := by
  obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp h
  rw [smallG,expo_enough n L _ _ _ l hA]; exact h

/-- **So is a leaf.** -/
theorem leafG_enough {D : Desc} (l : U.length ≤ L) (h : leafG n U = some D) :
    leafG (rowsFuel L) U = some D := by
  unfold leafG at h ⊢
  cases e : describe (epsStep 5) (stem ++ U) with
  | some w => rw [e] at h; exact h
  | none =>
    rw [e] at h
    obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp (show (Tm.expo
      (pathLeaf epsStep n) (U.length+1) U).bind _ = some D from h)
    show (Tm.expo (pathLeaf epsStep (rowsFuel L)) (U.length+1) U).bind _ = some D
    rw [expo_enough n L _ _ _ l hA]; exact h

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.smallG_enough
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leafG_enough

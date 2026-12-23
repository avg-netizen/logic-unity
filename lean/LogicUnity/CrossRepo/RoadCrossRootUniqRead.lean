import LogicUnity.CrossRepo.RoadCrossRootUniqImage

/-!
# CROSS-ROOT: a fast reader for literal tapes

`rd` is the reader `descend` of the mixed language with two guards: a cut is tried only if the first row of
the step agrees, and a raised base only if its block stands somewhere in the rows. `rd_eq`: it is the same
function. The kernel can evaluate it on tapes of 60 rows.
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
section Reader
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
variable {T : ℕ → Pat} {P U : Pat} {R : Reader}

/-- The first row of the block agrees. -/
def hd1 : Pat → Option (List ℕ × ℕ) → Bool
  | [], _ => true
  | r::_, some r' => decide (r = r')
  | _::_, none => false

def rdMove (T : ℕ → Pat) (R : Reader) (U : Pat) : Option Mixed :=
  (List.range U.length).findSome? fun i =>
    let P := U.take i
    if hd1 (T (slot P)) U[i]? = true then
      let a := Placement.start T P
      if U.take a.fixed.length = a.fixed then (R P).bind (fun p => a.read R U (PointerCover.Stack.Mixed.Parse.finish T R p))
      else none
    else none

/-- The block stands somewhere in the rows. -/
def occ (T : ℕ → Pat) (P : Pat) : Bool :=
  (List.range P.length).any fun i => (T (slot (P.take i))).isPrefixOf (P.drop i)

def rd : ℕ → (ℕ → Pat) → Reader
  | 0, _, P => if P = factorRows then some .seed else none
  | n+1, T, P =>
    if P = factorRows then some .seed
    else if P.take 5 = factorRows ∧ (T 5).length + 19 ≤ P.length then
      rdMove T (rd n T) P <|> (if occ (nextBase T) P = true then (rd n (nextBase T) P).map Mixed.raise else none)
    else none

theorem findSome_congr {α β : Type*} {f g : α → Option β} : ∀ (l : List α), (∀ x ∈ l, f x = g x) →
    l.findSome? f = l.findSome? g
  | [], _ => rfl
  | x::l, h => by
    rw [List.findSome?_cons,List.findSome?_cons,h x List.mem_cons_self,
      findSome_congr l fun y m => h y (List.mem_cons_of_mem _ m)]

/-- The fixed rows begin with the first part and the step. -/
theorem fixed_eq (T : ℕ → Pat) (P : Pat) : ∃ Z, (Placement.start T P).fixed = P ++ (T (slot P) ++ Z) := by
  refine ⟨writeAt (atBlock P) [] (slot P) (slot P+(T (slot P)).length),?_⟩
  change firstRows T P [] = _
  unfold firstRows
  simp [Diagram.baseStep,inscribe,Product.attach]

theorem fixed_drop {i : ℕ} 
    (h : U.take (Placement.start T (U.take i)).fixed.length = (Placement.start T (U.take i)).fixed) :
    ∃ Z, U.drop i = T (slot (U.take i)) ++ Z := by
  obtain ⟨Z,e⟩ := fixed_eq T (U.take i)
  have k : U = (Placement.start T (U.take i)).fixed ++ U.drop (Placement.start T (U.take i)).fixed.length := by
    conv_lhs => rw [← List.take_append_drop (Placement.start T (U.take i)).fixed.length U,h]
  rw [e,List.append_assoc,List.append_assoc] at k
  refine ⟨Z ++ U.drop (U.take i ++ (T (slot (U.take i)) ++ Z)).length,?_⟩
  exact List.append_cancel_left ((List.take_append_drop i U).trans k)

theorem rdMove_eq (T : ℕ → Pat) (R : Reader) : rdMove T R = readMove T R := by
  funext U
  refine findSome_congr _ fun i m => ?_
  dsimp only
  by_cases h : U.take (Placement.start T (U.take i)).fixed.length = (Placement.start T (U.take i)).fixed
  · obtain ⟨Z,e⟩ := fixed_drop h
    have q : hd1 (T (slot (U.take i))) U[i]? = true := by
      have : U[i]? = (U.drop i)[0]? := by rw [List.getElem?_drop,Nat.add_zero]
      rw [this,e]
      cases T (slot (U.take i)) with
      | nil => rfl
      | cons r t => simp [hd1]
    rw [if_pos q]
  · rw [if_neg h]; split_ifs <;> rfl

theorem large_ext (T : ℕ → Pat) (j : ℕ) : ∃ Z, largeRows T j = T j ++ Z := by
  simp only [largeRows,capStep,movePosition,Product.attach,List.append_assoc]
  exact ⟨_,rfl⟩

theorem occ_of {i : ℕ} {Z : Pat} (l : i < P.length) (e : P.drop i = T (slot (P.take i)) ++ Z) : occ T P = true :=
  List.any_eq_true.mpr ⟨i,List.mem_range.mpr l,List.isPrefixOf_iff_prefix.mpr ⟨Z,e.symm⟩⟩

theorem occ_large (h : occ (largeRows T) P = true) : occ T P = true := by
  obtain ⟨i,l,h⟩ := List.any_eq_true.mp h
  obtain ⟨Z,e⟩ := List.isPrefixOf_iff_prefix.mp h
  obtain ⟨Y,f⟩ := large_ext T (slot (P.take i))
  rw [f,List.append_assoc] at e
  exact occ_of (List.mem_range.mp l) e.symm

/-- Rows with a base contain a block of the base. -/
theorem occ_read : ∀ (n : ℕ) (T : ℕ → Pat) (P : Pat), (PointerCover.Stack.Mixed.Parse.descend n T P).isSome = true →
    P = factorRows ∨ occ T P = true
  | 0, T, P, h => by
    rw [PointerCover.Stack.Mixed.Parse.descend] at h
    split at h
    · left; assumption
    · cases h
  | n+1, T, P, h => by
    rw [PointerCover.Stack.Mixed.Parse.descend] at h
    split at h
    · left; assumption
    split at h
    swap
    · cases h
    rw [either] at h
    rcases h with h|h
    · right
      obtain ⟨p,h⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨i,l,y⟩ := found h
      dsimp only at y
      split at y
      · rename_i z
        obtain ⟨Z,e⟩ := fixed_drop z
        exact occ_of l e
      · cases y
    · rw [Option.isSome_map,nextBase_eq] at h
      rcases occ_read n _ P h with h|h
      · exact .inl h
      · exact .inr (occ_large h)

theorem rd_eq : ∀ (n : ℕ) (T : ℕ → Pat), rd n T = PointerCover.Stack.Mixed.Parse.descend n T
  | 0, _ => rfl
  | n+1, T => by
    funext P
    rw [rd,PointerCover.Stack.Mixed.Parse.descend,rd_eq n T,rd_eq n (nextBase T),rdMove_eq]
    by_cases a : P = factorRows
    · rw [if_pos a,if_pos a]
    rw [if_neg a,if_neg a]
    have : (if occ (nextBase T) P = true then (PointerCover.Stack.Mixed.Parse.descend n (nextBase T) P).map Mixed.raise else none)
        = (PointerCover.Stack.Mixed.Parse.descend n (nextBase T) P).map Mixed.raise := by
      split
      · rfl
      next h =>
        cases e : PointerCover.Stack.Mixed.Parse.descend n (nextBase T) P with
        | none => rfl
        | some p => exact ((occ_read n (nextBase T) P (by rw [e]; rfl)).elim a h).elim
    rw [this]
end Reader

/-- The step at slot 5, written out. -/
def base5 : Pat := [([3,4,5,6],1),([0,1,2,5,6,7],3)]
theorem base5_eq : epsStep 5 = base5 := by decide +kernel

/-- `describe` for a tape with its first three rows removed. -/
def descF (V : Pat) : Option Expr :=
  (rd (V.length - 20) (PointerCover.Stack.Mixed.Parse.extendBase base5) V).map Mixed.Normal.form

theorem descF_eq (V : Pat) : describe (epsStep 5) (stem ++ V) = descF V := by
  have n : ((PointerCover.Stack.Mixed.Parse.extendBase base5) 5).length + 18 = 20 := by decide +kernel
  rw [describe,PointerCover.Stack.Mixed.Parse.decode,List.take_left,if_pos rfl,List.drop_left,
    PointerCover.Stack.Mixed.Parse.readRows,← rd_eq,base5_eq,n,descF]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

import LogicUnity.CrossRepo.CodexCrossRootUnsplit

/-!
# CROSS-ROOT. A parser for words with arbitrary linked coefficients

The grammar uses the words and closures of OrdE. Coefficients need
only pass the finite Pre test. The parser records a list of operations,
so none of the coefficient names has to be known before parsing.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose (advance_step)
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open StandIns
open RawMacroLeaves (Ranked)
open BOGainMultiplication (stub)
open Nat.Partrec (Code)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q U V W D Z : Pat} {x y z a b d : O} {k m n p : ℕ} {T : ℕ → Pat}
    {F : O → O} {i j : CutAddr} {c : Code}

namespace Words
open RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open Back (Pre)
open RoadCrossRoot.NOrdE (SC Tools SL OS OkL)
open OutsideFour (cat cap lap lim Lim sp)
variable {A B J X Y : Pat} {r s t : List (ℕ × Pat)} {g h : ℕ}

abbrev Script := List (ℕ × Pat)
def merge (r s : Script) : Script := r ++ s ++ [(3,[])]
def shut (k : ℕ) (r : Script) : Script := r ++ [(k,[])]
def capAt (g : ℕ) (V : Pat) := V ++ [nodeRow g (g+V.length)]
def lapAt (g : ℕ) (V : Pat) := capAt g V ++ [nodeRow (g+V.length) (g+V.length+1)]

inductive ReadsW : ℕ → Pat → Script → Prop where
  | self (g : ℕ) : ReadsW g [stub g] [(0,[])]
  | coef (g : ℕ) (p : ℕ) (h : p ≤ 1) {V : Pat} (v : Pre V) (l : V ≠ []) :
      ReadsW g (relabel p (g-4) V) [(p+1,V)]
  | cat {g : ℕ} {V W : Pat} {r s : Script} (v : ReadsW g V r) (w : ReadsW (g+V.length) W s) :
      ReadsW g (V++W) (merge r s)
  | cap {g : ℕ} {V : Pat} {r : Script} (v : ReadsW g V r) : ReadsW g (capAt g V) (shut 4 r)
  | lap {g : ℕ} {V : Pat} {r : Script} (v : ReadsW g V r) : ReadsW g (lapAt g V) (shut 5 r)

theorem ReadsW.pos (h : ReadsW g V r) : 0 < V.length := by
  induction h with
  | self => simp
  | coef _ _ _ _ h => simpa [relabel] using List.length_pos_iff.mpr h
  | cat _ _ a _ => simp; omega
  | cap => simp [capAt]
  | lap => simp [lapAt]

def one (p g : ℕ) (V : Pat) : Option Script :=
  let W := unlayer p (g-4) V
  if W ≠ [] ∧ Back.preB W = true ∧ V = relabel p (g-4) W then some [(p+1,W)] else none

def initial (g : ℕ) (V : Pat) : Option Script :=
  (if V = [stub g] then some [(0,[])] else none).orElse fun _ =>
    (one 0 g V).orElse fun _ => one 1 g V

@[rcomp] theorem c_one : Computable fun p : ℕ × ℕ × Pat => one p.1 p.2.1 p.2.2 := by
  unfold one; comp
@[rcomp] theorem c_initial : Computable fun p : ℕ × Pat => initial p.1 p.2 := by
  unfold initial; comp
@[rcomp] theorem c_capAt : Computable fun p : ℕ × Pat => capAt p.1 p.2 := by unfold capAt; comp
@[rcomp] theorem c_lapAt : Computable fun p : ℕ × Pat => lapAt p.1 p.2 := by unfold lapAt; comp
@[rcomp] theorem c_merge : Computable fun p : Script × Script => merge p.1 p.2 := by unfold merge; comp
@[rcomp] theorem c_shut : Computable fun p : ℕ × Script => shut p.1 p.2 := by unfold shut; comp

def plan : ℕ → ℕ → Pat → Option Script
  | 0, _, _ => none
  | k+1, g, V =>
    (initial g V).orElse fun _ =>
      (if V = capAt g V.dropLast then (plan k g V.dropLast).map (shut 4) else none).orElse fun _ =>
      (if V = lapAt g V.dropLast.dropLast then (plan k g V.dropLast.dropLast).map (shut 5)
        else none).orElse fun _ =>
      let a := (List.range V.length).find? fun i =>
        (plan k g (V.take i)).isSome && (plan k (g+(V.take i).length) (V.drop i)).isSome
      a.bind fun i => (plan k g (V.take i)).bind fun t =>
        (plan k (g+(V.take i).length) (V.drop i)).map (merge t)

@[rcomp] theorem c_plan : Computable fun p : ℕ × ℕ × Pat => plan p.1 p.2.1 p.2.2 := by
  comp_rec fun p => p.1


open RoadCrossRoot.Compose.Tm (unlayer_relabel orElse_left orElse_right)

theorem one_reads (l : p ≤ 1) (a : one p g V = some s) : ReadsW g V s := by
  unfold one at a
  dsimp only at a
  split at a
  next e =>
    cases a
    have z := ReadsW.coef g p l (Back.preB_iff.mp e.2.1) e.1
    rwa [←e.2.2] at z
  next => cases a

theorem choose_some {α : Type} {a : Option α} {b : Unit → Option α} {r : α}
    (e : a.orElse b = some r) : a = some r ∨ b () = some r := by
  cases a with
  | none => exact .inr e
  | some => exact .inl e

theorem initial_reads (a : initial g V = some s) : ReadsW g V s := by
  unfold initial at a
  rcases choose_some a with a|a
  · split at a
    next e => cases a; rw [e]; exact .self _
    next => cases a
  rcases choose_some a with a|a
  · exact one_reads (by decide) a
  exact one_reads le_rfl a

theorem plan_reads (a : plan k g V = some s) : ReadsW g V s := by
  induction k generalizing g V s with
  | zero => cases a
  | succ k ih =>
    rw [plan] at a
    rcases choose_some a with a|a
    · exact initial_reads a
    rcases choose_some a with a|a
    · split at a
      next e =>
        obtain ⟨t,b,rfl⟩ := Option.map_eq_some_iff.mp a
        exact e.symm ▸ (ih b).cap
      next => cases a
    rcases choose_some a with a|a
    · split at a
      next e =>
        obtain ⟨t,b,rfl⟩ := Option.map_eq_some_iff.mp a
        exact e.symm ▸ (ih b).lap
      next => cases a
    obtain ⟨i,_,a⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨r,b,a⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨t,c,rfl⟩ := Option.map_eq_some_iff.mp a
    simpa only [List.take_append_drop] using (ih b).cat (ih c)

theorem ReadsW.plan_yes (v : ReadsW g V r) (l : V.length < k) : (plan k g V).isSome = true := by
  induction v generalizing k with
  | self g =>
    obtain _|k := k
    · omega
    rw [plan]; apply orElse_left
    simp [initial]
  | @coef g p a W v n =>
    obtain _|k := k
    · omega
    rw [plan]; apply orElse_left
    unfold initial; apply orElse_right
    have e : (one p g (relabel p (g-4) W)).isSome = true := by
      simp [one,unlayer_relabel,n,Back.preB_iff.mpr v]
    rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl
    · exact orElse_left e
    exact orElse_right e
  | @cat g V W r s a b i j =>
    obtain _|k := k
    · omega
    have p := a.pos
    have q := b.pos
    rw [List.length_append] at l
    rw [plan]; apply orElse_right; apply orElse_right; apply orElse_right
    let pred := fun n =>
      (plan k g ((V++W).take n)).isSome && (plan k (g+((V++W).take n).length) ((V++W).drop n)).isSome
    have h : pred V.length = true := by
      simp only [pred,List.take_left,List.drop_left,i (k:=k) (by omega),j (k:=k) (by omega)]
      rfl
    have t : ∃ n, (List.range (V++W).length).find? pred = some n := by
      cases d : (List.range (V++W).length).find? pred with
      | none => exact (List.find?_eq_none.mp d _ (List.mem_range.mpr (by rw [List.length_append]; omega)) h).elim
      | some => exact ⟨_,rfl⟩
    obtain ⟨n,e⟩ := t
    have t := List.find?_some e
    dsimp only [pred] at t
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨_,b⟩ := Option.isSome_iff_exists.mp b
    obtain ⟨_,c⟩ := Option.isSome_iff_exists.mp c
    dsimp only [pred] at e
    simp only [e,Option.bind_some,b,c,Option.map_some,Option.isSome_some]
  | @cap g V r _ ih =>
    obtain _|k := k
    · omega
    rw [plan]; apply orElse_right; apply orElse_left
    simp only [capAt,List.length_append,List.length_singleton] at l
    simp [capAt,ih (k:=k) (by omega)]
  | @lap g V r _ ih =>
    obtain _|k := k
    · omega
    rw [plan]; apply orElse_right; apply orElse_right; apply orElse_left
    simp only [lapAt,capAt,List.length_append,List.length_singleton] at l
    simp [lapAt,capAt,ih (k:=k) (by omega)]

end Words
end LogicUnity.CrossRepo.CodexCrossRoot


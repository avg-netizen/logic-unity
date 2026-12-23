import LogicUnity.CrossRepo.RoadCrossRootOpsClosed
import LogicUnity.CrossRepo.RoadCrossRootWqoTrb

/-!
# CROSS-ROOT: the exponent of a block of the product class, with a table

`expP` tests every piece with `descT`, which enumerates trees; on a piece that is no tree this is almost all of the time. Here the test is `rdB`
(tables over the normal form), the cuts come before the leaves, and every piece is read once.
* **`expY_eq`**: `expY U = expQ U` for every tape `U`; `run_expM`: from every right table.
* **`expY_calls`**: the calls of the reader, together with the calls of the literal tests in one leaf reading for each entry of the final table, are
  at most `600*(rows+3)^13`. That each entry is read once is read off the program. Calls, not time.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
variable {U V W X Y T : Pat} {i k : ℕ} {A B : Te Ix} {rec : Pat → Option (Te Ix)}

/-! ## The leaves -/

/-- The term of a described block, from any reader that is `descT`. -/
def descR (f : Pat → Option Desc) (h : f = descT) (U : Pat) : Option (Te Ix) :=
  match e : f U with
  | none => none
  | some D => some (.ep ⟨D,(descT_sound ((congrFun h U).symm.trans e)).ok⟩ .z)
theorem descR_eq (f : Pat → Option Desc) (h : f = descT) (U : Pat) : descR f h U = descI U := by subst h; rfl

/-- The leaf: an assembled block or a tree. -/
def leafI (U : Pat) : Option (Te Ix) :=
  ((expoP (rowsFuel U.length) U).1.map ofTmZ).orElse fun _ => descR rdB rdB_fun U
theorem leafI_eq (U : Pat) : leafI U = (asmI U).orElse fun _ => descI U := by rw [leafI,expoP_eq,descR_eq]; rfl

/-- The calls inside one leaf reading. -/
def leafICost (U : Pat) : ℕ := (expoP (rowsFuel U.length) U).2.tk + litAll U + 1
theorem leafICost_le (l : X.length ≤ U.length) : leafICost X ≤ 270*(U.length+3)^10 := by
  have a := expoP_calls (rowsFuel X.length) X
  have b := litAll_calls X
  have c := Nat.pow_le_pow_left (Nat.add_le_add_right l 3) 10
  have d := Nat.pow_le_pow_right (show 0 < X.length+3 by omega) (show 7 ≤ 10 by omega)
  have e := Nat.pow_pos (n:=10) (show 0 < U.length+3 by omega)
  unfold leafICost
  omega

/-! ## The round in the new order -/

def roundP (rec : Pat → Option (Te Ix)) (U : Pat) : Option (Te Ix) :=
  ((selfP rec U).orElse fun _ => firstSome (cutMul rec U) U.length).orElse fun _ => leafI U

theorem expP_short (l : X.length < k) : expP k X = expQ X := by
  cases e : expP k X with
  | some A => exact (expQ_eq e).symm
  | none =>
    cases e' : expQ X with
    | none => rfl
    | some A =>
      have := (expQ_iff.mp (by rw [e']; rfl)).ex k l
      rw [e] at this; cases this

theorem cutMul_congr {rec' : Pat → Option (Te Ix)} (h : ∀ X : Pat, X.length < U.length → rec X = rec' X) (i : ℕ) : cutMul rec U i = cutMul rec' U i := by
  unfold cutMul
  dsimp only
  by_cases c : 0 < i ∧ i < U.length
  swap
  · rw [if_neg c,if_neg c]
  rw [if_pos c,if_pos c,h (U.take i) (by rw [List.length_take]; omega),
    h (unlayer 0 i (U.drop i)) (by rw [unlayer_len,List.length_drop]; omega),
    h (unlayer 1 i (U.drop i)) (by rw [unlayer_len,List.length_drop]; omega)]

theorem selfP_congr {rec' : Pat → Option (Te Ix)} (h : ∀ X : Pat, X.length < U.length → rec X = rec' X) : selfP rec U = selfP rec' U := by
  unfold selfP
  split
  next c =>
    rw [h U.dropLast]
    have := List.length_pos_iff.mpr c.1
    rw [List.length_dropLast] at this ⊢; omega
  · rfl

/-- Two first answers in different orders are equal if all answers agree. -/
theorem orElse_swap {α : Type} {a b : Option α} (h : ∀ x y, a = some x → b = some y → x = y) :
    (a.orElse fun _ => b) = b.orElse fun _ => a := by
  cases a with
  | none => cases b <;> rfl
  | some x => cases b with
    | none => rfl
    | some y => exact congrArg some (h x y rfl rfl)

theorem orElse_join {α : Type} (a b c : Option α) : ((a.orElse fun _ => b).orElse fun _ => c) = a.orElse fun _ => b.orElse fun _ => c := by
  cases a <;> rfl

/-- **The new order changes nothing.** -/
theorem round_eq (U : Pat) : roundP expQ U = expQ U := by
  have h : ∀ X : Pat, X.length < U.length → expQ X = expP U.length X := fun X l => (expP_short l).symm
  unfold roundP
  rw [selfP_congr h,show cutMul expQ U = _ from funext (cutMul_congr h),leafI_eq,expQ,expP]
  have a : ∀ {A}, asmI U = some A → ReadsP U A := asmI_reads
  have d : ∀ {A}, descI U = some A → ReadsP U A := descI_reads
  have s : ∀ {A}, selfP (expP U.length) U = some A → ReadsP U A := fun h => by
    unfold selfP at h
    split at h
    next e =>
      obtain ⟨a,p,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [e.2]; exact (expP_reads p).self e.1
    next => cases h
  have c : ∀ {A}, firstSome (cutMul (expP U.length) U) U.length = some A → ReadsP U A := fun h => by
    obtain ⟨i,h⟩ := firstSome_some h
    exact (cutMul_good (fun h => expP_good _ h) h).1
  have l : ∀ {A}, ((asmI U).orElse fun _ => descI U) = some A → ReadsP U A := fun h => (Compose.Tm.orElse_cases h).elim a d
  rw [orElse_join ((asmI U).orElse fun _ => descI U)]
  refine orElse_swap fun x y p q => ?_
  exact ReadsP.unique ((Compose.Tm.orElse_cases p).elim s c) (l q)

/-! ## The program -/

structure YT where
  tb : Tab Pat (Option (Te Ix))
  /-- the number of calls -/
  tk : ℕ
def YT.start : YT := ⟨.nil,0⟩
abbrev YM := Prog YT

def memoY (U : Pat) (m : Unit → YM (Option (Te Ix))) : YM (Option (Te Ix)) := fun s =>
  match s.tb.look U with
  | some v => (v,{s with tk := s.tk+1})
  | none => let r := m () s; (r.1,⟨r.2.tb.add U r.1,r.2.tk+1⟩)

def cutY (g : Pat → YM (Option (Te Ix))) (U : Pat) (i : ℕ) : YM (Option (Te Ix)) :=
  let V := U.take i; let R := U.drop i
  let W₀ := unlayer 0 i R; let W₁ := unlayer 1 i R
  if 0 < i ∧ i < U.length then
    (if U = product V W₀ then (g V).bnd fun A => (g W₀).bnd fun B => ret (some (Te.add A B)) else ret none).els
      fun _ => if U = layer 1 V W₁ then (g V).bnd fun A => (g W₁).bnd fun B => ret (some (Te.mulPow A B)) else ret none
  else ret none

def roundY (g : Pat → YM (Option (Te Ix))) (U : Pat) : YM (Option (Te Ix)) :=
  ((if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then (g U.dropLast).bnd fun A => ret (some (Te.mulPow A A)) else ret none).els
    fun _ => fst1 (cutY g U) (List.range U.length)).els fun _ s => (leafI U,s)

def expM : ℕ → Pat → YM (Option (Te Ix))
  | 0, _ => ret none
  | k+1, U => memoY U fun _ => roundY (expM k) U

/-! ## Value and cost -/

def YOK (s : YT) : Prop := ∀ X v, s.tb.look X = some v → v = expQ X
theorem YT.start_ok : YOK .start := by intro _ _ h; cases h

/-- The calls so far, with those inside the leaf readings of every tape in the table. -/
def YT.all (s : YT) : ℕ := s.tk + s.tb.cost leafICost

def ySys (fam : Finset Pat) (Q R : ℕ) : Sys YT where
  I := YOK
  φ s := s.all + Q*miss fam s.tb
  F s t := Kept List.length R s.tb t.tb
  refl _ := .refl
  tr h h' := h.tr h'

theorem run_memoY {fam : Finset Pat} {Q R c : ℕ} {m : Unit → YM (Option (Te Ix))} (hU : U ∈ fam) (hR : U.length < R) (hc : c+leafICost U ≤ Q)
    (body : Run (ySys fam Q U.length) (m ()) (· = expQ U) c) : Run (ySys fam Q R) (memoY U m) (· = expQ U) 1 := by
  intro s i
  unfold memoY
  cases h : s.tb.look U with
  | some v =>
    refine ⟨i _ _ h,i,(ySys fam Q R).refl _,?_⟩
    show s.tk+1+s.tb.cost leafICost+Q*miss fam s.tb ≤ s.tk+s.tb.cost leafICost+Q*miss fam s.tb+1; omega
  | none =>
    obtain ⟨a,b,d,e⟩ := body s i
    refine ⟨a,fun X' v' h' => ?_,Kept.add d hR hR.le,?_⟩
    · rw [show Tab.look _ X' = _ from Tab.look_add _ _ _ _] at h'
      split at h'
      next q => rw [← q,← a]; exact (Option.some.inj h').symm
      next => exact b _ _ h'
    · show (m () s).2.tk+1+((m () s).2.tb.add U _).cost leafICost+Q*miss fam ((m () s).2.tb.add U _) ≤ s.tk+s.tb.cost leafICost+Q*miss fam s.tb+1
      have := Nat.mul_le_mul_left Q (miss_add (v:=(m () s).1) hU (d U le_rfl h))
      rw [Nat.mul_add,Nat.mul_one] at this
      rw [Tab.cost_add]
      have e : (m () s).2.tk+(m () s).2.tb.cost leafICost+Q*miss fam (m () s).2.tb ≤ s.tk+s.tb.cost leafICost+Q*miss fam s.tb+c := e
      omega

section
variable {fam : Finset Pat} {Q : ℕ} {g : Pat → YM (Option (Te Ix))}

theorem run_cutY (iU : InU V U) (rd : ∀ X, InU V X → X.length < U.length → Run (ySys (famOf V) Q U.length) (g X) (· = rec X) 1) (i : ℕ) :
    Run (ySys (famOf V) Q U.length) (cutY g U i) (· = cutMul rec U i) 4 := by
  unfold cutY cutMul
  dsimp only
  refine Run.ite (fun c => ?_) fun _ => .ret rfl _
  have hV := rd _ (iU.take i) (by rw [List.length_take]; omega)
  have lV : (U.take i).length = i := List.length_take_of_le c.2.le
  have cut : ∀ {Z : Pat}, U = U.take i ++ Z → Z = U.drop i := fun e => by
    have := congrArg (List.drop i) e
    rwa [List.drop_append_of_le_length lV.ge,List.drop_take_self,List.nil_append,eq_comm] at this
  refine Run.mono (c:=2+2) (Run.els (Run.ite (fun e => ?_) fun _ => .ret rfl _) fun _ => Run.ite (fun e => ?_) fun _ => .ret rfl _) le_rfl
  · have l : (unlayer 0 i (U.drop i)).length = U.length-i := by rw [unlayer_len,List.length_drop]
    have hW := rd (unlayer 0 i (U.drop i)) (iU.sub0 (A:=i) (by omega) (by
      rw [product_relabel,lV] at e
      rw [cut e,List.take_of_length_le (by rw [l,List.length_drop])])) (by omega)
    refine Run.bnd (c:=1) (c':=1) hV fun A _ => ?_
    refine Run.eq (Run.bnd (c:=1) (c':=0) (f:=fun B => ret (some (Te.add A B))) (g:=fun B => some (Te.add A B)) hW fun B _ => .ret rfl _) ?_
    cases rec (unlayer 0 i (U.drop i)) <;> rfl
  · have l : (unlayer 1 i (U.drop i)).length = U.length-i := by rw [unlayer_len,List.length_drop]
    have hW := rd (unlayer 1 i (U.drop i)) (iU.sub (A:=i) Nat.one_pos c.1 (by omega) (by omega) (by
      rw [layer,lV] at e
      rw [cut e,List.take_of_length_le (by rw [l,List.length_drop])])) (by omega)
    refine Run.bnd (c:=1) (c':=1) hV fun A _ => ?_
    refine Run.eq (Run.bnd (c:=1) (c':=0) (f:=fun B => ret (some (Te.mulPow A B))) (g:=fun B => some (Te.mulPow A B)) hW fun B _ => .ret rfl _) ?_
    cases rec (unlayer 1 i (U.drop i)) <;> rfl

theorem run_roundY (iU : InU V U) (rd : ∀ X, InU V X → X.length < U.length → Run (ySys (famOf V) Q U.length) (g X) (· = rec X) 1) :
    Run (ySys (famOf V) Q U.length) (roundY g U) (· = roundP rec U) (1+(V.length+1)*4) := by
  unfold roundY roundP
  refine Run.mono (c:=(1+(V.length+1)*4)+0) (Run.els (Run.els ?_ fun _ => ?_) fun _ => ?_) le_rfl
  · refine Run.ite (fun c => ?_) fun _ => .ret rfl _
    have l := List.length_pos_iff.mpr c.1
    refine Run.eq (Run.bnd (c:=1) (c':=0) (f:=fun A => ret (some (Te.mulPow A A))) (g:=fun A => some (Te.mulPow A A))
      (rd _ (by rw [List.dropLast_eq_take]; exact iU.take _) (by rw [List.length_dropLast] at l ⊢; omega)) fun B _ => .ret rfl _) ?_
    cases rec U.dropLast <;> rfl
  · rw [firstSome_find]
    exact Run.fst1 _ (fun i _ => run_cutY iU rd i) (by rw [List.length_range]; have := iU.len; omega)
  · exact .ret rfl _
end

/-- The price of one tape. -/
def yQ (n : ℕ) : ℕ := 5*(n+1)+270*(n+3)^10

/-- **From every right table**: the answer is that of `expQ`, the table stays right. -/
theorem run_expM (V : Pat) : ∀ (k : ℕ) (U : Pat) (R : ℕ), InU V U → U.length < k → U.length < R →
    Run (ySys (famOf V) (yQ V.length) R) (expM k U) (· = expQ U) 1
  | 0, _, _, _, l, _ => absurd l (Nat.not_lt_zero _)
  | k+1, U, R, iU, l, hR => by
    rw [expM]
    refine run_memoY (fam_iff.mpr iU) hR (c:=1+(V.length+1)*4) (by have := leafICost_le iU.len; unfold yQ; omega) ?_
    exact (run_roundY iU fun X h q => run_expM V k X _ h (by omega) q).eq (round_eq U)

/-- One block, over a table. -/
def blkY (U : Pat) : YM (Option (Te Ix)) := expM (U.length+1) U

theorem yQ_le (n : ℕ) : 2*(n+1)^3*yQ n+1 ≤ 600*(n+3)^13 := by
  have a : 2*(n+1)^3 ≤ 2*(n+3)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have l : 5*(n+1) ≤ 5*(n+3) := by omega
  unfold yQ
  have N0 : 0 < n+3 := by omega
  generalize n+3 = N at *
  have p1 := Nat.pow_le_pow_right N0 (show 1 ≤ 10 by omega)
  rw [Nat.pow_one] at p1
  have p13 := Nat.pow_pos (n:=13) N0
  have b : 5*(n+1)+270*N^10 ≤ 275*N^10 := by omega
  have c := Nat.mul_le_mul a b
  have e : 2*N^3*(275*N^10) = 550*N^13 := by ring
  omega

/-- **One block reading from any right table**: the answer, and a bound on all its calls. -/
theorem blkY_spec (U : Pat) (s : YT) (i : YOK s) : (blkY U s).1 = expQ U ∧ YOK (blkY U s).2 ∧ (blkY U s).2.all ≤ s.all + 600*(U.length+3)^13 := by
  obtain ⟨a,b,_,d⟩ := run_expM U (U.length+1) U (U.length+1) (fam_iff.mp (self_fam U)) (Nat.lt_succ_self _) (Nat.lt_succ_self _) s i
  refine ⟨a,b,?_⟩
  change (blkY U s).2.all+yQ U.length*miss (famOf U) _ ≤ s.all+yQ U.length*miss (famOf U) s.tb+1 at d
  have m := Nat.mul_le_mul_left (yQ U.length) ((miss_le (famOf U) s.tb).trans (fam_card U))
  have q := yQ_le U.length
  rw [Nat.mul_comm (2*(U.length+1)^3)] at q
  omega

/-- The exponent of a block, from an empty table. -/
def expY (U : Pat) : Option (Te Ix) := (blkY U .start).1
/-- **It is `expQ`**, on every tape. -/
theorem expY_eq (U : Pat) : expY U = expQ U := (blkY_spec U .start YT.start_ok).1
/-- **The calls of the reader and of the literal tests in one leaf reading for each entry of the final table**, on every tape, in the class or
not. The other work of a leaf reading is not counted. -/
theorem expY_calls (U : Pat) : (blkY U .start).2.all ≤ 600*(U.length+3)^13 := by
  have h := (blkY_spec U .start YT.start_ok).2.2
  have e : YT.start.all = 0 := rfl
  omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expY_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expY_calls

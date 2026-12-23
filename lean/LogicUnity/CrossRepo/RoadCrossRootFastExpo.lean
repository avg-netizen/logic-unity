import LogicUnity.CrossRepo.RoadCrossRootFastRead

/-!
# CROSS-ROOT: the exponent of a block with a memory

`expoM lc`: the text of `expo` as a program with one table, `(rows) ↦ answer`. The leaf reader `lc` returns its answer and the number of its own
calls, and these are added to the counter. `expoT_eq`: the value is that of `expo`, for every leaf reader and every tape. `expoT_calls`: at most
`2*(rows+1)^3*(8*(rows+1)+C)+1` calls if a leaf reading of a tape inside makes at most `C`.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (expo cutAt selfAlt nextAlt pureAlt unlayer indexTm nextTm mulPow)
variable {U V W X Y T : Pat} {leaf rec rec' : Pat → Option Tm} {i k k' : ℕ}

/-! ## The value -/

/-- One round of `expo`. -/
def expoB (leaf rec : Pat → Option Tm) (U : Pat) : Option Tm :=
  if U = [] then some .z else if U = rootZero then some (.ep 0 .z) else
    ((((pureAlt U).orElse fun _ => selfAlt rec U).orElse fun _ => nextAlt rec U).orElse
      fun _ => firstSome (cutAt rec U) U.length).orElse fun _ => leaf U

theorem expo_body (k : ℕ) : expo leaf (k+1) U = expoB leaf (expo leaf k) U := rfl

theorem unlayer_len (p d : ℕ) (R : Pat) : (unlayer p d R).length = R.length := List.length_map ..

theorem firstSome_find {α : Type} (f : ℕ → Option α) : ∀ n, firstSome f n = (List.range n).findSome? f
  | 0 => rfl
  | n+1 => by
    rw [firstSome,firstSome_find f n,List.range_succ,List.findSome?_append,List.findSome?_singleton]; cases (List.range n).findSome? f <;> rfl

theorem cutAt_congr (h : ∀ X : Pat, X.length < U.length → rec X = rec' X) (i : ℕ) : cutAt rec U i = cutAt rec' U i := by
  unfold Tm.cutAt
  dsimp only
  by_cases c : 0 < i ∧ i < U.length
  swap
  · rw [if_neg c,if_neg c]
  rw [if_pos c,if_pos c,h (U.take i) (by rw [List.length_take]; omega),
    h (unlayer 0 i (U.drop i)) (by rw [unlayer_len,List.length_drop]; omega),
    h (unlayer 1 i (U.drop i)) (by rw [unlayer_len,List.length_drop]; omega),
    h (unlayer (slot (U.take i)-3) (i+2) ((U.drop i).drop 2)) (by rw [unlayer_len,List.length_drop,List.length_drop]; omega)]

theorem expoB_congr (h : ∀ X : Pat, X.length < U.length → rec X = rec' X) : expoB leaf rec U = expoB leaf rec' U := by
  have a : selfAlt rec U = selfAlt rec' U := by
    unfold Tm.selfAlt
    split
    next c =>
      rw [h U.dropLast]
      have := List.length_pos_iff.mpr c.1
      rw [List.length_dropLast] at this ⊢; omega
    · rfl
  have b : nextAlt rec U = nextAlt rec' U := by
    unfold Tm.nextAlt
    split
    next c =>
      rw [h (U.take (U.length-2))]
      have := List.length_pos_iff.mpr c.1
      rw [List.length_take] at this ⊢; omega
    · rfl
  unfold expoB
  rw [a,b,show cutAt rec U = cutAt rec' U from funext (cutAt_congr h)]

/-- The depth does not matter as soon as it is larger than the number of rows. -/
theorem expo_fuel : ∀ (k k' : ℕ) (U : Pat), U.length < k → U.length < k' → expo leaf k U = expo leaf k' U
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _+1, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k+1, k'+1, U, h, h' => by
    rw [expo_body,expo_body]
    exact expoB_congr fun X l => expo_fuel k k' X (by omega) (by omega)

def expoV (leaf : Pat → Option Tm) (U : Pat) : Option Tm := expo leaf (U.length+1) U
theorem expoV_eq (U : Pat) : expoV leaf U = expoB leaf (expoV leaf) U := by
  rw [expoV,expo_body]
  exact expoB_congr fun X l => expo_fuel _ _ X l (Nat.lt_succ_self _)

/-! ## The program -/

structure XT where
  tb : Tab Pat (Option Tm)
  /-- the number of calls -/
  tk : ℕ
def XT.start : XT := ⟨.nil,0⟩
abbrev XM := Prog XT

def memoX (U : Pat) (m : Unit → XM (Option Tm)) : XM (Option Tm) := fun s =>
  match s.tb.look U with
  | some v => (v,{s with tk := s.tk+1})
  | none => let r := m () s; (r.1,⟨r.2.tb.add U r.1,r.2.tk+1⟩)

def cutM (rec : Pat → XM (Option Tm)) (U : Pat) (i : ℕ) : XM (Option Tm) :=
  let V := U.take i; let R := U.drop i
  let W₀ := unlayer 0 i R; let W₁ := unlayer 1 i R; let j := slot V
  let W₂ := unlayer (j-3) (i+2) (R.drop 2)
  if 0 < i ∧ i < U.length then
    ((if U = product V W₀ then (rec V).bnd fun A => (rec W₀).bnd fun B => ret (some (Tm.add A B)) else ret none).els
      fun _ => (if U = layer 1 V W₁ then (rec V).bnd fun A => (rec W₁).bnd fun B => ret (some (mulPow A B)) else ret none)).els
      fun _ => if U = V++placed epsStep W₂ j then (rec V).bnd fun A => (rec W₂).bnd fun B => ret (indexTm A B) else ret none
  else ret none

/-- A leaf reading, with its calls. -/
def leafM (lc : Pat → Option Tm × ℕ) (U : Pat) : XM (Option Tm) := fun s => let r := lc U; (r.1,⟨s.tb,s.tk+r.2⟩)

def roundM (lc : Pat → Option Tm × ℕ) (rec : Pat → XM (Option Tm)) (U : Pat) : XM (Option Tm) :=
  if U = [] then ret (some .z) else if U = rootZero then ret (some (.ep 0 .z)) else
    ((((ret (pureAlt U)).els fun _ =>
      if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then (rec U.dropLast).bnd fun A => ret (some (mulPow A A)) else ret none).els fun _ =>
      if U.take (U.length-2) ≠ [] ∧ U = Product.advance (U.take (U.length-2)) then
        (rec (U.take (U.length-2))).bnd fun A => ret (some (nextTm A)) else ret none).els fun _ =>
      fst1 (cutM rec U) (List.range U.length)).els fun _ => leafM lc U

def expoM (lc : Pat → Option Tm × ℕ) : ℕ → Pat → XM (Option Tm)
  | 0, _ => ret none
  | k+1, U => memoX U fun _ => roundM lc (expoM lc k) U

/-! ## Its value and its cost -/

def TbOK (leaf : Pat → Option Tm) (s : XT) : Prop := ∀ X v, s.tb.look X = some v → v = expoV leaf X

/-- `Q`: the price of a tape of `fam`; tapes with `R` or more rows are not read. -/
def expoSys (leaf : Pat → Option Tm) (fam : Finset Pat) (Q R : ℕ) : Sys XT where
  I := TbOK leaf
  φ s := s.tk + Q*miss fam s.tb
  F s t := Kept List.length R s.tb t.tb
  refl _ := .refl
  tr h h' := h.tr h'

theorem run_memoX {fam : Finset Pat} {Q R c : ℕ} {m : Unit → XM (Option Tm)} (hU : U ∈ fam) (hR : U.length < R) (hc : c ≤ Q)
    (body : Run (expoSys leaf fam Q U.length) (m ()) (· = expoV leaf U) c) :
    Run (expoSys leaf fam Q R) (memoX U m) (· = expoV leaf U) 1 := by
  intro s i
  unfold memoX
  cases h : s.tb.look U with
  | some v =>
    refine ⟨i _ _ h,i,(expoSys leaf fam Q R).refl _,?_⟩
    show s.tk+1+Q*miss fam s.tb ≤ s.tk+Q*miss fam s.tb+1; omega
  | none =>
    obtain ⟨a,b,d,e⟩ := body s i
    refine ⟨a,fun X' v' h' => ?_,Kept.add d hR hR.le,?_⟩
    · rw [show Tab.look _ X' = _ from Tab.look_add _ _ _ _] at h'
      split at h'
      next q => rw [← q,← a]; exact (Option.some.inj h').symm
      next => exact b _ _ h'
    · show (m () s).2.tk+1+Q*miss fam ((m () s).2.tb.add U _) ≤ s.tk+Q*miss fam s.tb+1
      have := Nat.mul_le_mul_left Q (miss_add (v:=(m () s).1) hU (d U le_rfl h))
      rw [Nat.mul_add,Nat.mul_one] at this
      have e : (m () s).2.tk+Q*miss fam (m () s).2.tb ≤ s.tk+Q*miss fam s.tb+c := e
      omega

theorem InU.sub0 (h : InU U T) {A : ℕ} (l : A+Y.length ≤ T.length) (e : relabel 0 A Y = (T.drop A).take Y.length) : InU U Y := by
  obtain ⟨p0,A0,a,b,c⟩ := h
  have two : relabel p0 A0 (relabel 0 A Y) = relabel (min p0 A0) (A+A0) Y := by
    have e : jump p0 A0 ∘ jump 0 A = jump (min p0 A0) (A+A0) := by
      funext x
      simp only [Function.comp_apply,jump,sh]
      split_ifs <;> omega
    unfold relabel
    rw [List.map_map]
    refine List.map_congr_left fun r _ => ?_
    rw [← e]
    simp only [Function.comp_apply,mapRow,List.map_map]
  refine ⟨min p0 A0,A+A0,by omega,by omega,?_⟩
  rw [← two,e]
  rw [show relabel p0 A0 ((T.drop A).take Y.length) = ((relabel p0 A0 T).drop A).take Y.length by
    unfold relabel; rw [List.map_take,List.map_drop],c,List.drop_take,List.drop_drop,List.take_take]
  congr 1
  · omega
  · rw [Nat.add_comm A A0]

theorem product_relabel (V W : Pat) : product V W = V ++ relabel 0 V.length W := by
  have : jump 0 V.length = sh 4 V.length := by
    funext x; simp only [jump,sh]; split_ifs <;> omega
  unfold product relabel liftAt
  rw [this]

section
variable {fam : Finset Pat} {Q : ℕ} {g : Pat → XM (Option Tm)}

theorem run_cutM (iU : InU V U) (rd : ∀ X, InU V X → X.length < U.length → Run (expoSys leaf (famOf V) Q U.length) (g X) (· = rec X) 1) (i : ℕ) :
    Run (expoSys leaf (famOf V) Q U.length) (cutM g U i) (· = cutAt rec U i) 6 := by
  unfold cutM Tm.cutAt
  dsimp only
  refine Run.ite (fun c => ?_) fun _ => .ret rfl _
  have hV := rd _ (iU.take i) (by rw [List.length_take]; omega)
  have lV : (U.take i).length = i := List.length_take_of_le c.2.le
  have cut : ∀ {Z : Pat}, U = U.take i ++ Z → Z = U.drop i := fun e => by
    have := congrArg (List.drop i) e
    rwa [List.drop_append_of_le_length lV.ge,List.drop_take_self,List.nil_append,eq_comm] at this
  refine Run.mono (c:=(2+2)+2) (Run.els (Run.els (Run.ite (fun e => ?_) fun _ => .ret rfl _) fun _ => Run.ite (fun e => ?_) fun _ => .ret rfl _) fun _ =>
    Run.ite (fun e => ?_) fun _ => .ret rfl _) le_rfl
  · have l : (unlayer 0 i (U.drop i)).length = U.length-i := by rw [unlayer_len,List.length_drop]
    have hW := rd (unlayer 0 i (U.drop i)) (iU.sub0 (A:=i) (by omega) (by
      rw [product_relabel,lV] at e
      rw [cut e,List.take_of_length_le (by rw [l,List.length_drop])])) (by omega)
    refine Run.bnd (c:=1) (c':=1) hV fun A _ => ?_
    refine Run.eq (Run.bnd (c:=1) (c':=0) (f:=fun B => ret (some (Tm.add A B))) (g:=fun B => some (Tm.add A B)) hW fun B _ => .ret rfl _) ?_
    cases rec (unlayer 0 i (U.drop i)) <;> rfl
  · have l : (unlayer 1 i (U.drop i)).length = U.length-i := by rw [unlayer_len,List.length_drop]
    have hW := rd (unlayer 1 i (U.drop i)) (iU.sub (A:=i) Nat.one_pos c.1 (by omega) (by omega) (by
      rw [layer,lV] at e
      rw [cut e,List.take_of_length_le (by rw [l,List.length_drop])])) (by omega)
    refine Run.bnd (c:=1) (c':=1) hV fun A _ => ?_
    refine Run.eq (Run.bnd (c:=1) (c':=0) (f:=fun B => ret (some (mulPow A B))) (g:=fun B => some (mulPow A B)) hW fun B _ => .ret rfl _) ?_
    cases rec (unlayer 1 i (U.drop i)) <;> rfl
  · have l : (unlayer (slot (U.take i)-3) (i+2) ((U.drop i).drop 2)).length = U.length-i-2 := by
      rw [unlayer_len,List.length_drop,List.length_drop]
    have sj : slot (U.take i) = 4+i := by rw [slot_eq,lV]
    have two : (epsStep (slot (U.take i))).length = 2 := rfl
    have ln := congrArg List.length e
    rw [Product.placed,List.length_append,List.length_append,two,relabel_len,l,lV] at ln
    have mW : InU V (unlayer (slot (U.take i)-3) (i+2) ((U.drop i).drop 2)) := by
      generalize unlayer (slot (U.take i)-3) (i+2) ((U.drop i).drop 2) = W at e l ln
      have e' := cut e
      rw [Product.placed,two] at e'
      have := congrArg (List.drop 2) e'
      rw [List.drop_append_of_le_length (by rw [two]),List.drop_eq_nil_of_le (by rw [two]),List.nil_append,List.drop_drop,sj] at this
      refine iU.sub (A:=i+2) (p:=4+i-3) (by omega) (by omega) (by omega) (by omega) ?_
      rw [List.take_of_length_le (by rw [l,List.length_drop]; omega),← this]
      congr 1; omega
    have hW := rd _ mW (by omega)
    refine Run.bnd (c:=1) (c':=1) hV fun A _ => ?_
    exact Run.bnd (c:=1) (c':=0) (f:=fun B => ret (indexTm A B)) (g:=fun B => indexTm A B) hW fun B _ => .ret rfl _

theorem run_roundM {lc : Pat → Option Tm × ℕ} {C : ℕ} (hl : ∀ X, (lc X).1 = leaf X) (iU : InU V U) (hC : (lc U).2 ≤ C)
    (rd : ∀ X, InU V X → X.length < U.length → Run (expoSys leaf (famOf V) Q U.length) (g X) (· = rec X) 1) :
    Run (expoSys leaf (famOf V) Q U.length) (roundM lc g U) (· = expoB leaf rec U) (2+(V.length+1)*6+C) := by
  unfold roundM expoB
  refine Run.ite (fun _ => .ret rfl _) fun _ => Run.ite (fun _ => .ret rfl _) fun _ => ?_
  refine Run.mono (c:=(((0+1)+1)+(V.length+1)*6)+C) (Run.els (Run.els (Run.els (Run.els (.ret rfl _) fun _ => ?_) fun _ => ?_) fun _ => ?_) fun _ => ?_) (by omega)
  · refine Run.ite (fun c => ?_) fun _ => .ret rfl _
    have l := List.length_pos_iff.mpr c.1
    refine Run.eq (Run.bnd (c:=1) (c':=0) (f:=fun A => ret (some (mulPow A A))) (g:=fun A => some (mulPow A A))
      (rd _ (by rw [List.dropLast_eq_take]; exact iU.take _) (by rw [List.length_dropLast] at l ⊢; omega)) fun B _ => .ret rfl _) ?_
    cases rec U.dropLast <;> rfl
  · refine Run.ite (fun c => ?_) fun _ => .ret rfl _
    have l := List.length_pos_iff.mpr c.1
    refine Run.eq (Run.bnd (c:=1) (c':=0) (f:=fun A => ret (some (nextTm A))) (g:=fun A => some (nextTm A))
      (rd _ (iU.take _) (by rw [List.length_take] at l ⊢; omega)) fun B _ => .ret rfl _) ?_
    cases rec (U.take (U.length-2)) <;> rfl
  · rw [firstSome_find]
    exact Run.fst1 _ (fun i _ => run_cutM iU rd i) (by rw [List.length_range]; have := iU.len; omega)
  · intro s i
    refine ⟨hl U,i,(expoSys leaf (famOf V) Q U.length).refl _,?_⟩
    show s.tk+(lc U).2+Q*miss (famOf V) s.tb ≤ s.tk+Q*miss (famOf V) s.tb+C
    omega
end

theorem run_expoM {lc : Pat → Option Tm × ℕ} (hl : ∀ X, (lc X).1 = leaf X) (V : Pat) {C : ℕ} (hC : ∀ X, InU V X → (lc X).2 ≤ C) : ∀ (k : ℕ) (U : Pat) (R : ℕ), InU V U → U.length < k → U.length < R →
    Run (expoSys leaf (famOf V) (8*(V.length+1)+C) R) (expoM lc k U) (· = expoV leaf U) 1
  | 0, _, _, _, l, _ => absurd l (Nat.not_lt_zero _)
  | k+1, U, R, iU, l, hR => by
    rw [expoM]
    refine run_memoX (fam_iff.mpr iU) hR (c:=2+(V.length+1)*6+C) (by omega) ?_
    rw [expoV_eq]
    exact run_roundM hl iU (hC U iU) fun X h q => run_expoM hl V hC k X _ h (by omega) q

/-- `expo` with a memory, from an empty table: the answer and the last state. -/
def expoT (lc : Pat → Option Tm × ℕ) (U : Pat) : Option Tm × XT := expoM lc (U.length+1) U .start

/-- **`expo` with a memory is `expo`**, for every leaf reader, every tape and every depth above the number of rows. -/
theorem expoT_eq (lc : Pat → Option Tm × ℕ) (U : Pat) {k : ℕ} (h : U.length < k) : (expoT lc U).1 = expo (fun X => (lc X).1) k U := by
  classical
  have i0 : (expoSys (fun X => (lc X).1) (famOf U) (8*(U.length+1)+(famOf U).sup fun X => (lc X).2) (U.length+1)).I .start := by intro _ _ h; cases h
  exact (run_expoM (fun _ => rfl) U (fun X h => Finset.le_sup (f:=fun X => (lc X).2) (fam_iff.mpr h)) (U.length+1) U (U.length+1)
    (fam_iff.mp (self_fam U)) (Nat.lt_succ_self _) (Nat.lt_succ_self _) .start i0).1.trans (expo_fuel _ _ U (Nat.lt_succ_self _) h)

/-- **The number of calls**, those of the leaf readings included. -/
theorem expoT_calls (lc : Pat → Option Tm × ℕ) (U : Pat) {C : ℕ} (hC : ∀ X, InU U X → (lc X).2 ≤ C) :
    (expoT lc U).2.tk ≤ 2*(U.length+1)^3*(8*(U.length+1)+C)+1 := by
  have i0 : (expoSys (fun X => (lc X).1) (famOf U) (8*(U.length+1)+C) (U.length+1)).I .start := by intro _ _ h; cases h
  obtain ⟨_,_,_,d⟩ := run_expoM (fun _ => rfl) U hC (U.length+1) U (U.length+1) (fam_iff.mp (self_fam U)) (Nat.lt_succ_self _) (Nat.lt_succ_self _) .start i0
  unfold expoT
  generalize expoM lc (U.length+1) U .start = r at d ⊢
  have d : r.2.tk+(8*(U.length+1)+C)*miss (famOf U) r.2.tb ≤ 0+(8*(U.length+1)+C)*miss (famOf U) (Tab.nil : Tab Pat (Option Tm))+1 := d
  have m := Nat.mul_le_mul_left (8*(U.length+1)+C) ((miss_le (famOf U) (Tab.nil : Tab Pat (Option Tm))).trans (fam_card U))
  rw [Nat.mul_comm (2*(U.length+1)^3)]
  omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expoT_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expoT_calls

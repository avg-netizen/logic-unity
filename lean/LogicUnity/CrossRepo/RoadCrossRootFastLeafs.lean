import LogicUnity.CrossRepo.RoadCrossRootFastExpo

/-!
# CROSS-ROOT: the leaf readers without repeated work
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (expo pathLeaf readName)

/-- `ceilingRows epsStep n`, the rows of the chain root `n` after the stem. -/
def ceilF (n : ℕ) : Pat := factorRows ++ liftF (n+1) (slot factorRows)
theorem ceilF_eq (n : ℕ) : ceilF n = ceilingRows epsStep n := by rw [ceilF,liftF_eq,lifted_succ]; rfl
/-- The chain root `n`. -/
def famF (n : ℕ) : Pat := stem ++ ceilF n
theorem famF_eq (n : ℕ) : famF n = family epsStep n := by rw [famF,ceilF_eq]; rfl

def rootG (P : Pat) : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => if P.length < (famF m).length then m else rootG P k (m+1)
theorem rootG_eq (P : Pat) : ∀ k m, rootG P k m = rootFrom epsStep P k m
  | 0, _ => rfl
  | k+1, m => by rw [rootG,rootFrom,famF_eq,rootG_eq P k]

def endF (n : ℕ) (P : Pat) : Option CutAddr :=
  let r := rootG P P.length 0
  (navQ n (famF r) P).map fun ms => (r,ms)
theorem endF_eq (n : ℕ) (P : Pat) : endF n P = endpointQ n P := by
  unfold endF endpointQ rootFor; simp only [rootG_eq,famF_eq]

def digF (n fuel : ℕ) (i : CutAddr) : Option (Digits × List Step) :=
  let A := famF i.1; let B := famF n
  dloop (fun ss => cscanE (i.2.length+ss.length) A B i.2 ss) fuel fuel ⟨[],[],ceilF n⟩
theorem digF_eq (n fuel : ℕ) (i : CutAddr) : digF n fuel i = digitsOf epsStep n fuel i := by
  unfold digF digitsOf digitsAt; simp only [famF_eq,ceilF_eq]; rfl

/-! ## The digit blocks are short -/

section
open LogicUnity.TrackA.Raw RawStableFrontier RawCallOrder
variable {T : ℕ → Pat} {F : O → O} {n B : ℕ} {x : O} {X : Pat} {lt : List Step → Bool} {r : Digits × List Step}

/-- **Every digit that the descent to the rank of `X` returns has fewer rows than `X`.** -/
theorem dloop_short (g : Jumps T F) (o : Oracle T n x lt) (w : Reaches (family T n) X) (rx : HasRankRaw X x) :
    ∀ (f : ℕ) {s : DState}, Inv T n x s → (∀ p ∈ s.pre, p.1.length < X.length) → dloop lt B f s = some r → ∀ p ∈ r.1, p.1.length < X.length
  | 0, _, _, _, h => by cases h
  | f+1, s, ⟨v,b,y,i⟩, hp, h => by
    rw [dloop] at h
    obtain ⟨z,e,k⟩ := Option.bind_eq_some_iff.mp h
    have nx := (dstep_spec g o i).1 _ _ e
    have sh := short_state g o i w rx
    unfold dstep at e
    split at e
    · obtain rfl := Option.some.inj e
      obtain rfl := Option.some.inj k
      exact hp
    split at e
    · obtain rfl := Option.some.inj e
      exact dloop_short g o w rx f nx.1 hp k
    next q =>
    have sh := sh q
    rw [Walk.tape_len] at sh
    split at e
    · obtain rfl := Option.some.inj e
      exact dloop_short g o w rx f nx.1 hp k
    split at e
    · obtain ⟨j,_,rfl⟩ := Option.map_eq_some_iff.mp e
      refine dloop_short g o w rx f nx.1 (fun p m => ?_) k
      rcases List.mem_append.mp m with m|m
      · exact hp p m
      · obtain rfl := List.mem_singleton.mp m
        show s.block.dropLast.length < X.length
        rw [List.length_dropLast]; omega
    · obtain ⟨j,_,rfl⟩ := Option.map_eq_some_iff.mp e
      exact dloop_short g o w rx f nx.1 hp k
end

theorem digF_short {n : ℕ} {U X : Pat} {i : CutAddr} {k : ℕ} {ds : Digits} {ss : List Step} (h : endF n (stem++U) = some i)
    (e : digF (i.1+1) n i = some ((X,k)::ds,ss)) : X.length ≤ U.length+2 := by
  have g := epsilon_jump
  rw [endF_eq,endpointQ_eq] at h
  obtain ⟨w,_,x,rx,d⟩ := endpointE_sound g h
  rw [digF_eq] at e
  have l := below_root g d (Nat.lt_succ_self i.1)
  have := dloop_short g (nameOracle_spec g d (i.1+1))
    ((reach_pre (rootAt g (i.1+1)).1 (ordered (Nat.le_succ _)) (rootAt g i.1).1.valid.base_len).trans (cwalk_reach (rootAt g i.1).1 w)) rx
    n (start_inv g l) (fun p m => by cases m) e (X,k) List.mem_cons_self
  rw [List.length_append,show stem.length = 3 from rfl] at this
  dsimp only at this
  omega

/-! ## The leaf of a block, with its calls -/

def noLeaf : Pat → Option Tm × ℕ := fun _ => (none,0)

/-- `readName` with its calls. -/
def nameF (fuel : ℕ) (i : CutAddr) : Option Tm × ℕ := match digF (i.1+1) fuel i with
  | some ((X,_)::_,_) => let r := expoT noLeaf X; (r.1,r.2.tk+1)
  | _ => (none,1)
theorem nameF_eq (n : ℕ) (i : CutAddr) : (nameF n i).1 = readName epsStep n i := by
  unfold nameF Tm.readName
  rw [digF_eq]
  rcases digitsOf epsStep (i.1+1) n i with _|⟨_|⟨⟨X,k⟩,ds⟩,ss⟩
  · rfl
  · rfl
  · exact expoT_eq noLeaf X (Nat.lt_succ_self _)

/-- The leaf reader `pathLeaf epsStep n`, with the number of its calls. -/
def pathF (n : ℕ) (U : Pat) : Option Tm × ℕ :=
  if U.all formOK then match endF n (stem++U) with
    | some i => nameF n i
    | none => (none,1) else (none,1)
theorem pathF_eq (n : ℕ) (U : Pat) : (pathF n U).1 = pathQ n U := by
  unfold pathF pathQ
  split
  · rw [← endF_eq]
    cases endF n (stem++U) with
    | none => rfl
    | some i => exact nameF_eq n i
  · rfl

theorem expo_none_calls (X : Pat) : (expoT noLeaf X).2.tk ≤ 17*(X.length+1)^4 := by
  refine (expoT_calls noLeaf X (C:=0) fun _ _ => le_rfl).trans ?_
  have e : 2*(X.length+1)^3*(8*(X.length+1)+0) = 16*(X.length+1)^4 := by ring
  have p := Nat.pow_pos (n:=4) (show 0 < X.length+1 from Nat.succ_pos _)
  omega

/-- **A leaf reading makes at most `17*(rows+3)^4+1` calls.** -/
theorem pathF_calls (n : ℕ) (U : Pat) : (pathF n U).2 ≤ 17*(U.length+3)^4+1 := by
  unfold pathF
  split
  swap
  · exact Nat.le_add_left _ _
  cases h : endF n (stem++U) with
  | none => exact Nat.le_add_left _ _
  | some i =>
    dsimp only
    unfold nameF
    split
    · rename_i X k ds ss e
      have l := digF_short h e
      have a := expo_none_calls X
      have b := Nat.pow_le_pow_left (show X.length+1 ≤ U.length+3 by omega) 4
      show (expoT noLeaf X).2.tk+1 ≤ _
      omega
    · exact Nat.le_add_left _ _

/-- The exponent of a block with the path leaf. -/
def expoP (n : ℕ) (U : Pat) : Option Tm × XT := expoT (pathF n) U
theorem expoP_eq (n : ℕ) (U : Pat) : (expoP n U).1 = expo (pathQ n) (U.length+1) U := by
  rw [expoP,expoT_eq _ _ (Nat.lt_succ_self _)]
  exact congrArg (fun f => expo f (U.length+1) U) (funext (pathF_eq n))

theorem expoP_calls (n : ℕ) (U : Pat) : (expoP n U).2.tk ≤ 53*(U.length+3)^7 := by
  refine (expoT_calls _ _ (C:=17*(U.length+3)^4+1) fun X h => (pathF_calls n X).trans ?_).trans ?_
  · have := Nat.pow_le_pow_left (show X.length+3 ≤ U.length+3 from Nat.add_le_add_right h.len 3) 4
    omega
  · have N0 : 3 ≤ U.length+3 := Nat.le_add_left _ _
    have a : 2*(U.length+1)^3 ≤ 2*(U.length+3)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have l1 : 8*(U.length+1)+1 ≤ 8*(U.length+3) := by omega
    generalize U.length+3 = N at *
    have p1 := powr (show 0 < N by omega) (show 1 ≤ 4 by omega)
    have p7 := powr (show 0 < N by omega) (show 0 ≤ 7 by omega)
    rw [Nat.pow_one] at p1
    rw [Nat.pow_zero] at p7
    have b : 8*(U.length+1)+(17*N^4+1) ≤ 26*N^4 := by omega
    have c := Nat.mul_le_mul a b
    have e : 2*N^3*(26*N^4) = 52*N^7 := by ring
    omega

/-! ## The two leaf readers -/

def leafE (n : ℕ) (U : Pat) : Option Desc :=
  ((describe (epsStep 5) (stem ++ U)).map pureD).orElse fun _ => (expoP n U).1.bind fun
      | .ep f .z => some (.low f)
      | _ => none
def blockE (n : ℕ) (X : Pat) : Option NONote := (expoP n X).1.bind toNote

theorem leafE_eq (n : ℕ) : leafE n = leafQ n := by
  funext U
  unfold leafE leafQ
  rw [expoP_eq]
  rfl
theorem blockE_eq (n : ℕ) : blockE n = smallQ n := by
  funext X; rw [blockE,smallQ,expoP_eq]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leafE_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.blockE_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expoP_calls

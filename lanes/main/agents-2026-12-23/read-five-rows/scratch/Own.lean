import LogicUnity.CrossRepo.RoadRankFiveRows
import LogicUnity.CrossRepo.RoadCrossRootOpsCount
/-! Second reading of `RoadRankFiveRows`. Scratch, no module: the tapes written out in full, and `above_all` in other words. -/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.ReadFiveRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawMacroLeaves
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open RoadRank.FiveRows GeminiRankWidthFiveCompression

/-- A tape from its rows: the step is 2 for a row with five entries, else 1. -/
def T (l : List (List ℕ)) : Pat := l.map fun r => (r,if r.length = 5 then 2 else 1)
def B : List (List ℕ) := [[0,1,2],[0,1,2,3]]
def s : List (List ℕ) := B ++ [[0,1,2,3,4]]

/-! 1. The tapes as the note writes them. -/
def ones := [T (s++[[0,1,4,5],[2,4,5,6]]), T (s++[[0,1,4,5],[3,4,5,6]])]
def five := [T (s++[[0,1,2,4,5],[2,3,5,6]]), T (s++[[0,1,3,4,5],[4,5,6]]), T (s++[[0,1,3,4,5],[3,4,5,6]]), T (s++[[0,1,3,4,5],[2,3,4,5,6]]),
  T (s++[[3,4,5],[0,1,4,5,6]])]
def others := [T (s++[[2,4,5],[2,5,6]]), T (s++[[2,4,5],[4,5,6]]), T (s++[[2,4,5],[3,4,5,6]]), T (s++[[2,4,5],[2,4,5,6]]),
  T (B++[[0,1,3,4],[0,1,2,4,5],[2,3,4,5,6]]), T (B++[[0,1,3,4],[0,1,2,4,5],[0,1,5,6]]), T (B++[[0,1,3,4],[0,1,2,4,5],[3,5,6]]),
  T (B++[[2,3,4],[0,1,2,4,5],[3,5,6]]), T (B++[[2,3,4],[0,1,2,4,5],[2,5,6]]),
  T (s++[[2,3,4,5],[4,5,6]]), T (s++[[2,3,4,5],[2,3,5,6]]), T (s++[[2,3,4,5],[0,1,4,5,6]]), T (s++[[2,3,4,5],[2,3,4,5,6]])]
theorem all_good : ∀ P ∈ ones ++ five ++ others, Valid P ∧ P.length = 5 ∧ ∀ r ∈ P, r.1.length ≤ 5 := by
  have h : ∀ P ∈ ones ++ five ++ others, OmegaLinedSeeds.patternSyntax P = true ∧ P.length = 5 ∧ ∀ r ∈ P, r.1.length ≤ 5 := by decide
  exact fun P i => ⟨valid_iff_syntax.mpr (h P i).1,(h P i).2⟩
theorem ones_rank : ∀ P ∈ ones, HasRankRaw P 1 := by
  simp only [ones,List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
  exact ⟨seat_one,seat_one'⟩
theorem five_ranked : ∀ P ∈ five, Ranked P := by
  simp only [five,List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
  exact ⟨kept_ranked,node_ranked,ribbon_ranked,ribbon_ranked',paint_ranked⟩
variable {α : Ordinal.{0}}
example : HasRankRaw (T (s++[[2,4,5],[4,5,6]])) α ↔ HasRankRaw (T (s++[[2,4,5],[2,5,6]])) α := same_a
example : HasRankRaw (T (s++[[2,4,5],[3,4,5,6]])) α ↔ HasRankRaw (T (s++[[2,4,5],[2,5,6]])) α := same_b
example : HasRankRaw (T (s++[[2,4,5],[2,4,5,6]])) α ↔ HasRankRaw (T (s++[[2,4,5],[2,5,6]])) α := same_c
example : HasRankRaw (T (B++[[0,1,3,4],[0,1,2,4,5],[2,3,4,5,6]])) α ↔ HasRankRaw (T (B++[[0,1,3,4],[0,1,2,4,5],[0,1,5,6]])) α := same_d
example : HasRankRaw (T (B++[[0,1,3,4],[0,1,2,4,5],[0,1,5,6]])) α → HasRankRaw (T (B++[[0,1,3,4],[0,1,2,4,5],[3,5,6]])) (α+1) := next_a
example : HasRankRaw (T (B++[[2,3,4],[0,1,2,4,5],[2,5,6]])) α → HasRankRaw (T (B++[[2,3,4],[0,1,2,4,5],[3,5,6]])) (α+1) := next_b

/-! 2. The starters, and `above_all` without `startRank`. -/
/-- S and then k rows (2,3,4,5), (2,3,5,6), …, (2,3,k+3,k+4). -/
def starter : ℕ → Pat
  | 0 => T s
  | k+1 => starter k ++ [([2,3,4+k,5+k],1)]
theorem starter_eq (k : ℕ) : starter k = Stages.startTape k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [starter,ih,Stages.startTape,Stages.pairs,Stages.pair,List.range'_1_concat]; omega
theorem starter_ranked (k : ℕ) : Ranked (starter k) := starter_eq k ▸ ⟨_,startRank_spec k⟩
theorem startRank_iff {k : ℕ} : HasRankRaw (starter k) α ↔ α = startRank k := by
  rw [starter_eq]; exact ⟨fun h => hasRankRaw_unique h (startRank_spec k),fun h => h ▸ startRank_spec k⟩

/-- The two open tapes and the twin. -/
def top := T (s++[[2,3,4,5],[2,3,4,5,6]])
def mid := T (s++[[2,3,4,5],[0,1,4,5,6]])
def twin := T (s++[[2,3,4,5],[4,5,6]])
/-- P has a rank and Q has a rank: then that of Q is at most that of P. -/
def Below (Q P : Pat) : Prop := ∀ α β : Ordinal.{0}, HasRankRaw P α → HasRankRaw Q β → β ≤ α
/-- **`above_all` in other words**, and back. -/
theorem mine_all : ∀ k, Below (starter k) top := fun k _ _ a b => startRank_iff.mp b ▸ above_all a k
theorem back_all (h : ∀ k, Below (starter k) top) (r : HasRankRaw top α) (k : ℕ) : startRank k ≤ α := h k _ _ r (startRank_iff.mpr rfl)
/-- The same as one inequality with the supremum of the ranks of the starters; that supremum is at most `narrowSup 5` already. -/
theorem all_as_sup : (∀ k, startRank k ≤ α) ↔ nativeStartSup ≤ α :=
  ⟨Ordinal.iSup_le,fun h k => (Ordinal.le_iSup startRank k).trans h⟩
#check @nativeStartSup_le_narrowSup_five
theorem mine_two : Below (starter 2) mid := fun _ _ a b => startRank_iff.mp b ▸ above_two a
theorem mine_twin : HasRankRaw twin α ↔ HasRankRaw (starter 2) α :=
  ⟨fun h => startRank_iff.mpr (hasRankRaw_unique h twin_rank),fun h => startRank_iff.mp h ▸ twin_rank⟩

/-! The steps of the proof, each by itself. -/
/-- The first call of `top`, its first five rows, and the first two calls of those. -/
def next : Pat := T (s++[[2,3,4,5]]) ++ [([0,1,2,4,5,6],3),([0,1,2,3,4,5,6,7],4),([0,1,2,3,4,5,6,7,8],4)]
theorem step1 : rawStep top 0 = some next := by decide
theorem step1_only (m : ℕ) (Q : Pat) (h : rawStep top m = some Q) : Q = next := by
  have c : Raw.case top = .M := by decide
  have e := step1
  rw [rawStep,c] at h e
  by_cases z : m = 0
  · subst z; exact Option.some.inj (h.symm.trans e)
  · simp [z] at h
theorem step2 : Valid next ∧ Stable next := ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide)⟩
theorem step3 : Raw.case (next.take 5) = .limit ∧ rawStep (next.take 5) 0 = some (starter 2) ∧ rawStep (next.take 5) 1 = some (starter 4) := by decide
/-- "At least the rank of a beginning of a tape that it calls": the called tape must be valid and stable, the beginning have two rows. -/
theorem begin_le {P Q : Pat} {m k : ℕ} (c : rawStep P m = some Q) (v : Valid Q) (st : Stable Q) (h : 2 ≤ k) (l : k ≤ Q.length)
    (r : HasRankRaw P α) : ∃ β ≤ α, HasRankRaw (Q.take k) β := by
  obtain ⟨γ,a,g⟩ := RawRankCutCertificates.rank_below_call r ⟨m,c⟩
  obtain ⟨β,b,h⟩ := RawRankCutCertificates.rank_below_reaches g (RawStablePrefixAccess.complete_prefix_reached v st ⟨γ,g⟩ h l)
  exact ⟨β,b.trans a,h⟩
/-- The bound at `starter 4` from these steps only, without `above_all`. -/
theorem direct_four : Below (starter 4) top := by
  intro α β a b
  obtain ⟨γ,l,g⟩ := begin_le step1 step2.1 step2.2 (k := 5) (by decide) (by decide) a
  obtain ⟨δ,l',d⟩ := RawRankCutCertificates.rank_below_call g ⟨1,step3.2.2⟩
  exact hasRankRaw_unique d b ▸ l'.trans l

#print axioms all_good
#print axioms ones_rank
#print axioms five_ranked
#print axioms mine_all
#print axioms back_all
#print axioms mine_two
#print axioms mine_twin
#print axioms direct_four
#print axioms all_as_sup
end LogicUnity.CrossRepo.ReadFiveRows

/-! 4. The counts, from the enumeration `Count.tapes` (all valid tapes with five rows). -/
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen in
#eval do
  let w := (Count.tapes 3).filter fun (P : LogicUnity.TrackA.Raw.Pat) => P.all fun r => decide (r.1.length ≤ 5)
  let c := w.filter fun (P : LogicUnity.TrackA.Raw.Pat) => P.any fun r => r.1.length == 5 && r.1.take 3 == [0,1,2]
  let odd := w.filter fun (P : LogicUnity.TrackA.Raw.Pat) => P.any fun r => r.2 != if r.1.length == 5 then 2 else 1
  IO.println s!"width 5: {w.length}; with (0,1,2,x,y) after the first three rows or as third row: {c.length}; a step other than 1,1,2: {odd.length}"
  IO.FS.writeFile "tapes5.txt" (String.intercalate "\n" (w.map fun (P : LogicUnity.TrackA.Raw.Pat) => " ".intercalate (P.map fun (r : List ℕ × ℕ) => ",".intercalate (r.1.map toString) ++ s!"/{r.2}")) ++ "\n")

open Lean in
/-- Theorems from modules by Dot and Gemini that occur in the proofs themselves. -/
def used (own : Name) : CoreM Unit := do
  let env ← getEnv
  let some i := env.getModuleIdx? own | throwError "no module"
  for n in env.header.moduleData[i.toNat]!.constNames do
    let some c := env.find? n | continue
    let some v := c.value? (allowOpaque := true) | continue
    let mut out : Array String := #[]
    for u in v.getUsedConstants do
      if let some j := env.getModuleIdxFor? u then
        let m := (env.header.moduleNames[j.toNat]!).getString!
        if m.startsWith "Dot" || m.startsWith "Gemini" then out := out.push s!"{u.getString!} ({m})"
    if out.size > 0 then IO.println s!"{n.getString!}: {out.toList}"
#eval used `LogicUnity.CrossRepo.RoadRankFiveRows

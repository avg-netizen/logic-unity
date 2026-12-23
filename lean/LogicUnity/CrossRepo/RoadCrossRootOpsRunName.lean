import LogicUnity.CrossRepo.RoadCrossRootOpsConeRun

/-!
# CROSS-ROOT: runs of the chain tapes and of the BO root

* `coneSeq_fs`, `hardy_hO`, `fast_fO`: for the chain roots the sequence, Hardy and fast-growing functions of the cone are `fs`, `hardy`, `fast` on names. On tapes: `seqT_fs`, **`run_name`**, `fastT_name`, `run_tapeC`.
* **`run_name_between`**: with rules 3 and 4 raising the counter `H_u n ≤ run < H_u (n+1)`. `steps_name`: `H_u n ≤ n +` the number of all steps.
* **`full_not_rank`**: the number of all steps is not a function of the rank, even in one cone. `run_ww`: a value at rank ω^ω.
* **`bo_system`**, **`bo_runs`**, `bo_steps`: the same for the BO root, on all ordinals up to its rank, which is `DotBuchholzReference.O` by a theorem of the library (`rank_bo`); `bo_ranks`.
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
open Order (IsSuccLimit)
open CNam (hardy fast)
variable {P Q : Pat} {x y : O} {t d m n : ℕ} {u v : CNam}

/-! ## The chain roots: the same as on names -/
namespace CNam

/-- **For the chain roots the sequence of the cone is that of the names.** -/
theorem coneSeq_fs (m : ℕ) (l : u.ord ≤ ceilingAt (stage εF m)) (h : u.kindC = .limit) (n : ℕ) : coneSeq (family epsStep m) u.ord n = (fs u n).ord := by
  obtain ⟨g,rR⟩ := rootAt epsilon_jump m
  obtain ⟨N,w,c,r⟩ := cone_limit rR l ((u.kindC_spec _).mp h)
  obtain ⟨A,e,ra,_⟩ := cone_call g w c r n
  exact hasRankRaw_unique ra (fs_any ⟨m,w⟩ c r e)

theorem hardy_hO (m : ℕ) (l : u.ord ≤ ceilingAt (stage εF m)) (n : ℕ) : hardy u n = hO 0 (coneSeq (family epsStep m)) u.ord n := by
  induction u using WellFoundedLT.induction generalizing n with
  | ind u ih =>
    cases k : u.kindC with
    | zero => obtain rfl := zero_iff.mp k; rw [hardy_zero,ord_zero,hO_zero]
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp k
      have a : w < w+1 := lt_succ.mpr le_rfl
      rw [hardy_succ,ord_add,ord_one,hO_succ]; exact ih w a ((le_ord.mp a.le).trans l) (n+1)
    | limit =>
      have a := fs_lt (limit_iff.mp k).1 n
      have e := coneSeq_fs m l k n
      rw [hardy_limit k,hO_limit ((u.kindC_spec _).mp k) (by rw [e]; exact lt_ord.mp a),e]
      exact ih _ a ((le_ord.mp a.le).trans l) n

theorem fast_fO (m : ℕ) (l : u.ord ≤ ceilingAt (stage εF m)) (n : ℕ) : fast u n = fO (coneSeq (family epsStep m)) u.ord n := by
  induction u using WellFoundedLT.induction generalizing n with
  | ind u ih =>
    cases k : u.kindC with
    | zero => obtain rfl := zero_iff.mp k; rw [fast_zero,ord_zero,fO_zero]
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp k
      have a : w < w+1 := lt_succ.mpr le_rfl
      rw [fast_succ,ord_add,ord_one,fO_succ,show fast w = _ from funext fun n => ih w a ((le_ord.mp a.le).trans l) n]
    | limit =>
      have a := fs_lt (limit_iff.mp k).1 n
      have e := coneSeq_fs m l k n
      rw [fast_limit k,fO_limit ((u.kindC_spec _).mp k) (by rw [e]; exact lt_ord.mp a),e]
      exact ih _ a ((le_ord.mp a.le).trans l) n

theorem chain_le (w : Reaches (family epsStep m) P) (r : HasRankRaw P u.ord) : u.ord ≤ ceilingAt (stage εF m) :=
  (literal_rank_spectrum (rootAt epsilon_jump m).2).mp ⟨P,w,r⟩

/-- **On tapes of the chain cones the sequence has the ranks of `fs`**, for every name `u ≠ 0`. -/
theorem seqT_fs (w : ∃ m, Reaches (family epsStep m) P) (r : HasRankRaw P u.ord) (z : u ≠ 0) (n : ℕ) : HasRankRaw (seqT P ⟨_,r⟩ n) (fs u n).ord := by
  obtain ⟨m,w⟩ := w
  have g := (rootAt epsilon_jump m).1
  cases k : u.kindC with
  | zero => exact absurd (zero_iff.mp k) z
  | succ =>
    obtain ⟨v,rfl⟩ := succ_iff.mp k
    have e : (v+1).ord = v.ord+1 := by rw [ord_add,ord_one]
    have r' := r
    rw [e] at r'
    rw [fs_succ]; exact (seqT_succ (g.reached w) r' n).2
  | limit => rw [← coneSeq_fs m (chain_le w r) k n]; exact (seqT_limit g w r ((u.kindC_spec _).mp k) n).2

/-- **The run in which only rule 3 raises the counter ends at the Hardy function of the name.** -/
theorem run_name (w : ∃ m, Reaches (family epsStep m) P) (r : HasRankRaw P u.ord) (n : ℕ) : runK 0 0 P ⟨_,r⟩ n = hardy u n := by
  obtain ⟨m,w⟩ := w
  rw [run_hardy (rootAt epsilon_jump m).1 w r,hardy_hO m (chain_le w r)]

/-- **Rules 3 and 4 raise the counter**: `H_u n ≤ run < H_u (n+1)`. -/
theorem run_name_between (w : ∃ m, Reaches (family epsStep m) P) (r : HasRankRaw P u.ord) (n : ℕ) :
    hardy u n ≤ runK 0 1 P ⟨_,r⟩ n ∧ runK 0 1 P ⟨_,r⟩ n < hardy u (n+1) := by
  rw [← run_name w r,← run_name w r]
  obtain ⟨m,w⟩ := w
  exact run_between ((rootAt epsilon_jump m).1.reached w) _ n

/-- **All rules raise the counter**: the number of steps `s` satisfies `H_u n ≤ n + s`. -/
theorem steps_name (w : ∃ m, Reaches (family epsStep m) P) (r : HasRankRaw P u.ord) (n : ℕ) : hardy u n ≤ n + stepsK 1 1 P ⟨_,r⟩ n := by
  rw [← run_full]
  refine (run_name_between w r n).1.trans ?_
  obtain ⟨m,w⟩ := w
  exact run_low ((rootAt epsilon_jump m).1.reached w) r 1 1 n

theorem fastT_name (w : ∃ m, Reaches (family epsStep m) P) (r : HasRankRaw P u.ord) (n : ℕ) : fastT ⟨P,_,r⟩ n = fast u n := by
  obtain ⟨m,w⟩ := w
  rw [fastT_eq (rootAt epsilon_jump m).1 w r,fast_fO m (chain_le w r)]

/-- On the canonical tape of any name. -/
theorem run_tapeC (u : CNam) (n : ℕ) : runK 0 0 (tapeC u) ⟨_,tapeC_rank u⟩ n = hardy u n ∧ fastT ⟨tapeC u,_,tapeC_rank u⟩ n = fast u n :=
  ⟨run_name (tapeC_cone u) (tapeC_rank u) n,fastT_name (tapeC_cone u) (tapeC_rank u) n⟩
end CNam

/-! ## The number of all steps is not a function of the rank -/

/-- A tape of the chain cones on which rule 5 applies once before `wwT`. -/
def preW : Pat := stem++factorRows.take 2

/-- **Counting all steps depends on the tape**: two tapes of the chain cones, both of rank ω^ω, and for every `n` the final counters differ. -/
theorem full_not_rank : (∃ m, Reaches (family epsStep m) preW) ∧ (∃ m, Reaches (family epsStep m) wwT) ∧
    ∃ (r : HasRankRaw preW ((ω:O)^(ω:O))) (s : HasRankRaw wwT ((ω:O)^(ω:O))), ∀ n, runK 1 1 wwT ⟨_,s⟩ n < runK 1 1 preW ⟨_,r⟩ n := by
  have a : Reaches (family epsStep 0) preW := by
    refine reach_pre (rootAt epsilon_jump 0).1 ?_ (by decide)
    refine List.IsPrefix.trans (l₂:=stem++factorRows) (by decide) ?_
    exact ⟨largeRows (lifted epsStep 0) (slot factorRows),by rw [List.append_assoc]; rfl⟩
  have c : Raw.case preW = .M := by decide
  have e : M preW = some wwT := by decide
  have r : HasRankRaw preW ((ω:O)^(ω:O)) := .trans c e wwT_rank
  refine ⟨⟨0,a⟩,⟨0,wwT_reach 0⟩,r,wwT_rank,fun n => ?_⟩
  rw [(run_next ⟨_,r⟩ ⟨_,wwT_rank⟩ (by rw [c]; decide) (rstep_M c e n)).2]
  exact run_strict ((rootAt epsilon_jump 0).1.reached (wwT_reach 0)) _ 1 1 (Nat.lt_succ_self n)

/-- From `k = 0`, with only rule 3 raising the counter, both tapes of rank ω^ω end at 10. -/
theorem run_ww (r : HasRankRaw wwT ((ω:O)^(ω:O))) (s : HasRankRaw preW ((ω:O)^(ω:O))) : runK 0 0 wwT ⟨_,r⟩ 0 = 10 ∧ runK 0 0 preW ⟨_,s⟩ 0 = 10 := by
  obtain ⟨a,b,_⟩ := full_not_rank
  have h : hardy CNam.omW 0 = 10 := by rw [CNam.hardy_omW]; decide
  rw [← CNam.ord_omW] at r s
  have p := CNam.run_name b r 0
  have q := CNam.run_name a s 0
  rw [h] at p q
  exact ⟨p,q⟩

/-! ## The BO root -/

/-- The ranks in the cone of `bo` are exactly the ordinals up to its rank, which the library proves to be `DotBuchholzReference.O`. -/
theorem bo_ranks : (∃ Q, Reaches Named.bo Q ∧ HasRankRaw Q x) ↔ x ≤ DotBuchholzReference.O := literal_rank_spectrum ConeDownJointStack.rank_bo

/-- **The sequences in the cone of the BO root**: below, strictly increasing, cofinal, with Bachmann's property, for every limit `≤ DotBuchholzReference.O`. -/
theorem bo_system : FSys {x | x ≤ DotBuchholzReference.O} (coneSeq Named.bo) := cone_system BOPath.bo ConeDownJointStack.rank_bo

/-- **Runs of the tapes in the cone of the BO root.** `H` is the Hardy function along `coneSeq Named.bo`. -/
theorem bo_runs (w : Reaches Named.bo P) (r : HasRankRaw P x) (n : ℕ) :
    runK 0 0 P ⟨x,r⟩ n = hO 0 (coneSeq Named.bo) x n ∧ hO 0 (coneSeq Named.bo) x n ≤ runK 0 1 P ⟨x,r⟩ n ∧
      runK 0 1 P ⟨x,r⟩ n < hO 0 (coneSeq Named.bo) x (n+1) ∧ hO 0 (coneSeq Named.bo) x n ≤ n + stepsK 1 1 P ⟨x,r⟩ n ∧
      fastT ⟨P,x,r⟩ n = fO (coneSeq Named.bo) x n := by
  have e := run_hardy BOPath.bo w r 0
  have hP := BOPath.bo.reached w
  obtain ⟨a,b⟩ := run_between hP ⟨x,r⟩ n
  refine ⟨e n,e n ▸ a,e (n+1) ▸ b,?_,fastT_eq BOPath.bo w r n⟩
  rw [← run_full,← e n]; exact a.trans (run_low hP r 1 1 n)

/-- `bo` itself. -/
theorem bo_steps (n : ℕ) : hO 0 (coneSeq Named.bo) DotBuchholzReference.O n ≤ n + stepsK 1 1 Named.bo ⟨_,ConeDownJointStack.rank_bo⟩ n :=
  (bo_runs (.refl _) ConeDownJointStack.rank_bo n).2.2.2.1
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fastT_name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.full_not_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.bo_runs

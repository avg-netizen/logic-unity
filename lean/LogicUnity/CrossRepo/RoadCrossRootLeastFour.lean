import LogicUnity.CrossRepo.RoadCrossRootLeastFourTri
import LogicUnity.CrossRepo.RoadCrossRootMainOpen
import LogicUnity.CrossRepo.RoadCrossRootBasesUnstCone
/-!
# CROSS-ROOT: the ranks of the valid tapes with at most four rows; 5 is the least number of rows for ε₀

* `rank_low`: a valid tape whose rows before the last have at most four entries has rank 1 if rule 3 applies to it, otherwise rank 0.
* **`four_ranks`**: every valid tape with at most four rows has a rank, and it is 0, 1, 2, 4, ω or ω^ω. `four_attained`: all six occur with four rows.
* **`leastEps0`**: `Open.LeastEps0`, 5 is the least number of rows for the rank ε₀ among all valid tapes; `jointEps0`: also in the joint class `OrdZ`.

No hypothesis. The rank ε₀ with 5 rows is `seed_shorter`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.LeastFour
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RawCallOrder (rawStep)
open LogicUnity.CrossRepo.RawShortRanked
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P : Pat}

/-! ## 1. Rows with at most four entries before the last row -/

/-- All rows before the last have at most four entries. -/
def Low (P : Pat) : Prop := ∀ r ∈ P.dropLast, r.1.length ≤ 4
instance (P : Pat) : Decidable (Low P) := by unfold Low; infer_instance

theorem case_low (h : ∀ r ∈ P, r.1.length ≤ 4) : Raw.case P ≠ .successor ∧ Raw.case P ≠ .limit := by
  unfold Raw.case Raw.kind
  rcases e : P.getLast? with _ | ⟨s,l⟩
  · constructor <;> split_ifs <;> simp
  · have b : s.length ≤ 4 := h _ (List.mem_of_getLast? e)
    have n6 : ¬ (s.take 3 = [0,1,2] ∧ s.length = 6 ∧ l = 3) := by omega
    have n5 : ¬ (s.take 3 = [0,1,2] ∧ s.length = 5) := by omega
    simp only [if_neg n6,if_neg n5]
    constructor <;> split_ifs <;> simp

theorem zero_low {a : O} (r : HasRankRaw P a) : Valid P → (∀ s ∈ P, s.1.length ≤ 4) → a = 0 := by
  induction r with
  | zero _ => intros; rfl
  | del c _ ih => exact fun v h => ih (raw_call_valid v (show rawStep _ 0 = some _ by simp [rawStep,c])) fun s m => h s (List.mem_of_mem_dropLast m)
  | succ c _ _ => exact fun _ h => absurd c (case_low h).1
  | lim _ _ c _ _ _ => exact fun _ h => absurd c (case_low h).2
  | @trans p q _ c e _ ih =>
    intro v h
    have st : rawStep p 0 = some q := by simp only [rawStep,c]; exact e
    exact ih (raw_call_valid v st) (call_rows v (fun s m => h s (List.mem_of_mem_dropLast m)) st)

/-- **The rank of a tape that is short before its last row**: 1 under rule 3, otherwise 0. -/
theorem rank_low (v : Valid P) (h : Low P) : HasRankRaw P (if Raw.case P = .successor then 1 else 0) := by
  obtain ⟨a,r⟩ := short_prefix_ranked P v h
  have z : ∀ {Q m b}, rawStep P m = some Q → HasRankRaw Q b → b = 0 := fun st s =>
    zero_low s (raw_call_valid v st) (call_rows v h st)
  suffices a = if Raw.case P = .successor then 1 else 0 from this ▸ r
  cases r with
  | zero c => simp [c]
  | del c s => simp [c, z (m := 0) (by simp [rawStep,c]) s]
  | succ c s => simp [c, z (m := 0) (by simp [rawStep,c]) s]
  | trans c e s => simp [c, z (m := 0) (by simp only [rawStep,c]; exact e) s]
  | lim f q c e s =>
    have : f = fun _ => 0 := funext fun m => z (m := m) (by simp only [rawStep,c]; exact e m) (s m)
    simp [c,this]

/-! ## 2. A test for the class `Tri` -/

def triB (P : Pat) : Bool := (List.range P.length).all fun k => match P[k]? with
  | none => true
  | some r => decide (r.1.length ≤ 4) ||
    (decide (2 ≤ k ∧ r.1.headD 0 < k-1 ∧ r = ([r.1.headD 0,k-1,k-1+1,k-1+2,k-1+3],2) ∧ P[k-1]? = some ([r.1.headD 0,k-1,k-1+1,k-1+2],1) ∧ P[k-2]? = some ([r.1.headD 0,k-1,k-1+1],1)) &&
      (P.drop (k+1)).all fun s => s.1.all fun e => decide (e ≠ k ∧ e ≠ k+1))
theorem triB_tri (h : triB P = true) : Tri P := by
  intro k r e
  have b := (List.getElem?_eq_some_iff.mp e).1
  have w := List.all_eq_true.mp h k (List.mem_range.mpr b)
  rw [e] at w
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at w
  rcases w with s | ⟨⟨a,b,c,d,f⟩,g⟩
  · exact .inl s
  · refine .inr ⟨r.1.headD 0,k-1,by omega,by omega,b,c,d,f,fun j s kj ej z zm => ?_⟩
    have m : s ∈ P.drop (k+1) := List.mem_iff_getElem?.mpr ⟨j-(k+1),by rw [List.getElem?_drop,show k+1+(j-(k+1)) = j by omega]; exact ej⟩
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp g s m) z zm)

/-! ## 3. The tapes that begin with (0,1,2)(0,1,2,3)(0,1,2,3,4) -/

abbrev five : Pat := base ++ [([0,1,2,3,4],2)]

/-- (0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,4,5) has rank 1. -/
theorem rank_0145 : HasRankRaw (five ++ [([0,1,4,5],1)]) 1 :=
  Tri.rank_one (valid_iff_syntax.mpr (by decide +kernel)) (triB_tri (by decide +kernel)) rfl

/-- (0,1,2)(0,1,2,3)(0,1,2,3,4)(2,4,5) has rank 1: two calls lead into the class. -/
theorem rank_245 : HasRankRaw (five ++ [([2,4,5],1)]) 1 := by
  refine .trans (by decide +kernel) (q := five ++ [([0,1,4,5],1),([0,1,4,5,6],2)]) (by decide +kernel) ?_
  refine .trans (by decide +kernel) (q := five ++ [([0,1,4,5],1),([4,5,6],1),([4,5,6,7],1),([4,5,6,7,8],2)]) (by decide +kernel) ?_
  exact Tri.rank_one (valid_iff_syntax.mpr (by decide +kernel)) (triB_tri (by decide +kernel)) rfl

/-- The terms of ω and ω^ω. -/
def tW : Ot := .pw (.pw .z .z) .z
def tWW : Ot := .pw tW .z
theorem tW_val : tW.val = ω := by simp [tW,Ot.val]
theorem tWW_val : tWW.val = ω^(ω:O) := by simp [tWW,tW,Ot.val]

/-- Which of the two terms a reading gives. -/
def isW : Ot → Bool | .pw (.pw .z .z) .z => true | _ => false
def isWW : Ot → Bool | .pw (.pw (.pw .z .z) .z) .z => true | _ => false
theorem isW_eq {t : Ot} (h : isW t = true) : t = tW := by unfold isW at h; split at h; · rfl
                                                          · cases h
theorem isWW_eq {t : Ot} (h : isWW t = true) : t = tWW := by unfold isWW at h; split at h; · rfl
                                                             · cases h
theorem wide_term {t : Ot} {q : Ot → Bool} (e : ∀ {s}, q s = true → s = t) (k : ℕ) (h : ((Tool.wide k P).bind id).any q = true) : HasRankRaw P t.val := by
  cases w : Tool.wide k P with
  | none => rw [w] at h; cases h
  | some o =>
    cases o with
    | none => rw [w] at h; cases h
    | some s =>
      rw [w] at h
      obtain rfl := e (show q s = true from h)
      exact (Tool.wide_yes w).2.rank

theorem rank_lim : HasRankRaw (five ++ [([0,1,2,3,4,5],3)]) ω := tW_val ▸ wide_term isW_eq 4 (by decide +kernel)
theorem rank_2345 : HasRankRaw (five ++ [([2,3,4,5],1)]) (ω^(ω:O)) := tWW_val ▸ wide_term isWW_eq 4 (by decide +kernel)
theorem rank_012345 : HasRankRaw (five ++ [([0,1,2,3,4,5],2)]) (ω^(ω:O)) := tWW_val ▸ wide_term isWW_eq 4 (by decide +kernel)

/-! ## 4. All tapes with at most four rows -/

/-- The ranks of the tapes with at most four rows. -/
def ranks4 : Set O := {0,1,2,4,ω,ω^(ω:O)}

/-- The tapes with four rows that are not covered by `rank_low` or by a run without limit calls in 60 steps. -/
theorem split4 : (Count.tapes 2).all (fun P => decide (Low P) ||
    (decide (P ∈ [five ++ [([0,1,4,5],1)],five ++ [([2,4,5],1)],five ++ [([0,1,2,3,4,5],3)],five ++ [([2,3,4,5],1)],five ++ [([0,1,2,3,4,5],2)]]) ||
      [some 1,some 2,some 4].contains (Unst.runRk 60 P))) = true := by
  decide +kernel
theorem split3 : (Count.tapes 1).all (fun P => decide (Low P)) = true := by decide +kernel

/-- **Every valid tape with at most four rows has a rank, one of 0, 1, 2, 4, ω, ω^ω.** -/
theorem four_ranks (v : Valid P) (l : P.length ≤ 4) : ∃ α ∈ ranks4, HasRankRaw P α := by
  have two := v.base_len
  have low : Low P → ∃ α ∈ ranks4, HasRankRaw P α := fun h => ⟨_,by split_ifs <;> simp [ranks4],rank_low v h⟩
  rcases (by omega : P.length = 0+2 ∨ P.length = 1+2 ∨ P.length = 2+2) with e | e | e
  · have b : P = base := List.mem_singleton.mp ((Count.tapes_iff 0 P).mpr ⟨v,e⟩)
    exact low (b ▸ (by decide : Low base))
  · exact low (of_decide_eq_true (List.all_eq_true.mp split3 P ((Count.tapes_iff 1 P).mpr ⟨v,e⟩)))
  · have a := List.all_eq_true.mp split4 P ((Count.tapes_iff 2 P).mpr ⟨v,e⟩)
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with a | (rfl | rfl | rfl | rfl | rfl) | a | a | a
    · exact low a
    · exact ⟨_,by simp [ranks4],rank_0145⟩
    · exact ⟨_,by simp [ranks4],rank_245⟩
    · exact ⟨_,by simp [ranks4],rank_lim⟩
    · exact ⟨_,by simp [ranks4],rank_2345⟩
    · exact ⟨_,by simp [ranks4],rank_012345⟩
    · exact ⟨_,by simp [ranks4],Unst.runRk_sound 60 a⟩
    · exact ⟨_,by simp [ranks4],Unst.runRk_sound 60 a⟩
    · exact ⟨_,by simp [ranks4],Unst.runRk_sound 60 a⟩

theorem four_ranked (v : Valid P) (l : P.length ≤ 4) : Ranked P := let ⟨α,_,r⟩ := four_ranks v l; ⟨α,r⟩

/-- **All six occur**, with four rows. -/
theorem four_attained : ∀ α ∈ ranks4, ∃ P, Valid P ∧ P.length = 4 ∧ HasRankRaw P α := by
  have go : ∀ {P : Pat} {n : ℕ}, OmegaLinedSeeds.patternSyntax P = true → P.length = 4 → Unst.runRk 60 P = some n → ∃ P, Valid P ∧ P.length = 4 ∧ HasRankRaw P (n : O) :=
    fun a b c => ⟨_,valid_iff_syntax.mpr a,b,Unst.runRk_sound 60 c⟩
  rintro α (rfl | rfl | rfl | rfl | rfl | rfl)
  · simpa using go (P := base ++ [([0,3,4],1),([0,4,5],1)]) (n := 0) (by decide +kernel) rfl (by decide +kernel)
  · exact ⟨_,valid_iff_syntax.mpr (by decide +kernel),rfl,rank_0145⟩
  · simpa using go (P := five ++ [([3,4,5],1)]) (n := 2) (by decide +kernel) rfl (by decide +kernel)
  · simpa using go (P := five ++ [([0,1,3,4,5],2)]) (n := 4) (by decide +kernel) rfl (by decide +kernel)
  · exact ⟨_,valid_iff_syntax.mpr (by decide +kernel),rfl,rank_lim⟩
  · exact ⟨_,valid_iff_syntax.mpr (by decide +kernel),rfl,rank_2345⟩

theorem ranks4_lt {α : O} (h : α ∈ ranks4) : α < ε₀ := by
  have w : (ω:O) < ε₀ := omega0_lt_epsilon 0
  have ww : ω^(ω:O) < ε₀ := by
    have := (opow_lt_opow_iff_right one_lt_omega0).mpr w
    rwa [omega0_opow_epsilon] at this
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact omega0_pos.trans w
  · exact one_lt_omega0.trans w
  · exact (natCast_lt_omega0 2).trans w
  · exact (natCast_lt_omega0 4).trans w
  · exact w
  · exact ww

/-- **5 is the least number of rows for the rank ε₀, among all valid tapes.** -/
theorem leastEps0 : Open.LeastEps0 := Open.leastEps0_iff.mpr fun P v l r => by
  obtain ⟨α,m,s⟩ := four_ranks v l
  have := ranks4_lt m
  rw [hasRankRaw_unique s r] at this
  exact lt_irrefl _ this
/-- **So it is in the joint class.** -/
theorem jointEps0 : Open.JointEps0 := leastEps0.joint

end LogicUnity.CrossRepo.RoadCrossRoot.LeastFour

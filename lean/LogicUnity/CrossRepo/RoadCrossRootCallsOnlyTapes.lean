import LogicUnity.CrossRepo.RoadCrossRootCallsOnly
import LogicUnity.CrossRepo.RoadCrossRootNamesMoreMain
import LogicUnity.CrossRepo.RoadCrossRootPlainArithNames
import LogicUnity.Lanes.AstraA8.Attach
/-!
# CROSS-ROOT: from the calls alone, for the names of tapes

* **`no_names`**: for the system `halt` of `RoadCrossRootCallsOnly` no partial recursive function names the ranks, with the names of the library. **`no_finder`**: nor does one find a tape with the same rank in a class whose names are known;
  for the chain cones (`no_finder_cone`) and `OrdK` (`no_finder_ordK`) with no hypothesis, for `OrdC` under `NamesC` (`no_finder_ordC`).
* `tapes`: the valid tapes as such a system. So a positive answer to the main question must use more than that the tapes are a computable system of calls with small ranks.
* **`mainQuestion_iff_limitStep`**: the main question holds exactly if one program does the step at the limit tapes: from a valid limit tape of rank below H and a name of the rank of one entry, a name of the rank. The place of the entry may be any fixed computable one.
* `entries_form`: known is the form of the entries themselves, U and 2^(m+1) copies of a block D.
* `mainQuestion_of_patterns`: it holds if the names of the entries follow countably many patterns from a computable place on, separated there (`TapePatterns`). **OPEN**, as far as this project knows.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.CallsOnly
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith (ord3 ord3_computable ord3_spec zero_name sum_program)
open LogicUnity.CrossRepo.GeminiCrossRootNamesBridge (InChainCone)
open More (names_cone)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q : Pat} {x y r : O} {K : Pat → Prop} {i : CutAddr}

/-! ## No program for the system `halt` -/

theorem om_low : (ω:O) < height εF := CtoA.om_low
theorem two_low : (ω+ω:O) < height εF := by
  rw [← Ordinal.mul_two]
  exact (by simpa using mul_lt_mul_of_pos_left (natCast_lt_omega0 2) omega0_pos : (ω:O)*2 < ω*ω).trans (height_times om_low)
theorem ranks_low {p : ℕ × ℕ} (h : halt.Rank p r) : r < height εF := by
  obtain ⟨s,l,k⟩ := halt_ranked p
  exact h.unique k ▸ l.trans_lt two_low

/-- **No partial recursive function names the ranks of `halt`.** -/
theorem no_names : ¬ ∃ f : ℕ × ℕ →. CutAddr, Partrec f ∧ ∀ p r, halt.Rank p r → ∃ i ∈ f p, Nm i r := by
  obtain ⟨w,hw⟩ := CtoA.ex_name om_low
  have c : Computable fun i : CutAddr => decide (ord3 (i,w) = 2) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 2)).decide.to_comp.comp (ord3_computable.comp (Computable.pair .id (.const w)))
  refine no_program Nm c.partrec (fun i h => ?_) fun i h => ?_
  · rcases ord3_spec h hw with ⟨_,l⟩ | ⟨e,_⟩ | ⟨_,l⟩
    · exact absurd l (lt_irrefl _)
    · simp [e]
    · exact absurd l (lt_irrefl _)
  · have big : (ω:O) < ω+ω := by simp [omega0_pos]
    rcases ord3_spec h hw with ⟨_,l⟩ | ⟨_,e⟩ | ⟨e,_⟩
    · exact absurd (l.trans big) (lt_irrefl _)
    · exact absurd e big.ne'
    · simp [e]

/-- **No partial recursive function finds a tape with the same rank in K, if the names of K are known.** -/
theorem no_finder (n : Names K) : ¬ ∃ f : ℕ × ℕ →. Pat, Partrec f ∧ ∀ p r, halt.Rank p r → ∃ Q ∈ f p, K Q ∧ Valid Q ∧ HasRankRaw Q r := by
  rintro ⟨f,cf,hf⟩
  obtain ⟨g,cg,hg⟩ := n
  refine no_names ⟨fun p => (f p).bind g,cf.bind (cg.comp Computable.snd).to₂,fun p r h => ?_⟩
  obtain ⟨Q,m,k,v,q⟩ := hf p r h
  obtain ⟨i,m',n⟩ := hg Q r k v q (ranks_low h)
  exact ⟨i,Part.mem_bind m m',n⟩
theorem no_finder_cone : ¬ ∃ f : ℕ × ℕ →. Pat, Partrec f ∧ ∀ p r, halt.Rank p r → ∃ Q ∈ f p, InChainCone Q ∧ Valid Q ∧ HasRankRaw Q r := no_finder names_cone
theorem no_finder_ordK : ¬ ∃ f : ℕ × ℕ →. Pat, Partrec f ∧ ∀ p r, halt.Rank p r → ∃ Q ∈ f p, OrdK Q ∧ Valid Q ∧ HasRankRaw Q r :=
  no_finder ⟨_,run_partrec nameCl_computable,ordK_known⟩
theorem no_finder_ordC (h : NamesC) : ¬ ∃ f : ℕ × ℕ →. Pat, Partrec f ∧ ∀ p r, halt.Rank p r → ∃ Q ∈ f p, OrdC Q ∧ Valid Q ∧ HasRankRaw Q r := no_finder h
/-- That such a tape exists is known. -/
theorem tape_exists {p : ℕ × ℕ} (h : halt.Rank p r) : ∃ Q, InChainCone Q ∧ Valid Q ∧ HasRankRaw Q r := by
  obtain ⟨i,n⟩ := CtoA.ex_name (ranks_low h)
  obtain ⟨Q,_,q⟩ := More.tapeOf_spec n
  exact ⟨Q,q⟩

/-! ## The tapes as a system of calls -/

/-- The tapes. -/
noncomputable def tapes : Calls Pat where
  kind := Raw.case
  next P m := (rawStep P m).getD []
  kind_comp := case_computable
  next_comp := (Computable.option_getD step_computable (Computable.const [])).to₂

theorem tapes_rank (h : HasRankRaw P x) : tapes.Rank P x := by
  induction h with
  | zero c => exact .zero c
  | @del p a c _ ih => exact .del c (by simpa [tapes,rawStep,c] using ih)
  | @succ p a c _ ih => exact .succ c (by simpa [tapes,rawStep,c] using ih)
  | @lim p f q c e _ ih => exact .lim f c fun m => by simpa [tapes,rawStep,c,e m] using ih m
  | @trans p q a c e _ ih => exact .trans c (by simpa [tapes,rawStep,c,e] using ih)
theorem rank_back (h : HasRankRaw P x) (k : tapes.Rank P y) : HasRankRaw P y := (tapes_rank h).unique k ▸ h

/-- A valid tape with a rank. -/
def Good (P : Pat) : Prop := Valid P ∧ Ranked P
theorem good_call {m : ℕ} (g : Good P) (h : rawStep P m = some Q) : Good Q :=
  ⟨raw_call_valid g.1 h,RawLiteralReach.ranked_on_call ⟨m,h⟩ g.2⟩
/-- A tape with a rank has its calls. -/
theorem has_call (h : HasRankRaw P x) : (P |> Raw.case) ≠ .zero → rawStep P 0 = some (tapes.next P 0) ∧ (Raw.case P = .limit → ∀ m, rawStep P m = some (tapes.next P m)) := by
  intro z
  cases h with
  | zero c => exact absurd c z
  | del c _ => simp [tapes,rawStep,c]
  | succ c _ => simp [tapes,rawStep,c]
  | lim f q c e _ => simp [tapes,rawStep,c,e]
  | trans c e _ => simp [tapes,rawStep,c,e]
theorem good_closed : tapes.Closed Good := by
  intro P Q g c
  obtain ⟨x,r⟩ := g.2
  unfold Calls.Call at c
  split_ifs at c with l
  · obtain ⟨m,rfl⟩ := c
    exact good_call g ((has_call r (by change Raw.case P = _ at l; simp [l])).2 l m)
  · obtain ⟨z,rfl⟩ := c
    exact good_call g (has_call r z).1

/-! ## The step at the limit tapes -/

/-- **One program for the step at the limit tapes**: from a valid limit tape P of rank below H and a name of the rank of its entry number `at' P` it finds a name of the rank of P. -/
def LimitStep (at' : Pat → ℕ) : Prop :=
  ∃ F : Pat × CutAddr →. CutAddr, Partrec F ∧ ∀ P Q x y i, Valid P → Raw.case P = .limit → HasRankRaw P x → x < height εF →
    rawStep P (at' P) = some Q → HasRankRaw Q y → Nm i y → ∃ j ∈ F (P,i), Nm j x

/-- **The entries of a valid limit tape have one form, in which m is only the number of copies.** What is open is the form of the names of their ranks. -/
theorem entries_form (v : Valid P) (l : Raw.case P = .limit) :
    ∃ (U D : Pat) (b : ℕ), 3 ≤ b ∧ U.length+1 = b ∧ 0 < D.length ∧ P.dropLast = U++D ∧ ∀ m, rawStep P m = some (U++RawTransientClosure.copies b D (2^(m+1))) := by
  obtain ⟨X,a,rfl,p,b⟩ := RawTransientClosure.limit_node v l
  refine ⟨X.take (a-1),X.drop (a-1),a,p,by rw [List.length_take]; omega,by rw [List.length_drop]; omega,by simp,fun m => ?_⟩
  have n : nodeRow a (X.length+1) = ([0,1,2,a,X.length+1,X.length+2],3) := by simp [nodeRow,show a ≠ 0 by omega]
  rw [n] at v ⊢
  exact (LogicUnity.Lanes.AstraA8.node_run p v m).2

/-- **The main question is the question of the step at the limit tapes**, for every fixed computable place. The other four rules are no part of the difficulty. -/
theorem mainQuestion_iff_limitStep {at' : Pat → ℕ} (ca : Computable at') : MainQuestion ↔ LimitStep at' := by
  constructor
  · rintro ⟨f,cf,hf⟩
    exact ⟨fun q => f q.1,cf.comp .fst,fun P _ x _ _ v _ r l _ _ _ => hf P x trivial v r l⟩
  · rintro ⟨F,cF,hF⟩
    obtain ⟨o,ho⟩ := zero_name
    obtain ⟨u,hu⟩ := CtoA.ex_name (one_lt_omega0.trans om_low)
    obtain ⟨s,cs,hs⟩ := sum_program
    obtain ⟨f,cf,hf⟩ := names_of_step (S := tapes) (N := Nm) (B := height εF) good_closed ca cF ho
      (s := fun i => s (i,u)) (cs.comp (Computable.pair .id (.const u))) (fun i a d => hs i u a 1 d hu) fun P r a i g c h l e n => by
        obtain ⟨_,q⟩ := g.2
        have st := (has_call q (by change Raw.case P = _ at c; simp [c])).2 c (at' P)
        obtain ⟨_,k⟩ := (good_call g st).2
        exact hF P _ r a i g.1 c (rank_back q h) l st (rank_back k e) n
    exact ⟨f,cf,fun P x _ v r l => hf P x ⟨v,x,r⟩ (tapes_rank r) l⟩

/-- **OPEN: patterns for the entries of limit tapes.** There are a computable place `at' P`, a computable table of patterns (`g (p,m)`: the name of entry m, `t p`: the name of the supremum), such that the entries of every valid limit tape P of rank
below H follow a pattern from the place on, and patterns that name the same ordinal at this place and may stand for P have the same supremum. -/
def TapePatterns : Prop :=
  ∃ (at' : Pat → ℕ) (g : ℕ × ℕ → CutAddr) (t : ℕ → CutAddr), Computable at' ∧ Computable g ∧ Computable t ∧ (∀ p m, ∃ a, Nm (g (p,m)) a) ∧
    ∀ P x, Valid P → Raw.case P = .limit → HasRankRaw P x → x < height εF →
      (∃ p, Nm (t p) x ∧ ∀ m, at' P ≤ m → ∀ Q a, rawStep P m = some Q → HasRankRaw Q a → Nm (g (p,m)) a) ∧
      ∀ p q a, Nm (g (p,at' P)) a → Nm (g (q,at' P)) a → Nm (t p) x → Nm (t q) x

theorem mainQuestion_of_patterns (h : TapePatterns) : MainQuestion := by
  obtain ⟨at',g,t,ca,cg,ct,all,h⟩ := h
  obtain ⟨o,ho⟩ := zero_name
  obtain ⟨u,hu⟩ := CtoA.ex_name (one_lt_omega0.trans om_low)
  obtain ⟨s,cs,hs⟩ := sum_program
  have ce : Computable fun q : CutAddr × CutAddr => decide (ord3 q = 1) := (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide.to_comp.comp ord3_computable
  have he : ∀ i j a b, Nm i a → Nm j b → (decide (ord3 (i,j) = 1) = true ↔ a = b) := fun i j a b d e => by
    rcases ord3_spec d e with ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩
    · simp [k,l.ne]
    · simp [k,l]
    · simp [k,l.ne']
  obtain ⟨f,cf,hf⟩ := names_of_patterns (S := tapes) (N := Nm) (B := height εF) good_closed ca cg ct ce he ho
    (s := fun i => s (i,u)) (cs.comp (Computable.pair .id (.const u))) (fun i a d => hs i u a 1 d hu) all
    (fun P r gP c k l => by
      obtain ⟨_,q⟩ := gP.2
      obtain ⟨p,tp,w⟩ := (h P r gP.1 c (rank_back q k) l).1
      refine ⟨p,tp,fun m lm a e => ?_⟩
      have st := (has_call q (by change Raw.case P = _ at c; simp [c])).2 c m
      obtain ⟨_,z⟩ := (good_call gP st).2
      exact w m lm _ a st (rank_back z e))
    fun P r gP c k l => (h P r gP.1 c (rank_back gP.2.choose_spec k) l).2
  exact ⟨f,cf,fun P x _ v r l => hf P x ⟨v,x,r⟩ (tapes_rank r) l⟩

#print axioms no_names
#print axioms no_finder_cone
#print axioms no_finder_ordC
#print axioms mainQuestion_iff_limitStep
#print axioms mainQuestion_of_patterns
end LogicUnity.CrossRepo.RoadCrossRoot.CallsOnly

import LogicUnity.CrossRepo.RoadCrossRootPlainRunParts
import LogicUnity.CrossRepo.RoadCrossRootOpsEdgeMain
import LogicUnity.CrossRepo.RoadCrossRootOpsGrowValue
import LogicUnity.CrossRepo.RoadCrossRootOpsGrowPart

/-! # Numbers of names and several tapes: proofs

`rows_iff`: the plain number of rows is `CNam.rowsC`. `count_eq`: the plain count is `numU`. `play_lib`, `lib_play`: for tapes in the chain the plain plays are `PlayT 0 0`. `countResults` proves all statements of
`RoadCrossRootPlainRunNames`. -/
set_option maxRecDepth 4000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainCount

open PlainMain hiding isName_iff
open PlainMore PlainArith
open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawLiteralReach
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open PointerCover.Stack
open BOPath.Above.Product (epsStep epsilon_jump)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
private abbrev LValid := RawBLPWellFormed.Valid
variable {x y z s : O} {u v w p : CNam} {us : List CNam} {P Q : Tape} {l : List Tape} {k k' n m : ℕ}

/-! ## The least number of rows -/

theorem rows_iff : Rows u.ord k ↔ rowsC u = k := by
  constructor
  · rintro ⟨P,h,e⟩; rw [← least_rows h,e]
  · rintro rfl
    obtain ⟨P,h⟩ := least_ex u
    exact ⟨P,h,least_rows h⟩
theorem rows_name (h : Rows x k) : ∃ u : CNam, u.ord = x ∧ rowsC u = k := by
  obtain ⟨P,h,e⟩ := h
  obtain ⟨u,rfl,_⟩ := PlainRun.chain_name h.1 h.2.1
  exact ⟨u,rfl,by rw [← least_rows h,e]⟩
theorem rows_set (x : O) (k : ℕ) : {u : O | u < x ∧ Rows u k} = CNam.ord '' {u : CNam | u.ord < x ∧ rowsC u = k} := by
  ext y
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨u,rfl,e⟩ := rows_name h
    exact ⟨u,⟨l,e⟩,rfl⟩
  · rintro ⟨u,⟨l,e⟩,rfl⟩; exact ⟨l,rows_iff.mpr e⟩
theorem count_eq (x : O) (k : ℕ) : count x k = numU x k := by
  rw [count,rows_set,Set.ncard_image_of_injective _ ord_injective]; rfl

theorem rowsFirst : RowsFirst := by
  refine ⟨?_,fun x k h => ?_,fun k => ?_,fun k two => ?_⟩
  · rw [← ord_zero]; exact rows_iff.mpr rowsC_zero
  · obtain ⟨u,rfl,e⟩ := rows_name h
    rw [← ord_one,← ord_add]; exact rows_iff.mpr (by rw [rowsC_succ,e])
  · refine ((names_eq_fin k).image CNam.ord).subset fun x h => ?_
    obtain ⟨u,rfl,e⟩ := rows_name h
    exact ⟨u,e,rfl⟩
  · obtain ⟨u,h⟩ := names_least k two
    exact ⟨_,rows_iff.mpr h⟩
theorem rowsSum : RowsSum := fun x y a b c hx hy h => by
  obtain ⟨u,rfl,rfl⟩ := rows_name hx
  obtain ⟨v,rfl,rfl⟩ := rows_name hy
  rw [← ord_add,rows_iff] at h
  subst h
  refine ⟨rowsC_add_le u v,fun g => rowsC_add fun p m => ?_⟩
  by_cases z : v = 0
  · rw [z,headP_zero]; exact zero_le' _
  · exact le_ord.mpr (g _ _ (parts_of u) (parts_of v) _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem (by rw [parts_cons z]; exact List.mem_cons_self)))
theorem rowsTop : RowsTop := fun n k x two hk r => by
  rw [T_eq] at hk r
  have w : Reaches (family epsStep n) ((family epsStep n).take k) := Calc.reach_pre (rootAt epsilon_jump n).1 (List.take_prefix _ _) (by rw [List.length_take]; omega)
  obtain ⟨u,rfl,_,q⟩ := PlainRun.chain_name (inChain_iff.mpr ⟨n,w⟩) r
  obtain ⟨a,b⟩ := rowsC_top two hk q
  refine ⟨⟨_,a,rows_iff.mpr rfl⟩,?_⟩
  rintro y ⟨j,hj,h⟩
  obtain ⟨v,rfl,e⟩ := rows_name h
  exact le_ord.mp (b (show rowsC v ≤ k from e.trans_le hj))
theorem rowsSeq : RowsSeq := fun x y n k l lim e h => by
  obtain ⟨u,rfl⟩ := name_ord l
  obtain rfl := entry_iff.mp e
  have c := kind_limit lim
  obtain ⟨a,b⟩ := rowsC_max c n
  obtain rfl := rows_iff.mp h
  refine ⟨⟨lt_ord.mp a.1,_,le_rfl,h⟩,?_⟩
  rintro z ⟨hz,j,hj,g⟩
  obtain ⟨v,rfl,e⟩ := rows_name g
  exact le_ord.mp (b ⟨lt_ord.mpr hz,e.trans_le hj⟩)

/-! ## The numbers -/

theorem countGrowth : CountGrowth := by
  refine ⟨fun x => ?_,fun x h k hk => ?_,fun x k => ?_,fun a => ?_⟩
  · simp only [count_eq,C_eq]; exact growth_iff
  · rw [C_eq] at h; rw [count_eq]
    exact (growth_gap x).1.resolve_left (fun e => absurd (growth_iff.mp e) (not_lt.mpr h)) k hk
  · rw [count_eq]; exact (growth_gap x).2 k
  · obtain ⟨x,h,k,e⟩ := no_common a
    exact ⟨x,by rwa [C_eq],k,by rwa [count_eq]⟩
theorem countSmall : CountSmall := by
  simp only [CountSmall,count_eq]
  refine ⟨fun k h => ge_e0 h,le_e0,le_ew,⟨deriv (fun a : O => ε_ a) 0,?_,zeta_count⟩,names_part,values_e0,values_ew⟩
  have N : Order.IsNormal (fun a : O => ε_ a) := epsilon_jump.normal
  rw [deriv_zero_right]
  exact ⟨nfp_fp N 0,fun a h => nfp_le_fp N.strictMono.monotone (zero_le (a:=a)) h.le⟩

/-! ## Several tapes -/

/-- One step of a plain play. -/
def StepR (P : Tape) (k : ℕ) (Q : Tape) (k' : ℕ) : Prop :=
  (rule P = 2 ∨ rule P = 5) ∧ call P 0 = some Q ∧ k' = k ∨ rule P = 3 ∧ call P 0 = some Q ∧ k' = k+1 ∨ rule P = 4 ∧ call P k = some Q ∧ k' = k
theorem StepR.play {l l' : List Tape} (h : StepR P k Q k') (g : Play (l++Q::l') k' n) : Play (l++P::l') k n := by
  rcases h with ⟨a,b,rfl⟩|⟨a,b,rfl⟩|⟨a,b,rfl⟩
  exacts [.quiet a b g,.down a b g,.limit a b g]
theorem step_lib (v : LValid P) (h : StepR P k Q k') : Raw.case P ≠ .zero ∧ rstep 0 0 (P,k) = (Q,k') := by
  rcases h with ⟨a,e,rfl⟩|⟨a,e,rfl⟩|⟨a,e,rfl⟩ <;> rw [call_eq v] at e
  · rcases a with a|a
    · have c := (PlainRun.rule_of v (c:=.del)).mp a
      refine ⟨by rw [c]; decide,?_⟩
      rw [rstep_del c]; simp [rawStep,c] at e; rw [e]; rfl
    · have c := (PlainRun.rule_of v (c:=.M)).mp a
      exact ⟨by rw [c]; decide,rstep_M c (by simpa [rawStep,c] using e) k'⟩
  · have c := (PlainRun.rule_of v (c:=.successor)).mp a
    refine ⟨by rw [c]; decide,?_⟩
    rw [rstep_succ c]; simp [rawStep,c] at e; rw [e]
  · have c := (PlainRun.rule_of v (c:=.limit)).mp a
    exact ⟨by rw [c]; decide,rstep_lim c e⟩
theorem step_ex (v : LValid P) (r : HasRankRaw P x) (c : Raw.case P ≠ .zero) (k : ℕ) : ∃ Q k', StepR P k Q k' := by
  obtain ⟨s,e,h⟩ := PlainRun.run_ex (t:=0) (d:=0) r v k
  cases h with
  | stop h => exact absurd ((PlainRun.rule_of v (c:=.zero)).mp h) c
  | quiet a b _ => exact ⟨_,_,.inl ⟨a,b,rfl⟩⟩
  | down a b _ => exact ⟨_,_,.inr (.inl ⟨a,b,rfl⟩)⟩
  | limit a b _ => exact ⟨_,_,.inr (.inr ⟨a,b,rfl⟩)⟩
theorem step_in (c : InChain P) (h : StepR P k Q k') : InChain Q := by
  obtain ⟨m,w⟩ := inChain_iff.mp c
  have go : ∀ {i}, call P i = some Q → InChain Q := fun e => inChain_iff.mpr ⟨m,w.trans (.call ⟨_,(call_eq (chain_valid c) _).symm.trans e⟩)⟩
  rcases h with ⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩ <;> exact go e
theorem all_in {l l' : List Tape} (c : ∀ R ∈ l++P::l', InChain R) (h : InChain Q) : ∀ R ∈ l++Q::l', InChain R := fun R m => by
  rcases List.mem_append.mp m with m|m
  · exact c R (List.mem_append_left _ m)
  rcases List.mem_cons.mp m with rfl|m
  · exact h
  · exact c R (List.mem_append_right _ (List.mem_cons_of_mem _ m))
theorem mid_in {l l' : List Tape} (c : ∀ R ∈ l++P::l', InChain R) : InChain P := c P (List.mem_append_right _ List.mem_cons_self)
theorem chain_ranked (c : InChain P) : ∃ u : CNam, Cn P u := by
  obtain ⟨m,w⟩ := inChain_iff.mp c
  obtain ⟨x,r⟩ := ((rootAt epsilon_jump m).1.reached w).ranked
  obtain ⟨u,rfl⟩ := CNam.name_of w r
  exact ⟨u,⟨m,w⟩,r⟩
theorem step_play {l l' : List Tape} (s : StepR P k Q k') (c : ∀ R ∈ l++P::l', InChain R) (ih : (∀ R ∈ l++Q::l', InChain R) → PlayT 0 0 (l++Q::l') k' n) :
    PlayT 0 0 (l++P::l') k n := by
  obtain ⟨a,b⟩ := step_lib (chain_valid (mid_in c)) s
  exact .step _ _ a (by rw [b]; exact ih (all_in c (step_in (mid_in c) s)))
theorem play_lib (h : Play l k n) (c : ∀ R ∈ l, InChain R) : PlayT 0 0 l k n := by
  induction h with
  | done h => exact .done _ fun P m => (PlainRun.rule_of (chain_valid (c P m)) (c:=.zero)).mp (h P m)
  | quiet a b _ ih => exact step_play (.inl ⟨a,b,rfl⟩) c ih
  | down a b _ ih => exact step_play (.inr (.inl ⟨a,b,rfl⟩)) c ih
  | limit a b _ ih => exact step_play (.inr (.inr ⟨a,b,rfl⟩)) c ih
theorem lib_play (h : PlayT 0 0 l k n) (c : ∀ R ∈ l, InChain R) : Play l k n := by
  induction h with
  | done k h => exact .done fun P m => (PlainRun.rule_of (chain_valid (c P m)) (c:=.zero)).mpr (h P m)
  | @step l P l' k n a _ ih =>
    have cP := mid_in c
    obtain ⟨u,hu⟩ := chain_ranked cP
    obtain ⟨Q,k',s⟩ := step_ex (chain_valid cP) hu.2 a k
    rw [(step_lib (chain_valid cP) s).2] at ih
    exact s.play (ih (all_in c (step_in cP s)))
theorem names_ex : ∀ {l : List Tape}, (∀ P ∈ l, InChain P) → ∃ us, List.Forall₂ Cn l us
  | [], _ => ⟨[],.nil⟩
  | P::l, c => by
    obtain ⟨u,h⟩ := chain_ranked (c P List.mem_cons_self)
    obtain ⟨us,g⟩ := names_ex fun Q m => c Q (List.mem_cons_of_mem _ m)
    exact ⟨u::us,.cons h g⟩
theorem cn_plain (h : Cn P u) : PlainRank P u.ord := (chain_rank (inChain_iff.mpr h.1)).mpr h.2
theorem sum_ex (h : List.Forall₂ Cn l us) : TapeSum l (nsumL us).ord := by
  induction h with
  | nil => rw [nsumL,List.foldr_nil,ord_zero]; exact .nil
  | cons a _ ih => exact .cons (cn_plain a) ih (nat_iff.mpr rfl)
theorem sum_eq (h : List.Forall₂ Cn l us) (g : TapeSum l s) : s = (nsumL us).ord := by
  induction g generalizing us with
  | nil => cases h; rw [nsumL,List.foldr_nil,ord_zero]
  | cons r _ n ih =>
    cases h with
    | cons a h =>
      obtain rfl := hasRankRaw_unique ((chain_rank (inChain_iff.mpr a.1)).mp r) a.2
      rw [ih h] at n
      exact nat_eq n
theorem playGreatest : PlayGreatest := fun l c => by
  obtain ⟨us,h⟩ := names_ex c
  refine ⟨⟨_,ord_low _,sum_ex h⟩,fun s k m g hm => ?_⟩
  rw [sum_eq h g,hardy_iff] at hm
  obtain ⟨a,b⟩ := play_greatest h k
  rw [hm]
  exact ⟨lib_play a c,fun n w => b (play_lib w c)⟩

/-- **All statements of `RoadCrossRootPlainRunNames`.** -/
theorem countResults : CountResults := ⟨⟨partsKnown,natSumKnown,leftKnown⟩,⟨rowsFirst,rowsSum,rowsTop,rowsSeq⟩,⟨countGrowth,countSmall⟩,playGreatest⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainCount

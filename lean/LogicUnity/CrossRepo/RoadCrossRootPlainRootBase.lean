import LogicUnity.CrossRepo.RoadCrossRootPlainRoot
import LogicUnity.CrossRepo.RoadCrossRootPlainArithNames
import LogicUnity.CrossRepo.RoadCrossRootWqoFive
import LogicUnity.CrossRepo.RoadCrossRootWqoFit
import LogicUnity.CrossRepo.RoadCrossRootBasesExactFive

/-! # Tapes with one root: agreement with the library, and the first comparison

`denotes_iff`, `earlier_eq`, `calm_iff`, `right_iff`: the notions of `RoadCrossRootPlainRoot` are `BOPath.Successor.Names`, `BOPath.earlier`, `Tame` and `Fit`, on valid tapes. From this
the parts 1 to 4 of that file, by the theorems of `BasesUnst`, `BasesUnstCone`, `BasesTame`, `BasesTameFive`, `BasesExact`, `WqoFit` and `WqoFive`. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot

open PlainMain hiding isName_iff
open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst
open BOPath.Notation (pathOf path_number number_path)
open BOPath.Above.Product (epsStep epsilon_jump)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
private abbrev num (xs : List ℕ) : ℕ := BOPath.Notation.number xs
private abbrev LValid := RawBLPWellFormed.Valid
private abbrev LNames (P : Tape) (xs : List ℕ) (a : O) := BOPath.Successor.Names P xs a
private abbrev LStable := LogicUnity.Lanes.AstraA2.Stable
private abbrev LReaches := RawLiteralReach.Reaches
variable {P Q R U : Tape} {xs ys zs : List ℕ} {a b x y : O} {i j k : ℕ}

/-! ## Agreement -/

/-- Valid tapes, and the empty list, which stands for a call that does not exist. -/
def Ok (P : Tape) : Prop := LValid P ∨ P = []
theorem nil_case : Raw.case ([] : Tape) = .del := by decide +kernel
theorem nil_rule : rule ([] : Tape) = 2 := by decide +kernel
theorem nil_call (i : ℕ) : call ([] : Tape) i = rawStep ([] : Tape) i := by
  unfold call rawStep
  rw [nil_rule,nil_case]
  rfl
theorem nil_step (h : rawStep ([] : Tape) i = some Q) : Q = [] := by
  simp [rawStep,nil_case] at h; exact h.2
theorem Ok.rule_num (h : Ok P) : rule P = number (Raw.case P) := by
  rcases h with v|rfl
  · exact rule_eq v
  · rw [nil_rule,nil_case]; rfl
theorem Ok.call_raw (h : Ok P) (i : ℕ) : call P i = rawStep P i := by
  rcases h with v|rfl
  · exact call_eq v i
  · exact nil_call i
theorem Ok.step (h : Ok P) (e : rawStep P i = some Q) : Ok Q := by
  rcases h with v|rfl
  · exact .inl (RawBLPWellFormed.raw_call_valid v e)
  · exact .inr (nil_step e)
theorem Ok.stay (h : Ok P) (i : ℕ) : Ok ((rawStep P i).getD P) := by
  cases e : rawStep P i with
  | none => exact h
  | some Q => exact h.step e
theorem Ok.child (h : Ok P) (i : ℕ) : Ok ((rawStep P i).getD []) := by
  cases e : rawStep P i with
  | none => exact .inr rfl
  | some Q => exact h.step e
theorem Ok.along : ∀ {xs : List ℕ} {P : Tape}, Ok P → walk rawStep P xs = some Q → Ok Q
  | [], _, h, e => by obtain rfl := Option.some.inj e; exact h
  | _::_, _, h, e => by obtain ⟨R,e,f⟩ := Option.bind_eq_some_iff.mp e; exact (h.step e).along f
theorem arrive_ok : ∀ (xs : List ℕ) {P : Tape}, Ok P → arrive P xs = walk rawStep P xs
  | [], _, _ => rfl
  | i::xs, P, v => by
    rw [arrive,walk,v.call_raw i]
    cases e : rawStep P i with
    | none => rfl
    | some Q => exact arrive_ok xs (v.step e)
theorem arrive_eq (xs : List ℕ) (v : LValid P) : arrive P xs = walk rawStep P xs := arrive_ok xs (.inl v)
theorem arrive_valid (v : LValid P) (e : arrive P xs = some Q) : LValid Q := reaches_valid v (walk_reaches ((arrive_eq xs v).symm.trans e))
theorem Ok.del_iff (v : Ok P) : rule P = 2 ↔ Raw.case P = .del := by rw [v.rule_num]; cases Raw.case P <;> simp [number]
theorem Ok.succ_iff (v : Ok P) : rule P = 3 ↔ Raw.case P = .successor := by rw [v.rule_num]; cases Raw.case P <;> simp [number]
theorem Ok.limit_iff (v : Ok P) : rule P = 4 ↔ Raw.case P = .limit := by rw [v.rule_num]; cases Raw.case P <;> simp [number]
theorem Ok.M_iff (v : Ok P) : rule P = 5 ↔ Raw.case P = .M := by rw [v.rule_num]; cases Raw.case P <;> simp [number]
theorem three_iff (v : LValid P) : rule P = 3 ↔ Raw.case P = .successor := Ok.succ_iff (.inl v)
theorem four_iff (v : LValid P) : rule P = 4 ↔ Raw.case P = .limit := Ok.limit_iff (.inl v)

/-- **The ordinals of addresses are those of the library.** -/
theorem denotes_iff (v : LValid P) : Denotes P xs a ↔ LNames P xs a := by
  unfold Denotes LNames BOPath.Successor.Names
  rw [arrive_eq xs v]
  refine exists_congr fun Q => and_congr_right fun e => ?_
  have w := reaches_valid v (walk_reaches e)
  rw [three_iff w,PlainMain.rank_iff w]
  refine and_congr_right fun c => ⟨fun r => ?_,fun r => .succ c r⟩
  obtain ⟨b,r,e⟩ := succ_rank c r
  rwa [Order.succ_injective e]

theorem goesOn_eq : ∀ (xs : List ℕ) {P : Tape}, Ok P → goesOn P xs = BOPath.drops P xs
  | [], _, _ => rfl
  | i::xs, P, v => by
    rw [goesOn,BOPath.drops,v.call_raw i]
    simp only [v.M_iff]
    split
    · cases e : rawStep P i with
      | none => rfl
      | some Q => exact goesOn_eq xs (v.step e)
    · rfl
theorem scan_eq : ∀ (k : ℕ) {P Q : Tape} (xs ys : List ℕ), Ok P → Ok Q → scan k P Q xs ys = BOPath.scan k P Q xs ys
  | 0, _, _, _, _, _, _ => rfl
  | k+1, P, Q, xs, ys, v, w => by
    rw [scan.eq_def,BOPath.scan.eq_def]
    dsimp only
    split
    · cases ys with
      | nil => rfl
      | cons j ys => dsimp only; rw [w.call_raw]; exact scan_eq k _ _ v (w.stay j)
    split
    · cases xs with
      | nil => rfl
      | cons i xs => dsimp only; rw [v.call_raw]; exact scan_eq k _ _ (v.stay i) w
    cases xs with
    | nil => rfl
    | cons i xs =>
      cases ys with
      | nil => exact goesOn_eq _ v
      | cons j ys => dsimp only; rw [v.call_raw,w.call_raw]; exact scan_eq k _ _ (v.stay i) (w.stay j)
theorem earlier_ok (v : Ok P) : earlier P xs ys = BOPath.earlier P xs ys := scan_eq _ _ _ v v
/-- **The comparison is the scan of the library.** -/
theorem earlier_eq (v : LValid P) : earlier P xs ys = BOPath.earlier P xs ys := earlier_ok (.inl v)
theorem calm_iff (v : LValid P) : Calm P ↔ Tame P := by
  constructor
  · intro h Q w c
    have q := reaches_valid v w
    exact (stable_iff (valid_iff.mpr q)).mp (h Q ((reached_iff (valid_iff.mpr v)).mpr w) ((four_iff q).mpr c))
  · intro h Q w c
    have w := (reached_iff (valid_iff.mpr v)).mp w
    have q := reaches_valid v w
    exact (stable_iff (valid_iff.mpr q)).mpr (h Q w ((four_iff q).mp c))
theorem ranked_iff (v : LValid P) : (∃ x, PlainRank P x) ↔ Ranked P := exists_congr fun _ => PlainMain.rank_iff v
/-- **"Right" is `Fit`**, for valid tapes that have a rank. -/
theorem right_iff (v : LValid P) (r : Ranked P) : Right P ↔ Fit P := by
  constructor
  · intro h
    refine ⟨r,fun {m n a b} s t => ?_⟩
    have := h _ _ a b ((denotes_iff v).mpr s) ((denotes_iff v).mpr t)
    rwa [earlier_eq v] at this
  · intro h xs ys a b s t
    have := h.lt (m:=num xs) (n:=num ys) (a:=a) (b:=b) (by rw [BOPath.Successor.names,path_number]; exact (denotes_iff v).mp s)
      (by rw [BOPath.Successor.names,path_number]; exact (denotes_iff v).mp t)
    rwa [BOPath.Successor.earlierAt,path_number,path_number,← earlier_eq v] at this

/-! ## 1. Addresses -/

theorem coverage : Coverage := fun P x v r => by
  have w := valid_iff.mp v
  refine ⟨fun xs y z h h' => ((denotes_iff w).mp h).unique ((denotes_iff w).mp h'),fun y => ?_⟩
  rw [← BOPath.Successor.coverage ((PlainMain.rank_iff w).mp r)]
  exact exists_congr fun _ => denotes_iff w

/-! ## 2. and 3. The comparison -/

theorem earlierProgram : EarlierProgram :=
  ⟨fun q => BOPath.earlier q.1 q.2.1 q.2.2,BOPath.Primitive.earlier_pr Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd),
    fun _ _ _ v => (earlier_eq (valid_iff.mp v)).symm⟩
theorem tried (v : LValid P) (r : HasRankRaw P x) (c : Calm P) : Tried P := .of v ⟨_,r⟩ ((calm_iff v).mp c)
theorem calmRight : CalmRight := fun P x v r c => by
  have w := valid_iff.mp v
  have r := (PlainMain.rank_iff w).mp r
  exact (right_iff w ⟨_,r⟩).mpr (tried w r c).fit
theorem calmTest : CalmTest :=
  ⟨⟨tameP,tameP_pr,fun _ v => (tameP_iff (valid_iff.mp v)).trans (calm_iff (valid_iff.mp v)).symm⟩,
    fun _ v s => (calm_iff (valid_iff.mp v)).mpr (stable_tame (valid_iff.mp v) ((stable_iff v).mp s))⟩
theorem calmFinite : CalmFinite := fun P v => by
  have w := valid_iff.mp v
  rw [calm_iff w,tame_iff w]
  have : {Q | Reached P Q ∧ ¬ Stable Q} = {R | LReaches P R ∧ ¬ LStable R} := by
    ext Q
    simp only [Set.mem_setOf_eq,reached_iff v]
    exact and_congr_right fun h => not_congr (stable_iff (valid_iff.mpr (reaches_valid w h)))
  rw [this]
theorem oneAddress : OneAddress := by
  refine ⟨fun q => BOPath.Successor.good q.1 (num q.2),BOPath.Successor.good_pr Primrec.fst (Primrec.encode.comp Primrec.snd),fun P x v r c => ?_⟩
  have w := valid_iff.mp v
  have r := (PlainMain.rank_iff w).mp r
  have t := tried w r c
  constructor
  · intro xs h
    obtain ⟨a,h,_⟩ := t.good_iff.mp h
    rw [BOPath.Successor.names,path_number] at h
    exact ⟨a,(denotes_iff w).mpr h⟩
  · intro y l
    obtain ⟨n,⟨g,h⟩,u⟩ := (t.exact r).mpr l
    refine ⟨pathOf n,⟨by dsimp only; rwa [show num (pathOf n) = n from number_path n],(denotes_iff w).mpr h⟩,fun xs h' => ?_⟩
    rw [← u (num xs) ⟨h'.1,by rw [BOPath.Successor.names,path_number]; exact (denotes_iff w).mp h'.2⟩,path_number]
theorem commonStart : CommonStart := fun P U x zs v r f s xs ys a b h h' => by
  have w := valid_iff.mp v
  rw [earlier_eq w]
  exact common_compare w ⟨_,(PlainMain.rank_iff w).mp r⟩ ((arrive_eq zs w).symm.trans f) ((stable_iff (valid_iff.mpr (arrive_valid w f))).mp s) ((denotes_iff w).mp h) ((denotes_iff w).mp h')
theorem chainRoots : ChainRoots := fun P h => by
  obtain ⟨n,h⟩ := h
  have r := (reached_iff (T_valid n)).mp h
  rw [T_eq] at r
  have p := (rootAt epsilon_jump n).1
  have q := p.reached r
  obtain ⟨x,hx⟩ := q.ranked
  have v := valid_iff.mpr q.valid
  have s := (stable_iff v).mpr q.stable
  have hx := (PlainMain.rank_iff q.valid).mpr hx
  exact ⟨v,s,⟨x,hx⟩,calmRight P x v hx (calmTest.2 P v s)⟩
theorem flat_eq (n : ℕ) : rootFlat n = flatS n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [flatS,← ih,rootFlat,rootFlat,List.range_succ,List.map_append,← List.append_assoc]; rfl
theorem not_calm (v : LValid P) (h : tameB P.length P = false) : ¬ Calm P := fun c =>
  Bool.eq_false_iff.mp h ((tameB_spec _ v (by omega)).mpr ((calm_iff v).mp c))
theorem notNeeded : NotNeeded := by
  constructor
  · obtain ⟨v,r,_,t,f⟩ := harmless
    exact ⟨valid_iff.mpr v,(PlainMain.rank_iff v).mpr r,not_calm v t,(right_iff v ⟨_,r⟩).mpr f⟩
  · intro n
    rw [flat_eq]
    have v := flatS_valid n
    have r := flatS_rank n
    exact ⟨valid_iff.mpr v,flatS_len n,(PlainMain.rank_iff v).mpr r,fun c => flatS_tame n ((calm_iff v).mp c),(right_iff v ⟨_,r⟩).mpr (flatS_fit n)⟩

/-! ## 4. Where it is wrong -/

theorem sixFails : SixFails := by
  have v := limR_valid
  have d {xs : List ℕ} {n : ℕ} (h : LNames limR xs ((n : ℕ) : O)) : Denotes rootSix xs n := (denotes_iff v).mpr h
  have a := d name_A
  have b := d name_B
  have c := d name_C
  norm_num at a b c
  refine ⟨valid_iff.mpr v,(PlainMain.rank_iff v).mpr limR_rank,fun h => limR_not_fit ((right_iff v ⟨_,limR_rank⟩).mp h),⟨_,_,c,a,?_⟩,_,_,a,b,?_⟩
  · exact (earlier_eq v).trans scan_misses.1
  · exact (earlier_eq v).trans scan_false_less.1
theorem fewRows : FewRows := fun P x v r l => by
  have w := valid_iff.mp v
  have r : Ranked P := ⟨_,(PlainMain.rank_iff w).mp r⟩
  exact (right_iff w r).mpr (four_fit w r l)
theorem fiveRows : FiveRows := ⟨valid_iff.mpr rootF_valid.1,valid_iff.mpr rootF_valid.2,fun P x v r l => by
  have w := valid_iff.mp v
  have r : Ranked P := ⟨_,(PlainMain.rank_iff w).mp r⟩
  exact (right_iff w r).trans (five_iff w r l)⟩
theorem failRows_eq : FailRows = failRows := by
  ext n
  refine exists_congr fun P => ⟨fun ⟨v,r,l,f⟩ => ?_,fun ⟨v,r,l,f⟩ => ?_⟩
  · have w := valid_iff.mp v
    have r := (ranked_iff w).mp r
    exact ⟨w,r,l,fun h => f ((right_iff w r).mpr h)⟩
  · exact ⟨valid_iff.mpr v,(ranked_iff v).mpr r,l,fun h => f ((right_iff v r).mp h)⟩
theorem leastFail : LeastFail := by
  rw [LeastFail,failRows_eq]
  exact ⟨six_or_five,least_five_iff.trans (or_congr (ranked_iff rootF_valid.1) (ranked_iff rootF_valid.2)).symm⟩
theorem examples : Examples := by
  obtain ⟨t,s,r⟩ := tried_unstable
  have v := t.valid
  refine ⟨valid_iff.mpr v,rfl,?_,(calm_iff v).mpr t.tame,fun h => s ((stable_iff (valid_iff.mpr v)).mp h)⟩
  have := (PlainMain.rank_iff v).mpr r
  norm_num at this
  exact this
theorem ifMeasure.{u} : IfMeasure.{u} := fun Ω _ _ U h1 h2 h3 => failRows_eq ▸ least_five_measure (Ω:=Ω) ⟨U,h1,h2,h3⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot

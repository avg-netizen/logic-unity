import LogicUnity.CrossRepo.RoadCrossRootOpsRunName
import LogicUnity.CrossRepo.RoadCrossRootLeafJoin
import LogicUnity.CrossRepo.RoadCrossRootFastLeafs

/-!
# CROSS-ROOT: calls, fundamental sequence and run of a tape, for the tape tool

* `inChain`: is the tape in the cone of a chain root? `inChain_iff`.
* `memberF k i P`: entry `i` of the sequence `seqT` of a tape, without a proof as an argument; `k` bounds the calls of rules 2 and 5. **`memberF_spec`**, `memberF_halts`; `member_sup`.
* `call_rank`, `calls_of_rank`: how the ranks of the calls and the rank of the tape are related. Both have the hypothesis that the tape has a rank; it is open whether every valid tape has one.
* `runL L P k`: the length of the run from the counter `k`, every step counted, up to `L` steps. **`runL_some`, `runL_none`**: both answers are exact, on every tape. `runL_steps`: on a ranked tape
  it is `stepsK 1 1`. A run of `j` steps starts from at most `j+2` rows (`run_len`), so a call with more rows than that is not written out.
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
namespace Tool
variable {P Q N : Pat} {x y : O} {i j k n m b cap a L : ℕ}

/-! ## The chain cones -/

/-- In the cone of a chain root? -/
def inChain (P : Pat) : Bool := (endF (tapeFuel P.length) P).isSome
theorem inChain_iff : inChain P = true ↔ ∃ n, Reaches (family epsStep n) P := by rw [inChain,endF_eq]; exact pathK

/-! ## One call -/

/-- **The rank of a call**: the same under rules 2 and 5, one less under rule 3, at most that of the tape under rule 4. -/
theorem call_rank (r : HasRankRaw P x) (e : rawStep P i = some Q) (s : HasRankRaw Q y) :
    (Raw.case P = .del ∨ Raw.case P = .M → y = x) ∧ (Raw.case P = .successor → x = y+1) ∧ (Raw.case P = .limit → y ≤ x) := by
  cases r with
  | zero c => simp [rawStep,c] at e
  | del c h =>
    have : i = 0 ∧ P.dropLast = Q := by simpa [rawStep,c] using e
    obtain ⟨_,rfl⟩ := this
    exact ⟨fun _ => hasRankRaw_unique s h,by simp [c],by simp [c]⟩
  | succ c h =>
    have : i = 0 ∧ P.dropLast = Q := by simpa [rawStep,c] using e
    obtain ⟨_,rfl⟩ := this
    exact ⟨by simp [c],fun _ => by rw [hasRankRaw_unique s h],by simp [c]⟩
  | trans c w h =>
    have : i = 0 ∧ M P = some Q := by simpa [rawStep,c] using e
    obtain rfl := Option.some.inj (w.symm.trans this.2)
    exact ⟨fun _ => hasRankRaw_unique s h,by simp [c],by simp [c]⟩
  | lim f q c w h =>
    simp only [rawStep,c] at e
    obtain rfl := Option.some.inj ((w i).symm.trans e)
    exact ⟨by simp [c],by simp [c],fun _ => hasRankRaw_unique s (h i) ▸ Ordinal.le_iSup f i⟩

/-- **What the rule says about the rank `x` of a tape**: 0 without a call; every call has a rank; under rule 4 the calls exist for all numbers, and `x` is the supremum of their ranks. -/
def CallsOf (P : Pat) (x : O) : Prop := (Raw.case P = .zero → x = 0) ∧ (∀ i Q, rawStep P i = some Q → Ranked Q) ∧
  (Raw.case P = .limit → ∃ (q : ℕ → Pat) (f : ℕ → O), (∀ i, rawStep P i = some (q i) ∧ HasRankRaw (q i) (f i)) ∧ x = ⨆ i, f i)

theorem calls_of_rank (r : HasRankRaw P x) : CallsOf P x := by
  refine ⟨fun c => hasRankRaw_unique r (.zero c),fun i Q e => ranked_call ⟨x,r⟩ e,fun c => ?_⟩
  cases r with
  | lim f q c' w h => exact ⟨q,f,fun i => ⟨by simp only [rawStep,c']; exact w i,h i⟩,rfl⟩
  | zero d => rw [d] at c; cases c
  | del d _ => rw [d] at c; cases c
  | succ d _ => rw [d] at c; cases c
  | trans d _ _ => rw [d] at c; cases c

/-! ## The sequence -/

/-- The first tape on which rule 1, 3 or 4 applies, after at most `k` calls of rules 2 and 5. -/
def stopF : ℕ → Pat → Option Pat
  | 0, _ => none
  | k+1, P => match Raw.case P with
    | .del => stopF k P.dropLast
    | .M => stopF k ((M P).getD P)
    | _ => some P

theorem stopF_tie : ∀ {k : ℕ} {P : Pat}, stopF k P = some N → ∃ j, tie j P = N ∧ Raw.case N ≠ .M ∧ Raw.case N ≠ .del
  | 0, _, h => by cases h
  | k+1, P, h => by
    unfold stopF at h
    cases c : Raw.case P <;> simp only [c] at h
    case del =>
      obtain ⟨j,e,q⟩ := stopF_tie h
      exact ⟨j+1,by rw [tie,show tie1 P = P.dropLast by simp only [tie1,c]]; exact e,q⟩
    case M =>
      obtain ⟨j,e,q⟩ := stopF_tie h
      exact ⟨j+1,by rw [tie,show tie1 P = (M P).getD P by simp only [tie1,c]]; exact e,q⟩
    all_goals
      obtain rfl := Option.some.inj h
      exact ⟨0,rfl,by rw [c]; decide,by rw [c]; decide⟩

/-- **It is `stopT`.** -/
theorem stopF_eq (h : stopF k P = some N) (r : Ranked P) : stopT P r = N := by
  obtain ⟨j,e,c⟩ := stopF_tie h
  rw [← e] at c
  obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le (Nat.find_min' (stop_ex r) c)
  rw [← e,f,tie_add,tie_still (Nat.find_spec (stop_ex r))]; rfl

theorem stopF_hits (r : HasRankRaw P x) : ∃ n, ∀ k, n ≤ k → (stopF k P).isSome = true := by
  have one : ∀ {P : Pat}, Raw.case P ≠ .M → Raw.case P ≠ .del → ∃ n, ∀ k, n ≤ k → (stopF k P).isSome = true := fun {P} a b => ⟨1,fun k l => by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' l
    unfold stopF
    cases c : Raw.case P <;> first | exact absurd c a | exact absurd c b | rfl⟩
  induction r with
  | zero c => exact one (by rw [c]; decide) (by rw [c]; decide)
  | succ c _ _ => exact one (by rw [c]; decide) (by rw [c]; decide)
  | lim f q c _ _ _ => exact one (by rw [c]; decide) (by rw [c]; decide)
  | del c _ ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+1,fun k l => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le l)
    unfold stopF; simp only [c]; exact h k (by omega)
  | trans c e _ ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+1,fun k l => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le l)
    unfold stopF; simp only [c,e,Option.getD_some]; exact h k (by omega)

/-- Entry `i` of the sequence, with the rule that applies to the tape from which it is called. -/
def memberF (k i : ℕ) (P : Pat) : Option (Raw.Case × Pat) := (stopF k P).map fun N => (Raw.case N,callR N i)

/-- What is true of entry `i`, when the rule `c` applies after the calls of rules 2 and 5 and the entry is `Q`. -/
def Member (i : ℕ) (P : Pat) (c : Raw.Case) (Q : Pat) : Prop := ∀ (x : O) (r : HasRankRaw P x),
  seqT P ⟨x,r⟩ i = Q ∧
  ((c = .zero ∧ x = 0) ∨ (c = .successor ∧ ∃ y, HasRankRaw Q y ∧ x = y+1) ∨ (c = .limit ∧ ∃ y, HasRankRaw Q y ∧ y ≤ x)) ∧
  (Root P → c = .limit → Order.IsSuccLimit x ∧ HasRankRaw Q (coneSeq P x i)) ∧
  ∀ u : CNam, (∃ m, Reaches (family epsStep m) P) → u.ord = x → u ≠ 0 → HasRankRaw Q (CNam.fs u i).ord

/-- **The entries of the sequence.** -/
theorem memberF_spec {c : Raw.Case} (h : memberF k i P = some (c,Q)) : Member i P c Q := by
  obtain ⟨N,hN,e⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  intro x r
  have st := stopF_eq hN ⟨x,r⟩
  obtain ⟨⟨a,b⟩,g,q⟩ := stopT_spec ⟨x,r⟩ r
  have sq : seqT P ⟨x,r⟩ i = callR N i := by rw [seqT,st]
  rw [st] at a b g q
  refine ⟨sq,?_,fun h c => ?_,fun u w e z => ?_⟩
  · cases q with
    | zero c => exact .inl ⟨c,rfl⟩
    | del c _ => exact absurd c b
    | trans c _ _ => exact absurd c a
    | succ c s => exact .inr (.inl ⟨c,_,by rw [callR_succ c]; exact s,rfl⟩)
    | lim f p c e s => exact .inr (.inr ⟨c,_,by rw [callR_lim c (by simp only [rawStep,c]; exact e i)]; exact s i,Ordinal.le_iSup f i⟩)
  · have l := limit_rank (h.reached g) c q
    exact ⟨l,sq ▸ (seqT_limit h (.refl _) r l i).2⟩
  · subst e
    exact sq ▸ CNam.seqT_fs w r z i

theorem memberF_halts (r : Ranked P) : ∃ n, ∀ k, n ≤ k → ∀ i, (memberF k i P).isSome = true := by
  obtain ⟨x,r⟩ := r
  obtain ⟨n,h⟩ := stopF_hits r
  exact ⟨n,fun k l i => by rw [memberF,Option.isSome_map]; exact h k l⟩

/-- **The ranks of the entries come above every ordinal below the rank**, for every ranked tape on which rule 4 applies in the end. -/
theorem member_sup (r : HasRankRaw P x) (c : Raw.case (stopT P ⟨x,r⟩) = .limit) (l : y < x) :
    ∃ n a, HasRankRaw (seqT P ⟨x,r⟩ n) a ∧ y < a := by
  obtain ⟨n,A,a,e,ra,g⟩ := calls_sup c (stopT_spec ⟨x,r⟩ r).2.2 l
  exact ⟨n,a,by rw [seqT,callR_lim c e]; exact ra,g⟩

/-! ## A step takes away at most one row -/

theorem optMap_len {α β : Type} {f : α → Option β} : ∀ {l : List α} {m : List β}, optMap f l = some m → m.length = l.length
  | [], _, h => by cases h; rfl
  | x::xs, m, h => by
    unfold optMap at h
    split at h
    next y ys _ e => cases h; simp [optMap_len e]
    next => cases h

theorem copied_len (h : copied P = some Q) : P.length ≤ Q.length+1 := by
  unfold copied at h
  split_ifs at h
  split at h
  · cases h
  unfold copiedWith at h
  split_ifs at h
  obtain ⟨m,_,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [List.length_append,List.length_dropLast]; omega

theorem comp_len (P : Pat) (i : ℕ) (T : List ℕ) : P.length ≤ (comp P i T).length := by
  unfold comp
  dsimp only
  split_ifs
  · exact le_rfl
  split
  · exact le_rfl
  next s l e =>
    have := (List.getElem?_eq_some_iff.mp e).choose
    simp only [List.length_append,List.length_take,List.length_map,List.length_range,List.length_cons,List.length_nil,List.length_drop]; omega

theorem fullcomp_len (P : Pat) (i : ℕ) : P.length ≤ (fullcomp P i).length := by
  unfold fullcomp
  split
  · exact le_rfl
  · exact comp_len _ _ _

theorem M_len (h : M P = some Q) : P.length ≤ Q.length+1 := by
  obtain ⟨q,e,rfl⟩ := Option.map_eq_some_iff.mp h
  have fold : ∀ (l : List ℕ) (q : Pat), q.length ≤ (l.foldl (fun acc k => fullcomp acc (k+1)) q).length := by
    intro l
    induction l with
    | nil => exact fun q => le_rfl
    | cons k l ih => exact fun q => (fullcomp_len q (k+1)).trans (ih _)
  have := copied_len e
  have := fold ((List.range q.length).reverse.filter (fun k => suitable (q.getD k ([], 0)).1)) q
  omega

theorem Estep_len (h : Estep a P = some Q) : P.length ≤ Q.length := by
  have := copied_len h
  rw [List.length_append,List.length_singleton] at this; omega

theorem Eiter_len : ∀ {m : ℕ} {P : Pat}, Eiter a m P = some Q → P.length ≤ Q.length
  | 0, P, h => by cases h; exact le_rfl
  | m+1, P, h => by
    obtain ⟨R,e,h⟩ := Option.bind_eq_some_iff.mp h
    exact (Estep_len e).trans (Eiter_len h)

/-- Once undefined, undefined for all larger numbers. -/
theorem Eiter_none : ∀ {m : ℕ} {P : Pat}, Eiter a m P = none → Eiter a (m+1) P = none
  | 0, P, h => by cases h
  | m+1, P, h => by
    rw [Eiter] at h ⊢
    cases e : Estep a P with
    | none => rfl
    | some R => rw [e] at h; exact Eiter_none (m:=m) h

theorem E_none (h : E P m = none) (l : m ≤ n) : E P n = none := by
  induction l with
  | refl => exact h
  | step _ ih =>
    unfold E at ih ⊢
    split at ih
    next => rfl
    next => exact Eiter_none ih

/-- **A step takes away at most one row.** -/
theorem rstep_len (t d : ℕ) (P : Pat) (k : ℕ) : P.length ≤ (rstep t d (P,k)).1.length+1 := by
  have dl : P.length ≤ P.dropLast.length+1 := by rw [List.length_dropLast]; omega
  unfold rstep
  dsimp only
  cases c : Raw.case P <;> dsimp only
  · omega
  · exact dl
  · exact dl
  · cases e : rawStep P k with
    | none => rw [Option.getD_none]; omega
    | some Q =>
      rw [Option.getD_some]
      simp only [rawStep,c] at e
      unfold E at e
      split at e
      · cases e
      · exact dl.trans (Nat.succ_le_succ (Eiter_len e))
  · cases e : M P with
    | none => rw [Option.getD_none]; omega
    | some Q => exact M_len e

/-- **A run of `j` steps starts from at most `j+2` rows.** -/
theorem run_len {t d : ℕ} : ∀ {j : ℕ} {P : Pat} {k : ℕ}, Raw.case ((rstep t d)^[j] (P,k)).1 = .zero → P.length ≤ j+2
  | 0, P, k, h => (two_rows h).le
  | j+1, P, k, h => by
    rw [Function.iterate_succ_apply] at h
    have := run_len (P:=(rstep t d (P,k)).1) (k:=(rstep t d (P,k)).2) h
    have := rstep_len t d P k
    omega

/-! ## The length of a run -/

/-- `Eiter`, given up as soon as there are more than `cap` rows. -/
def growE (a cap : ℕ) : ℕ → Pat → Option (Option Pat)
  | 0, q => if q.length ≤ cap then some (some q) else none
  | m+1, q => if q.length ≤ cap then match Estep a q with
      | none => some none
      | some q' => growE a cap m q'
    else none

theorem growE_some : ∀ {m : ℕ} {P : Pat} {r : Option Pat}, growE a cap m P = some r → Eiter a m P = r
  | 0, P, r, h => by rw [growE] at h; split_ifs at h; exact Option.some.inj h
  | m+1, P, r, h => by
    rw [growE] at h
    split_ifs at h
    rw [Eiter]
    split at h
    next e => rw [e]; exact Option.some.inj h
    next e => rw [e]; exact growE_some h

theorem growE_none : ∀ {m : ℕ} {P : Pat}, growE a cap m P = none → Eiter a m P = some Q → cap < Q.length
  | 0, P, h, e => by cases e; rw [growE] at h; split_ifs at h with l; exact not_le.mp l
  | m+1, P, h, e => by
    rw [growE] at h
    split_ifs at h with l
    · obtain ⟨R,e',f⟩ := Option.bind_eq_some_iff.mp e
      rw [e'] at h
      exact growE_none h f
    · exact (not_le.mp l).trans_le (Eiter_len e)

/-- The next tape, or nothing if it has more than `cap` rows. -/
def nextB (cap : ℕ) (P : Pat) (k : ℕ) : Option Pat := match Raw.case P with
  | .limit => match P.getLast? with
    | none => some P
    | some (t,_) => (growE (fromEnd t 3) cap (k+1) P.dropLast).map (·.getD P)
  | _ => some (rstep 1 1 (P,k)).1

theorem step_two (c : Raw.case P ≠ .zero) (k : ℕ) : (rstep 1 1 (P,k)).2 = k+1 := by
  unfold rstep; cases e : Raw.case P <;> first | exact absurd e c | rfl

theorem nextB_some (c : Raw.case P ≠ .zero) (h : nextB cap P k = some Q) : rstep 1 1 (P,k) = (Q,k+1) := by
  refine Prod.ext ?_ (step_two c k)
  unfold nextB at h
  split at h
  next l =>
    change (rstep 1 1 (P,k)).1 = Q
    simp only [rstep,l,rawStep,E]
    split at h
    next e => rw [e]; exact Option.some.inj h
    next e =>
      rw [e]
      obtain ⟨r,g,rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [growE_some g]
  next => exact Option.some.inj h

/-- If the next tape is not written out, it is too long, or the tape stays as it is for ever. -/
theorem nextB_none (h : nextB cap P k = none) : cap < (rstep 1 1 (P,k)).1.length ∨ ∀ m, k ≤ m → rstep 1 1 (P,m) = (P,m+1) := by
  unfold nextB at h
  split at h
  swap
  · cases h
  next l =>
  split at h
  · cases h
  next t s e =>
  have g := Option.map_eq_none_iff.mp h
  cases f : E P (k+1) with
  | none => exact .inr fun m w => by simp only [rstep,l,rawStep,E_none f (Nat.succ_le_succ w),Option.getD_none]
  | some Q =>
    refine .inl ?_
    simp only [rstep,l,rawStep,f,Option.getD_some]
    unfold E at f
    rw [e] at f
    exact growE_none g f

/-- The run from the counter `k`, with at most `b` more steps, after `j` steps. -/
def runB : ℕ → Pat → ℕ → ℕ → Option ℕ
  | 0, P, _, j => if Raw.case P = .zero then some j else none
  | b+1, P, k, j => if Raw.case P = .zero then some j else if b+3 < P.length then none else match nextB (b+2) P k with
    | none => none
    | some Q => runB b Q (k+1) (j+1)

/-- **The number of steps of the run from the counter `k`**, or nothing if there are more than `L`. -/
def runL (L : ℕ) (P : Pat) (k : ℕ) : Option ℕ := runB L P k 0

/-- The run stops after exactly `j` steps. -/
def Stops (P : Pat) (k j : ℕ) : Prop := Raw.case ((rstep 1 1)^[j] (P,k)).1 = .zero ∧ ∀ i < j, Raw.case ((rstep 1 1)^[i] (P,k)).1 ≠ .zero

theorem runB_some : ∀ {b : ℕ} {P : Pat} {k j n : ℕ}, runB b P k j = some n → ∃ i, n = j+i ∧ i ≤ b ∧ Stops P k i
  | 0, P, k, j, n, h => by
    rw [runB] at h
    split_ifs at h with c
    exact ⟨0,(Option.some.inj h).symm,le_rfl,c,fun i l => absurd l (Nat.not_lt_zero i)⟩
  | b+1, P, k, j, n, h => by
    rw [runB] at h
    split_ifs at h with c
    · exact ⟨0,(Option.some.inj h).symm,Nat.zero_le _,c,fun i l => absurd l (Nat.not_lt_zero i)⟩
    split at h
    · cases h
    next Q e =>
    obtain ⟨i,rfl,l,z,w⟩ := runB_some h
    have s := nextB_some c e
    refine ⟨i+1,by omega,by omega,by rwa [Function.iterate_succ_apply,s],fun m lt => ?_⟩
    cases m with
    | zero => exact c
    | succ m => rw [Function.iterate_succ_apply,s]; exact w m (by omega)

theorem runB_none : ∀ {b : ℕ} {P : Pat} {k j : ℕ}, runB b P k j = none → ∀ i ≤ b, Raw.case ((rstep 1 1)^[i] (P,k)).1 ≠ .zero
  | 0, P, k, j, h, i, l => by
    rw [runB] at h
    split_ifs at h with c
    obtain rfl := Nat.le_zero.mp l
    exact c
  | b+1, P, k, j, h, i, l => by
    rw [runB] at h
    split_ifs at h with c g
    · intro z; have := run_len z; omega
    cases i with
    | zero => exact c
    | succ i =>
      rw [Function.iterate_succ_apply]
      split at h
      next e =>
        rcases nextB_none e with g|g
        · intro z
          have := run_len (P:=(rstep 1 1 (P,k)).1) (k:=(rstep 1 1 (P,k)).2) z
          omega
        · have still : ∀ i m, k ≤ m → ((rstep 1 1)^[i] (P,m)).1 = P := by
            intro i
            induction i with
            | zero => exact fun _ _ => rfl
            | succ i ih => exact fun m w => by rw [Function.iterate_succ_apply,g m w]; exact ih _ (by omega)
          rw [g k le_rfl,still i (k+1) (by omega)]; exact c
      next Q e => rw [nextB_some c e]; exact runB_none h i (by omega)

/-- **A number: the run stops after exactly so many steps.** -/
theorem runL_some (h : runL L P k = some j) : j ≤ L ∧ Stops P k j := by
  obtain ⟨i,e,l,s⟩ := runB_some h
  obtain rfl : j = i := by omega
  exact ⟨l,s⟩

/-- **No number: the run has not stopped after `L` steps.** -/
theorem runL_none (h : runL L P k = none) : ∀ i ≤ L, Raw.case ((rstep 1 1)^[i] (P,k)).1 ≠ .zero := runB_none h

/-- **The counter at the end**, on every tape on which the run stops. -/
theorem Stops.counter (h : Stops P k j) : ((rstep 1 1)^[j] (P,k)).2 = k+j := by
  have go : ∀ i, i ≤ j → ((rstep 1 1)^[i] (P,k)).2 = k+i := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro l
      rw [Function.iterate_succ_apply']
      have e := step_two (P:=((rstep 1 1)^[i] (P,k)).1) (h.2 i (by omega)) ((rstep 1 1)^[i] (P,k)).2
      rw [show rstep 1 1 ((rstep 1 1)^[i] (P,k)) = rstep 1 1 (((rstep 1 1)^[i] (P,k)).1,((rstep 1 1)^[i] (P,k)).2) from rfl,e,ih (by omega)]; omega
  exact go j le_rfl

theorem Stops.steps (h : Stops P k j) (r : Ranked P) : stepsK 1 1 P r k = j := (Nat.find_eq_iff _).mpr ⟨h.1,fun i l => h.2 i l⟩

/-- **On a ranked tape**: the number of steps `stepsK 1 1`, and the counter ends at `k+j`. -/
theorem runL_steps (h : runL L P k = some j) (r : Ranked P) : stepsK 1 1 P r k = j ∧ runK 1 1 P r k = k+j := by
  have := (runL_some h).2.steps r
  exact ⟨this,by rw [run_full,this]⟩

theorem runL_more (h : runL L P k = none) (r : Ranked P) : L < stepsK 1 1 P r k := by
  by_contra l
  exact runL_none h _ (not_lt.mp l) (Nat.find_spec (halts_ranked r 1 1 k))

/-- **For a tape of a chain cone with the rank `u` there are at least `hardy u k - k` steps.** -/
theorem runL_hardy {u : CNam} (h : runL L P k = some j) (w : ∃ m, Reaches (family epsStep m) P) (r : HasRankRaw P u.ord) : CNam.hardy u k ≤ k+j := by
  rw [← (runL_steps h ⟨_,r⟩).1]; exact CNam.steps_name w r k

end Tool
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

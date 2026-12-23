import LogicUnity.CrossRepo.RoadCrossRootOpsFundEx

/-!
# CROSS-ROOT: how long a tape runs

`rstep t d` is one step on a tape with a counter `k`: rule 1 (two rows) stops; rule 3 raises `k` by 1; rule 4 takes call `k` and raises `k` by `d`; rules 2 and 5 raise `k` by `t`.

* **`run_ends`**: every ranked tape gets to two rows, from every counter. `stepsK`: the number of steps, `runK`: the counter at the end, both programs. `run_base`: a valid tape ends at `base`. `run_full`: for `t = d = 1` the counter counts the steps.
* **`run_sum`**: `run (U+D) = run U ∘ run D` for the literal isolated sum, for all `t`, `d`, without a condition on absorption. **`run_pointer`**: the ω-pointer of `D` runs `D` `2^(k+1)` times, from `k+d`.
* `small_ranks`; exact runs for all `k`, `t`, `d` at rank 1, 2, ω, ω+1, ω·2, ω²: `run_stem`, `run_two`, `run_tapW`, `run_tapW1`, `run_tapWW`, `run_tapW2`. **`steps_small`**: from `k = 0` these take 1, 2, 3, 6, 20 and 135 steps.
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
open Function (iterate_succ_apply iterate_succ_apply')
open RawFrozenSuffixCopy RawIsolatedProduct
variable {A B D N P Q U : Pat} {x y a b : O} {t d i j k m n : ℕ}

/-! ## The machine -/

/-- **One step of the run** on a tape with a counter `k`. Rule 1 (two rows): stop. Rules 2 and 5: the only call, `k+t`. Rule 3: the only call, `k+1`. Rule 4: call `k`, `k+d`. -/
def rstep (t d : ℕ) (s : Pat × ℕ) : Pat × ℕ := match Raw.case s.1 with
  | .zero => s
  | .del => (s.1.dropLast,s.2+t)
  | .M => ((M s.1).getD s.1,s.2+t)
  | .successor => (s.1.dropLast,s.2+1)
  | .limit => ((rawStep s.1 s.2).getD s.1,s.2+d)

theorem rstep_del (c : Raw.case P = .del) (k : ℕ) : rstep t d (P,k) = (P.dropLast,k+t) := by simp only [rstep,c]
theorem rstep_succ (c : Raw.case P = .successor) (k : ℕ) : rstep t d (P,k) = (P.dropLast,k+1) := by simp only [rstep,c]
theorem rstep_M (c : Raw.case P = .M) (e : M P = some Q) (k : ℕ) : rstep t d (P,k) = (Q,k+t) := by simp only [rstep,c,e,Option.getD_some]
theorem rstep_lim (c : Raw.case P = .limit) (e : rawStep P k = some Q) : rstep t d (P,k) = (Q,k+d) := by simp only [rstep,c,e,Option.getD_some]

/-- **Every ranked tape runs down to two rows**, from every counter. -/
theorem run_ends (r : HasRankRaw P x) (t d : ℕ) : ∀ k, ∃ j, Raw.case ((rstep t d)^[j] (P,k)).1 = .zero := by
  have go : ∀ {P Q : Pat} {k m : ℕ}, rstep t d (P,k) = (Q,m) → (∃ j, Raw.case ((rstep t d)^[j] (Q,m)).1 = .zero) →
      ∃ j, Raw.case ((rstep t d)^[j] (P,k)).1 = .zero := fun e ⟨j,h⟩ => ⟨j+1,by rwa [iterate_succ_apply,e]⟩
  induction r with
  | zero c => exact fun k => ⟨0,c⟩
  | del c _ ih => exact fun k => go (rstep_del c k) (ih _)
  | succ c _ ih => exact fun k => go (rstep_succ c k) (ih _)
  | trans c e _ ih => exact fun k => go (rstep_M c e k) (ih _)
  | lim f q c e _ ih => exact fun k => go (rstep_lim c (by simp only [rawStep,c]; exact e k)) (ih k _)

theorem halts_ranked (r : Ranked P) (t d k : ℕ) : ∃ j, Raw.case ((rstep t d)^[j] (P,k)).1 = .zero := r.elim fun _ r => run_ends r t d k

/-- The number of steps of the run. -/
def stepsK (t d : ℕ) (P : Pat) (r : Ranked P) (k : ℕ) : ℕ := Nat.find (halts_ranked r t d k)
/-- **The counter at the end of the run.** -/
def runK (t d : ℕ) (P : Pat) (r : Ranked P) (k : ℕ) : ℕ := ((rstep t d)^[stepsK t d P r k] (P,k)).2

theorem run_zero (r : Ranked P) (c : Raw.case P = .zero) (k : ℕ) : stepsK t d P r k = 0 ∧ runK t d P r k = k := by
  have : stepsK t d P r k = 0 := (Nat.find_eq_zero _).mpr c
  exact ⟨this,by rw [runK,this]; rfl⟩

theorem run_next (r : Ranked P) (q : Ranked Q) (c : Raw.case P ≠ .zero) (e : rstep t d (P,k) = (Q,m)) :
    stepsK t d P r k = stepsK t d Q q m + 1 ∧ runK t d P r k = runK t d Q q m := by
  have : stepsK t d P r k = stepsK t d Q q m + 1 := by
    refine (Nat.find_eq_iff _).mpr ⟨?_,fun j l => ?_⟩
    · rw [iterate_succ_apply,e]; exact Nat.find_spec (halts_ranked q t d m)
    · cases j with
      | zero => exact c
      | succ j => rw [iterate_succ_apply,e]; exact Nat.find_min (halts_ranked q t d m) (by unfold stepsK at l; omega)
  exact ⟨this,by rw [runK,this,iterate_succ_apply,e]; rfl⟩

theorem two_rows (c : Raw.case P = .zero) : P.length = 2 := by
  by_contra ne
  simp only [Raw.case,if_neg ne] at c
  split at c
  · contradiction
  unfold Raw.kind at c
  rw [if_neg ne] at c
  split at c
  · contradiction
  · split at c <;> try contradiction
    split at c <;> contradiction

/-- At the end the tape has two rows; for a valid tape it is `base`. -/
theorem run_base (r : Ranked P) (v : Valid P) (k : ℕ) : ((rstep t d)^[stepsK t d P r k] (P,k)).1 = base := by
  have c : Raw.case ((rstep t d)^[stepsK t d P r k] (P,k)).1 = .zero := Nat.find_spec (halts_ranked r t d k)
  have w : ∀ (j : ℕ) (P : Pat) (k : ℕ), Valid P → Valid ((rstep t d)^[j] (P,k)).1 := by
    intro j
    induction j with
    | zero => intro P k v; exact v
    | succ j ih =>
      intro P k v
      rw [iterate_succ_apply]
      suffices h : Valid (rstep t d (P,k)).1 from ih _ _ h
      have call : ∀ {Q : Pat} {i : ℕ}, rawStep P i = some Q → Valid Q := raw_call_valid v
      unfold rstep
      cases c : Raw.case P with
      | zero => exact v
      | del => exact call (i:=0) (by simp [rawStep,c])
      | successor => exact call (i:=0) (by simp [rawStep,c])
      | M =>
        cases e : M P with
        | none => exact v
        | some Q => exact call (i:=0) (by simp [rawStep,c,e])
      | limit =>
        cases e : rawStep P k with
        | none => exact v
        | some Q => exact call e
  have v' := w (stepsK t d P r k) P k v
  exact (v'.starts.eq_of_length (by rw [two_rows c]; rfl)).symm

/-- The rank below a call. -/
theorem ranked_call (r : Ranked P) (e : rawStep P i = some Q) : Ranked Q := ranked_on_call ⟨i,e⟩ r

/-- **If every step raises the counter, the counter counts the steps.** -/
theorem run_full (r : Ranked P) (k : ℕ) : runK 1 1 P r k = k + stepsK 1 1 P r k := by
  obtain ⟨x,h⟩ := r
  induction h generalizing k with
  | zero c => rw [(run_zero _ c k).1,(run_zero _ c k).2]; rfl
  | del c h ih => obtain ⟨a,b⟩ := run_next ⟨_,.del c h⟩ ⟨_,h⟩ (by rw [c]; decide) (rstep_del (t:=1) (d:=1) c k); rw [a,b,ih]; omega
  | succ c h ih => obtain ⟨a,b⟩ := run_next ⟨_,.succ c h⟩ ⟨_,h⟩ (by rw [c]; decide) (rstep_succ (t:=1) (d:=1) c k); rw [a,b,ih]; omega
  | trans c e h ih => obtain ⟨a,b⟩ := run_next ⟨_,.trans c e h⟩ ⟨_,h⟩ (by rw [c]; decide) (rstep_M (t:=1) (d:=1) c e k); rw [a,b,ih]; omega
  | lim f q c e h ih =>
    obtain ⟨a,b⟩ := run_next ⟨_,.lim f q c e h⟩ ⟨_,h k⟩ (by rw [c]; decide) (rstep_lim (t:=1) (d:=1) c (by simp only [rawStep,c]; exact e k))
    rw [a,b,ih]; omega

/-! ## Literal sums and ω-pointers -/

/-- **An isolated sum first runs its second summand, then its first**, for every way of counting and without a condition on absorption. -/
theorem run_sum (u : Valid U) (s : Stable U) (ru : Ranked U) (v : Valid (base++D)) (iso : Isolated D) (rd : Ranked (base++D))
    (r : Ranked (inflate U D)) (k : ℕ) : runK t d (inflate U D) r k = runK t d U ru (runK t d (base++D) rd k) := by
  have key : ∀ {P : Pat} {x : O}, HasRankRaw P x → ∀ (D : Pat) (e : P = base++D) (_ : Valid P) (_ : Isolated D) (rd : Ranked (base++D))
      (r : Ranked (inflate U D)) (k : ℕ), runK t d (inflate U D) r k = runK t d U ru (runK t d (base++D) rd k) := by
    intro P x h
    -- one step on both sides
    have go : ∀ {D : Pat} {Q : Pat} {k i m : ℕ} (v : Valid (base++D)) (iso : Isolated D) (rd : Ranked (base++D)) (r : Ranked (inflate U D)),
        Raw.case (base++D) ≠ .zero → rawStep (base++D) i = some Q → (∀ W : Pat, Raw.case W = Raw.case (base++D) → ∀ Z, rawStep W i = some Z → rstep t d (W,k) = (Z,m)) →
        (∀ (Z : Pat) (_ : Q = base++Z) (_ : Isolated Z) (rd : Ranked (base++Z)) (r : Ranked (inflate U Z)), runK t d (inflate U Z) r m = runK t d U ru (runK t d (base++Z) rd m)) →
        runK t d (inflate U D) r k = runK t d U ru (runK t d (base++D) rd k) := by
      intro D Q k i m v iso rd r c e w ih
      have ne : D ≠ [] := by rintro rfl; exact c (by decide)
      obtain ⟨Z,rfl,ez,iz⟩ := lift_call u s v iso e
      have cs := same_case_above u v iso ne
      have r1 := ranked_call rd e
      have r2 := ranked_call r ez
      rw [(run_next r r2 (by rw [cs]; exact c) (w _ cs _ ez)).2,(run_next rd r1 c (w _ rfl _ e)).2]
      exact ih Z rfl iz r1 r2
    induction h with
    | @zero P c =>
      rintro D rfl _ _ rd r k
      have l := two_rows c
      obtain rfl : D = [] := List.length_eq_zero_iff.mp (by rw [List.length_append,show base.length = 2 from rfl] at l; omega)
      rw [(run_zero rd c k).2]
      congr 1
      simp [inflate,Lift]
    | @del P _ c h ih =>
      rintro D rfl v iso rd r k
      refine go (i:=0) (m:=k+t) v iso rd r (by rw [c]; decide) (by simp only [rawStep,c]; rfl) (fun W cw Z e => ?_) fun Z eq iz rd r => ih Z eq (raw_call_valid v (i:=0) (by simp only [rawStep,c]; rfl)) iz rd r _
      rw [c] at cw; simp [rawStep,cw] at e; rw [rstep_del cw,e]
    | @succ P _ c h ih =>
      rintro D rfl v iso rd r k
      refine go (i:=0) (m:=k+1) v iso rd r (by rw [c]; decide) (by simp only [rawStep,c]; rfl) (fun W cw Z e => ?_) fun Z eq iz rd r => ih Z eq (raw_call_valid v (i:=0) (by simp only [rawStep,c]; rfl)) iz rd r _
      rw [c] at cw; simp [rawStep,cw] at e; rw [rstep_succ cw,e]
    | @trans P Q _ c eq h ih =>
      rintro D rfl v iso rd r k
      have e0 : rawStep (base++D) 0 = some Q := by simp only [rawStep,c]; exact eq
      refine go (i:=0) (m:=k+t) v iso rd r (by rw [c]; decide) e0 (fun W cw Z e => ?_) fun Z eq iz rd r => ih Z eq (raw_call_valid v e0) iz rd r _
      rw [c] at cw; simp [rawStep,cw] at e; exact rstep_M cw e k
    | @lim P f q c eq h ih =>
      rintro D rfl v iso rd r k
      have e0 : rawStep (base++D) k = some (q k) := by simp only [rawStep,c]; exact eq k
      refine go (i:=k) (m:=k+d) v iso rd r (by rw [c]; decide) e0 (fun W cw Z e => ?_) fun Z eq iz rd r => ih k Z eq (raw_call_valid v e0) iz rd r _
      rw [c] at cw; exact rstep_lim cw e
  obtain ⟨x,h⟩ := id rd
  exact key h D rfl v iso rd r k

/-- `n` copies run `n` times. -/
theorem run_copies (v : Valid (base++D)) (s : Stable (base++D)) (iso : Isolated D) (rd : Ranked (base++D)) (n : ℕ)
    (r : Ranked (base++RawTransientClosure.copies 3 D n)) (k : ℕ) :
    runK t d (base++RawTransientClosure.copies 3 D n) r k = (runK t d (base++D) rd)^[n] k := by
  obtain ⟨a,ra⟩ := id rd
  induction n generalizing k with
  | zero => exact (run_zero r (by simp only [RawTransientClosure.copies,List.append_nil]; decide) k).2
  | succ n ih =>
    obtain ⟨vn,sn,rn⟩ := repeated_isolated v s iso ra n
    have e : inflate (base++RawTransientClosure.copies 3 D n) D = base++RawTransientClosure.copies 3 D (n+1) := by
      have de : (base++RawTransientClosure.copies 3 D n).length-2 = D.length*n := by simp [RawTransientClosure.copies_len,base]
      simp only [inflate,Lift,de,RawTransientClosure.copies,List.append_assoc]
    have r' : Ranked (inflate (base++RawTransientClosure.copies 3 D n) D) := e ▸ r
    have : runK t d (base++RawTransientClosure.copies 3 D (n+1)) r k = runK t d (inflate (base++RawTransientClosure.copies 3 D n) D) r' k := by congr 1; exact e.symm
    rw [this,run_sum vn sn ⟨_,rn⟩ v iso rd r' k,ih ⟨_,rn⟩,iterate_succ_apply]

/-- **The run of an ω-pointer**: `2^(k+1)` runs of the body, from `k+d`. -/
theorem run_pointer (l : 0 < D.length) (v : Valid (base++D)) (s : Stable (base++D)) (iso : Isolated D) (rd : Ranked (base++D))
    (r : Ranked (omegaPointer D)) (k : ℕ) : runK t d (omegaPointer D) r k = (runK t d (base++D) rd)^[2^(k+1)] (k+d) := by
  obtain ⟨a,ra⟩ := id rd
  have c : Raw.case (omegaPointer D) = .limit := case_node _ 3 _
  have e : rawStep (omegaPointer D) k = some (base++RawTransientClosure.copies 3 D (2^(k+1))) := by
    simp only [rawStep,c]; exact omega_children l v k
  have rn : Ranked (base++RawTransientClosure.copies 3 D (2^(k+1))) := ⟨_,(repeated_isolated v s iso ra _).2.2⟩
  rw [(run_next r rn (by rw [c]; decide) (rstep_lim c e)).2,run_copies v s iso rd]

/-! ## Exact lengths -/

/-- The tapes of rank ω, ω+1, ω·2, ω². -/
def tapW : Pat := omegaPointer Above.leaf
def tapW1 : Pat := inflate tapW Above.leaf
def tapWW : Pat := inflate tapW (tapW.drop 2)
def tapW2 : Pat := omegaPointer (tapW.drop 2)
def tTwo : Pat := inflate stem Above.leaf

theorem leaf_body : Body Above.leaf 1 := by simpa using Body.ofBlock BOPath.Above.Product.unit
theorem tapWB : Body (tapW.drop 2) ω := by
  have h := chain_root 1
  have e : stem ++ chainN 1 = base ++ tapW.drop 2 := by decide
  have i : tapW.drop 2 = Above.leaf ++ chainN 1 := by decide
  rw [e] at h
  exact ⟨h.valid,h.stable,i ▸ chain_iso 1,by
    have := omega_pointer_rank (D:=Above.leaf) (by decide) leaf_body.valid leaf_body.stable leaf_body.isolated leaf_body.rank
    rw [one_mul] at this; exact this⟩

theorem small_ranks : HasRankRaw stem 1 ∧ HasRankRaw tTwo 2 ∧ HasRankRaw tapW ω ∧ HasRankRaw tapW1 (ω+1) ∧ HasRankRaw tapWW (ω+ω) ∧ HasRankRaw tapW2 (ω*ω) := by
  refine ⟨stem_rank,?_,tapWB.rank,?_,?_,?_⟩
  · have := add_isolated leaf_body.valid leaf_body.stable leaf_body.valid leaf_body.isolated leaf_body.rank leaf_body.rank
    rwa [one_add_one_eq_two] at this
  · exact add_isolated tapWB.valid tapWB.stable leaf_body.valid leaf_body.isolated tapWB.rank leaf_body.rank
  · exact add_isolated tapWB.valid tapWB.stable tapWB.valid tapWB.isolated tapWB.rank tapWB.rank
  · exact omega_pointer_rank (by decide) tapWB.valid tapWB.stable tapWB.isolated tapWB.rank

theorem run_stem (r : Ranked stem) (k : ℕ) : runK t d stem r k = k+1 := by
  have c : Raw.case stem = .successor := by decide
  have rb : Ranked base := ⟨0,.zero (by decide)⟩
  rw [(run_next r (Q:=base) rb (by rw [c]; decide) (rstep_succ c k)).2,(run_zero rb (by decide) _).2]
theorem run_two (r : Ranked tTwo) (k : ℕ) : runK t d tTwo r k = k+2 := by
  have h := run_sum (t:=t) (d:=d) leaf_body.valid leaf_body.stable ⟨_,leaf_body.rank⟩ leaf_body.valid leaf_body.isolated ⟨_,leaf_body.rank⟩ r k
  exact h.trans ((run_stem _ _).trans (congrArg (·+1) (run_stem _ k)))
/-- **Rank ω**: from `k` to `k+d+2^(k+1)`. -/
theorem run_tapW (r : Ranked tapW) (k : ℕ) : runK t d tapW r k = k+d+2^(k+1) := by
  have h := run_pointer (t:=t) (d:=d) (by decide) leaf_body.valid leaf_body.stable leaf_body.isolated ⟨_,leaf_body.rank⟩ r k
  refine h.trans ?_
  have : ∀ n m, (runK t d (base++Above.leaf) ⟨_,leaf_body.rank⟩)^[n] m = m+n := by
    intro n
    induction n with
    | zero => intro m; rfl
    | succ n ih => intro m; rw [iterate_succ_apply,ih,show runK t d (base++Above.leaf) ⟨_,leaf_body.rank⟩ m = m+1 from run_stem _ m]; omega
  rw [this]
theorem run_tapW1 (r : Ranked tapW1) (k : ℕ) : runK t d tapW1 r k = k+1+d+2^(k+2) := by
  have h := run_sum (t:=t) (d:=d) tapWB.valid tapWB.stable ⟨_,tapWB.rank⟩ leaf_body.valid leaf_body.isolated ⟨_,leaf_body.rank⟩ r k
  refine h.trans ?_
  rw [show runK t d (base++Above.leaf) ⟨_,leaf_body.rank⟩ k = k+1 from run_stem _ k]; exact run_tapW _ _
theorem run_tapWW (r : Ranked tapWW) (k : ℕ) : runK t d tapWW r k = k+d+2^(k+1)+d+2^(k+d+2^(k+1)+1) := by
  have h := run_sum (t:=t) (d:=d) tapWB.valid tapWB.stable ⟨_,tapWB.rank⟩ tapWB.valid tapWB.isolated ⟨_,tapWB.rank⟩ r k
  refine h.trans ?_
  rw [show runK t d (base++tapW.drop 2) ⟨_,tapWB.rank⟩ k = k+d+2^(k+1) from run_tapW _ k]; exact run_tapW _ _
/-- **Rank ω²**: `2^(k+1)` times the step `m ↦ m+d+2^(m+1)`, from `k+d`. -/
theorem run_tapW2 (r : Ranked tapW2) (k : ℕ) : runK t d tapW2 r k = (fun m => m+d+2^(m+1))^[2^(k+1)] (k+d) := by
  have h := run_pointer (t:=t) (d:=d) (by decide) tapWB.valid tapWB.stable tapWB.isolated ⟨_,tapWB.rank⟩ r k
  refine h.trans ?_
  congr 2
  exact funext fun m => run_tapW _ m

/-- Numbers of steps from `k = 0`, when every step raises the counter: 1, 2, 3, 6, 20, 135. -/
theorem steps_small : (∀ r, stepsK 1 1 stem r 0 = 1) ∧ (∀ r, stepsK 1 1 tTwo r 0 = 2) ∧ (∀ r, stepsK 1 1 tapW r 0 = 3) ∧ (∀ r, stepsK 1 1 tapW1 r 0 = 6) ∧
    (∀ r, stepsK 1 1 tapWW r 0 = 20) ∧ (∀ r, stepsK 1 1 tapW2 r 0 = 135) := by
  have f : ∀ {P : Pat} (r : Ranked P), stepsK 1 1 P r 0 = runK 1 1 P r 0 := fun r => by have := run_full r 0; omega
  refine ⟨fun r => ?_,fun r => ?_,fun r => ?_,fun r => ?_,fun r => ?_,fun r => ?_⟩ <;> rw [f]
  · exact run_stem r 0
  · exact run_two r 0
  · exact run_tapW r 0
  · exact run_tapW1 r 0
  · exact run_tapWW r 0
  · rw [run_tapW2]; decide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.run_ends
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.run_sum
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.steps_small

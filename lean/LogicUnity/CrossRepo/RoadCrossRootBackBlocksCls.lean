import LogicUnity.CrossRepo.RoadCrossRootBackBlocks
/-!
# CROSS-ROOT: the class `OrdB`, with blocks that go back over rule 5

`OrdB` is `OrdA` with the blocks `BlkB` (`BlkX` over the leaves of `OrdA`) in place of `BlkA`.

* **`OrdA.toB`**, **`ordB_more`**: it contains `OrdA`, and it is larger: `sevenT` (7 rows) is in it. `more_new`: two more tapes. `right_old`: at a right factor or an exponent the operation gives nothing new; it can at a left factor, a base or in a self-power.
* `OrdB.low`, `ordB_ranks`: every tape has a rank below the height, and the ranks are the same as for `OrdA`: all ordinals below it.
* **`inB`**: the search with a budget. `inB_yes`, `inB_no`: a finished answer is right, on every tape. **`inB_halts`**: it ends on every valid tape with a rank. `decOrdB`.
* What stays outside: `eightT`, `farQ` and its first eleven rows (`still_out`), and the four tapes with four rows of `out4` (`four_outB`).

A yes or a no is proved; nothing is said about valid tapes without a rank, where the search may run on.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (unLift childOf childOf_iff)
open Joint (JointInput)
namespace Back
variable {U V W P Q : Pat} {x y : O} {k : ℕ} {L : Pat → Prop} {lf : Pat → Bool}

/-! ## A tape search over a leaf test with a budget -/

/-- One step of `askB`, with the answer for the leaf. -/
def stepB (a : Ans3) (rec : Pat → Ans3) (P : Pat) : Ans3 :=
  if OmegaLinedSeeds.patternSyntax P = true then a.or fun _ => (omegaB rec P).or fun _ => (anyT (sumB rec P) P.length).or fun _ => backB rec P
  else some false

theorem stepB_grow {a a' : Ans3} {r r' : Pat → Ans3} (h : Grow a a') (ih : ∀ P, Grow (r P) (r' P)) (P : Pat) : Grow (stepB a r P) (stepB a' r' P) := by
  unfold stepB
  split
  · refine .or h (.or ?_ (.or (anyT_grow (fun c => ?_) _) ?_))
    · unfold omegaB
      dsimp only
      split
      · exact ih _
      · exact fun _ h => h
    · unfold sumB
      dsimp only
      split
      · intro q e
        obtain ⟨u,p,e⟩ := Option.bind_eq_some_iff.mp e
        rw [ih _ _ p]
        rcases u with _|_
        · exact e
        · exact ih _ _ e
      · exact fun _ h => h
    · unfold backB
      split
      · exact fun _ h => h
      · exact ih _
  · exact fun _ h => h

/-- `askB` with a leaf test `lt` that has a budget itself. -/
def askP (lt : ℕ → Pat → Ans3) : ℕ → Pat → Ans3
  | 0, _ => none
  | k+1, P => stepB (lt k P) (askP lt k) P

theorem askB_step (k : ℕ) (P : Pat) : askB lf (k+1) P = stepB (some (lf P)) (askB lf k) P := by
  unfold askB stepB
  split
  · cases h : lf P <;> rfl
  · rfl

section
variable {lt : ℕ → Pat → Ans3}

theorem askP_mono (m : ∀ k P, Grow (lt k P) (lt (k+1) P)) {j k : ℕ} (l : j ≤ k) (P : Pat) : Grow (askP lt j P) (askP lt k P) := by
  have one : ∀ (k : ℕ) (P : Pat), Grow (askP lt k P) (askP lt (k+1) P) := by
    intro k
    induction k with
    | zero => exact fun _ _ h => by cases h
    | succ k ih => exact fun P => stepB_grow (m k P) ih P
  induction l with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => one _ _ _ (ih _ h)

/-- **Finished answers are those of `askB`**, if finished leaf answers are those of `lf`. -/
theorem askP_eq (e : ∀ k P b, lt k P = some b → lf P = b) : ∀ k P, Grow (askP lt k P) (askB lf k P)
  | 0, _ => fun _ h => by cases h
  | k+1, P => by
    rw [askB_step]
    exact stepB_grow (fun b h => by rw [e k P b h]) (askP_eq e k) P

/-- **The search ends on every valid tape with a rank**, if the leaf test ends there. -/
theorem askP_halts (m : ∀ k P, Grow (lt k P) (lt (k+1) P)) (t : ∀ P, Valid P → Ranked P → ∃ N, ∀ k, N ≤ k → (lt k P).isSome = true)
    (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (askP lt k P).isSome = true := by
  have up : ∀ {P}, (∃ k, (askP lt k P).isSome = true) → ∃ N, ∀ k, N ≤ k → (askP lt k P).isSome = true := by
    rintro P ⟨N,h⟩
    obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨N,fun k l => by rw [askP_mono m l P _ e]; rfl⟩
  refine up (Joint.parts_induction (C:=fun P => ∃ k, (askP lt k P).isSome = true) ?_ v r)
  intro P v r back sum times
  have bad : ∀ {P}, ¬ Valid P → ∃ k, (askP lt k P).isSome = true := fun v =>
    ⟨1,by rw [askP,stepB,if_neg (fun h => v (valid_iff_syntax.mpr h))]; rfl⟩
  have one : ∃ N, ∀ k, N ≤ k → (omegaB (askP lt k) P).isSome = true := by
    by_cases c : P = omegaPointer (P.dropLast.drop 2) ∧
        stableOK (base++P.dropLast.drop 2) = true ∧ isolatedOK (P.dropLast.drop 2) = true ∧ 0 < (P.dropLast.drop 2).length
    · have q : ∃ k, (askP lt k (base++P.dropLast.drop 2)).isSome = true := by
        by_cases w : Valid (base++P.dropLast.drop 2)
        · exact times _ c.1 w ((stableOK_iff w).mp c.2.1) (isolatedOK_iff.mp c.2.2.1) c.2.2.2
        · exact bad w
      obtain ⟨N,q⟩ := up q
      exact ⟨N,fun k l => by unfold omegaB; dsimp only; rw [if_pos c]; exact q k l⟩
    · exact ⟨0,fun k _ => by unfold omegaB; dsimp only; rw [if_neg c]; rfl⟩
  have two : ∃ N, ∀ k, N ≤ k → ∀ c < P.length, (sumB (askP lt k) P c).isSome = true := by
    refine all_up _ fun c _ => ?_
    by_cases h : (2 < c ∧ c < P.length) ∧ P = inflate (P.take c) (unLift (c-2) (P.drop c)) ∧
        stableOK (P.take c) = true ∧ isolatedOK (unLift (c-2) (P.drop c)) = true
    · have len : (P.take c).length = c := by rw [List.length_take]; omega
      have dn : unLift (c-2) (P.drop c) ≠ [] := by
        intro e
        have := congrArg List.length e
        simp only [unLift,List.length_map,List.length_drop,List.length_nil] at this
        omega
      have vu : Valid (P.take c) := by
        refine v.prefix ?_ (List.take_prefix ..)
        have := v.starts.take c
        rwa [List.take_of_length_le (by change 2 ≤ c; omega)] at this
      have vd : Valid (base++unLift (c-2) (P.drop c)) := deflate_valid vu (h.2.1 ▸ v)
      obtain ⟨p,q⟩ := sum _ _ h.2.1 dn (by omega) vu ((stableOK_iff vu).mp h.2.2.1) vd (isolatedOK_iff.mp h.2.2.2)
      obtain ⟨N,p⟩ := up p
      obtain ⟨M,q⟩ := up q
      refine ⟨max N M,fun k l => ?_⟩
      unfold sumB
      dsimp only
      rw [if_pos h]
      obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp (p k (by omega))
      rw [e]
      rcases u with _|_
      · rfl
      · exact q k (by omega)
    · exact ⟨0,fun k _ => by unfold sumB; dsimp only; rw [if_neg h]; rfl⟩
  have three : ∃ N, ∀ k, N ≤ k → (backB (askP lt k) P).isSome = true := by
    unfold backB
    cases e : childOf P with
    | none => exact ⟨0,fun _ _ => rfl⟩
    | some Q =>
      obtain ⟨N,q⟩ := up (back Q (childOf_iff.mp e))
      exact ⟨N,fun k l => q k l⟩
  obtain ⟨N,a⟩ := one
  obtain ⟨M,b⟩ := two
  obtain ⟨K,c⟩ := three
  obtain ⟨J,d⟩ := t P v r
  refine ⟨max J (max N (max M K))+1,?_⟩
  rw [askP,stepB,if_pos (valid_iff_syntax.mp v)]
  exact Ans3.or_done (d _ (by omega)) (Ans3.or_done (a _ (by omega)) (Ans3.or_done (anyT_done (b _ (by omega))) (c _ (by omega))))
end

/-! ## The class -/

/-- Blocks over the leaves of `OrdA`, with the operation backwards. -/
abbrev BlkB : Pat → Prop := BlkX Wide.LeafA
theorem leafA_ok (U : Pat) (h : Wide.LeafA U) : ∃ x, Block U x ∧ x < height εF := Wide.BlkA.block (.leaf h)
theorem BlkB.low (h : BlkB U) : ∃ x, Block U x ∧ x < height εF := BlkX.block leafA_ok h

def WideB (P : Pat) : Prop := WideK P ∨ ∃ U, P = stem++U ∧ BlkB U
/-- **`OrdA` with these blocks.** -/
abbrev OrdB (P : Pat) : Prop := JointInput WideB P

theorem _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.OrdA.toB (h : Wide.OrdA P) : OrdB P :=
  h.mono fun _ h => h.imp id fun ⟨U,e,b⟩ => ⟨U,e,.of b⟩
theorem BlkB.ordB (h : BlkB U) : OrdB (stem++U) := .extra (BlkB.low h).choose_spec.1.root.valid (.inr ⟨U,rfl,h⟩)

/-- **Every tape of the class has a rank below the height.** -/
theorem OrdB.low (h : OrdB P) : Joint.Low P := by
  induction h with
  | mixed r => exact OrdK.low (.mixed r)
  | path r => exact OrdK.low (.path r)
  | pure v q => exact OrdK.low (.pure v q)
  | block p => exact OrdK.low (.block p)
  | extra v k =>
    rcases k with k|⟨U,rfl,h⟩
    · exact OrdK.low (.extra v k)
    · obtain ⟨x,b,l⟩ := BlkB.low h
      exact ⟨x,b.rank,l⟩
  | add hu hv s d iu iv =>
    obtain ⟨x,rx,lx⟩ := iu
    obtain ⟨y,ry,ly⟩ := iv
    exact ⟨_,add_isolated hu.valid s hv.valid d rx ry,height_add lx ly⟩
  | times u s d l iu =>
    obtain ⟨x,rx,lx⟩ := iu
    exact ⟨_,omega_pointer_rank l u.valid s d rx,height_times lx⟩
  | back q v w iq =>
    obtain ⟨x,rx,lx⟩ := iq
    refine ⟨_,unary_rank w rx,?_⟩
    split
    · exact height_add lx one_low
    · exact lx

/-- **The ranks are the same as for `OrdA`**: all ordinals below the height. -/
theorem ordB_ranks : (∃ P, OrdB P ∧ HasRankRaw P x) ↔ x < height εF := by
  constructor
  · rintro ⟨P,h,r⟩
    obtain ⟨y,s,l⟩ := OrdB.low h
    exact hasRankRaw_unique s r ▸ l
  · intro l
    obtain ⟨P,h,r⟩ := Wide.ordA_ranks.mpr l
    exact ⟨P,Wide.OrdA.toB h,r⟩

/-! ## The test -/

/-- The leaf test, over a test `lf` for the leaves of blocks. -/
def leafP (lf : Pat → Bool) (k : ℕ) (P : Pat) : Ans3 :=
  if Tool.leafKR Tool.reader P = true then some true else if P = stem ++ P.drop 3 then blkT lf k (P.drop 3) else some false
/-- **The test for `OrdB`**, with a budget. -/
def inB : ℕ → Pat → Ans3 := askP (leafP Wide.leafAB)

theorem leafP_grow (k : ℕ) (P : Pat) : Grow (leafP lf k P) (leafP lf (k+1) P) := by
  unfold leafP
  split
  · exact fun _ h => h
  split
  · exact blkT_succ _ _
  · exact fun _ h => h

/-- The leaves of the class, as a function that is not computed. -/
noncomputable def leafX (P : Pat) : Bool := @decide (Tool.leafKR Tool.reader P = true ∨ ∃ U, P = stem++U ∧ BlkB U) (Classical.propDecidable _)
theorem leafX_iff : leafX P = true ↔ Tool.leafKR Tool.reader P = true ∨ ∃ U, P = stem++U ∧ BlkB U := @decide_eq_true_iff _ (Classical.propDecidable _)

theorem clsX_iff : Cls leafX P ↔ OrdB P := cls_joint fun P v => by
  unfold WideB
  rw [leafX_iff,Tool.leafKR_eq,leafK_iff v]
  simp only [or_assoc]

theorem leafP_right (k : ℕ) (P : Pat) (b : Bool) (h : leafP Wide.leafAB k P = some b) : leafX P = b := by
  unfold leafP at h
  split at h
  next c => cases h; exact leafX_iff.mpr (.inl c)
  next c =>
  split at h
  next e =>
    cases b with
    | true => exact leafX_iff.mpr (.inr ⟨_,e,blkT_in (fun _ => Wide.leafAB_iff) k h⟩)
    | false =>
      refine Bool.eq_false_iff.mpr fun q => ?_
      rcases leafX_iff.mp q with q|⟨U,rfl,b⟩
      · exact c q
      · exact blkT_cls (fun _ => Wide.leafAB_iff) leafA_ok b k h
  next e =>
    cases h
    refine Bool.eq_false_iff.mpr fun q => ?_
    rcases leafX_iff.mp q with q|⟨U,rfl,q⟩
    · exact c q
    · exact e rfl

/-- **A yes is right**, on every tape. -/
theorem inB_yes (h : inB k P = some true) : OrdB P := clsX_iff.mp (askB_in k (askP_eq leafP_right k P _ h))
/-- **A no is right**, on every tape. -/
theorem inB_no (h : inB k P = some false) : ¬ OrdB P := fun c => askB_cls (clsX_iff.mpr c) k (askP_eq leafP_right k P _ h)
/-- **The test ends on every valid tape with a rank.** -/
theorem inB_halts (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (inB k P).isSome = true := by
  refine askP_halts leafP_grow (fun P _ r => ?_) v r
  by_cases c : Tool.leafKR Tool.reader P = true
  · exact ⟨0,fun k _ => by unfold leafP; rw [if_pos c]; rfl⟩
  by_cases e : P = stem ++ P.drop 3
  · obtain ⟨N,h⟩ := blkT_halts (U:=P.drop 3) (fun _ => Wide.leafAB_iff) leafA_ok (e ▸ r)
    exact ⟨N,fun k l => by unfold leafP; rw [if_neg c,if_pos e]; exact h k l⟩
  · exact ⟨0,fun k _ => by unfold leafP; rw [if_neg c,if_neg e]; rfl⟩

/-- **`OrdB` is decidable on valid ranked tapes.** -/
def decOrdB (v : Valid P) (r : Ranked P) : Decidable (OrdB P) :=
  have h : ∃ k, (inB k P).isSome = true := let ⟨N,h⟩ := inB_halts v r; ⟨N,h N le_rfl⟩
  match e : inB (Nat.find h) P with
  | some true => .isTrue (inB_yes e)
  | some false => .isFalse (inB_no e)
  | none => absurd (Nat.find_spec h) (by rw [e]; exact Bool.false_ne_true)

/-! ## Tests that the kernel can run -/

/-- `inB` with the test for wide blocks without sorting. -/
def inBT : ℕ → Pat → Ans3 := askP (leafP fun U => Wide.leafBF U || Count.wideKB U)
theorem inBT_eq : inBT = inB := by unfold inBT inB Wide.leafAB; rw [Count.wideKB_eq]

/-- **`cubeU` is a block of the class**: rule 5 leads from it to a leaf of `OrdA`. -/
theorem cube_in : BlkB Count.cubeU := blkT_in (lf:=fun U => Wide.leafBF U || Count.wideKB U) (fun U => by rw [Count.wideKB_eq]; exact Wide.leafAB_iff) 3 (by decide +kernel)
/-- **`sevenT` is in the class**, and in general the self-power of every block of the class. -/
theorem seven_in : OrdB Count.sevenT := BlkB.ordB (U:=Calc.ready Count.cubeU) (.self cube_in (by decide))
/-- **The class is larger than `OrdA`.** -/
theorem ordB_more : (∀ P, Wide.OrdA P → OrdB P) ∧ OrdB Count.sevenT ∧ ¬ Wide.OrdA Count.sevenT :=
  ⟨fun _ h => h.toB,seven_in,Count.sevenT_spec.2.2.2.2⟩
/-- Two more tapes that are new: the power of `cubeU` to itself (9 rows), and the self-power of the self-power (8 rows). -/
theorem more_new : (OrdB (stem++layer 1 Count.cubeU Count.cubeU) ∧ ¬ Wide.OrdA (stem++layer 1 Count.cubeU Count.cubeU)) ∧
    OrdB (stem++Calc.ready (Calc.ready Count.cubeU)) ∧ ¬ Wide.OrdA (stem++Calc.ready (Calc.ready Count.cubeU)) :=
  ⟨⟨BlkB.ordB (.pow cube_in cube_in (by decide)),Count.inA_none (k:=9) (by decide +kernel)⟩,
    BlkB.ordB (.self (.self cube_in (by decide)) (by decide)),Count.inA_none (k:=9) (by decide +kernel)⟩
/-- **At the right factor the operation gives nothing new**: there rule 5 acts at the end of the whole tape, and backwards over whole tapes is in `OrdA` already. -/
theorem right_old (v : Wide.BlkA V) (l : V ≠ []) (w : Wide.BlkA W) (h : Pre U) (f : Five U W) :
    Wide.OrdA (stem++product V U) ∧ Wide.OrdA (stem++layer 1 V U) := by
  obtain ⟨x,b,_⟩ := Wide.BlkA.block v
  have go : ∀ p, Wide.OrdA (stem++layer p V W) → Wide.OrdA (stem++layer p V U) := fun p q => by
    obtain ⟨g,_⟩ := five_under (p:=p) b.root.valid b.root.stable h.linked h.valid f
    refine .back q (by rw [as_layer]; exact lay_valid b.root.valid h.valid) ?_
    unfold Unary
    simp [g.1,g.2]
  refine ⟨?_,go 1 (Wide.BlkA.ordA (.pow v w l))⟩
  rw [← layer_mul]
  exact go 0 (by rw [layer_mul]; exact Wide.BlkA.ordA (.mul v w))
/-- An example: the square of `cubeU` is in `OrdA`, though its left factor is no block of `OrdA`. -/
theorem square_old : Wide.OrdA (stem++product Count.cubeU Count.cubeU) := Count.inA_yes (k:=9) (by decide +kernel)

theorem outB (h : inBT k P = some false) : ¬ OrdB P := inB_no (inBT_eq ▸ h)
/-- **Still outside**: `eightT`, and `farQ` with its first eleven rows. They stand under rule 4, so the new operation says nothing about the whole tape. -/
theorem still_out : ¬ OrdB Count.eightT ∧ ¬ OrdB Count.farQ ∧ ¬ OrdB (Count.farQ.take 11) :=
  ⟨outB (k:=8) (by decide +kernel),outB (k:=8) (by decide +kernel),outB (k:=8) (by decide +kernel)⟩
/-- **The four tapes with four rows outside `OrdA`** (`four_out`) are outside `OrdB` too. -/
theorem four_outB (h : P ∈ Count.out4) : ¬ OrdB P :=
  outB (k:=4) (of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : Count.out4.all (fun P => decide (inBT 4 P = some false)) = true) P h))
end Back
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back.inB_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back.ordB_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back.ordB_more
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back.still_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back.four_outB

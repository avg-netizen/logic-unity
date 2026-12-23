import LogicUnity.CrossRepo.RoadCrossRootBasesUnstCone
import LogicUnity.CrossRepo.RoadCrossRootOpsCountForm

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
open Count
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
open Notation (pathOf number path_number number_path)
namespace Unst

variable {P Q R U V X Y H : Pat} {a b x y : O} {i j k l m n N : ℕ} {xs ys zs us vs : List ℕ}

/-! ## Roots on which the comparison is right -/

/-- A ranked root on which the scan of A-R2022 orders the names as their ranks. -/
structure Fit (P : Pat) : Prop where
  ranked : Ranked P
  lt : ∀ {m n : ℕ} {a b : O}, names P m a → names P n b → (earlierAt P m n = true ↔ a < b)
/-- **The input condition**: valid, ranked, and the test of `tameB_spec`. No stability. -/
structure Tried (P : Pat) : Prop where
  valid : Valid P
  ranked : Ranked P
  test : tameB P.length P = true
theorem Tried.tame (h : Tried P) : Tame P := (tameB_spec _ h.valid (by omega)).mp h.test
theorem Tried.of (v : Valid P) (r : Ranked P) (t : Tame P) : Tried P := ⟨v,r,(tameB_spec _ v (by omega)).mpr t⟩
/-- **The stable case is an instance.** -/
theorem Tried.stable (h : Ready P) : Tried P := .of h.valid h.ranked (stable_tame h.valid h.stable)
theorem Tried.child (h : Tried P) (e : rawStep P i = some Q) : Tried Q :=
  have w : Reaches P Q := .call ⟨_,e⟩
  .of (raw_call_valid h.valid e) (w.ranked h.ranked) (h.tame.step w)
theorem Tried.fit (h : Tried P) : Fit P := ⟨h.ranked,fun r t => tame_compare h.valid h.ranked h.test r t⟩

namespace Fit
theorem live_iff (h : Fit P) : live P n = true ↔ ∃ a, names P n a := live_of_ranked h.ranked
theorem match_iff (h : Fit P) (t : names P n a) : matchAt P m n = true ↔ names P m a := by
  simp only [matchAt,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨v,l⟩,q⟩
    obtain ⟨b,r⟩ := h.live_iff.mp v
    have eq : b = a := le_antisymm (le_of_not_gt fun d => q ((h.lt t r).mpr d)) (le_of_not_gt fun d => l ((h.lt r t).mpr d))
    exact eq ▸ r
  intro r
  exact ⟨⟨h.live_iff.mpr ⟨_,r⟩,fun e => lt_irrefl a ((h.lt r t).mp e)⟩,fun e => lt_irrefl a ((h.lt t r).mp e)⟩
theorem least_canon (h : Fit P) (t : names P n a) : least P (canon P n) a := by
  classical
  have e : ∃ m, names P m a := ⟨_,t⟩
  have v : Nat.find e < (List.range (n+1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (Nat.find_min' e t)
  have s : canon P n = Nat.find e := by
    apply (List.findIdx_eq v).mpr
    simp only [List.getElem_range]
    exact ⟨(h.match_iff t).mpr (Nat.find_spec e),fun j l => Bool.eq_false_iff.mpr fun d => Nat.find_min e l ((h.match_iff t).mp d)⟩
  rw [s]
  exact ⟨Nat.find_spec e,fun _ w => Nat.find_min' e w⟩
theorem good_iff (h : Fit P) : good P n = true ↔ ∃ a, least P n a := by
  rw [good,Bool.and_eq_true,decide_eq_true_eq,h.live_iff]
  constructor
  · rintro ⟨⟨a,t⟩,e⟩
    exact ⟨a,e ▸ h.least_canon t⟩
  rintro ⟨a,t⟩
  exact ⟨⟨_,t.1⟩,least_unique (h.least_canon t.1) t⟩
theorem least_of_good (h : Fit P) (v : good P n = true) (t : names P n a) : least P n a := by
  obtain ⟨b,u⟩ := h.good_iff.mp v
  exact Names.unique u.1 t ▸ u
/-- Every ordinal below the rank has exactly one accepted name, and no other ordinal has one. -/
theorem exact (h : Fit P) (r : HasRankRaw P a) : (∃! n, good P n = true ∧ names P n b) ↔ b < a := by
  constructor
  · rintro ⟨n,⟨_,t⟩,_⟩
    exact Names.lt t r
  intro l
  obtain ⟨n,u⟩ := (named r).mpr l
  have t := h.least_canon u
  exact ⟨_,⟨h.good_iff.mpr ⟨_,t⟩,t.1⟩,fun _ v => least_unique (h.least_of_good v.1 v.2) t⟩
noncomputable def val (h : Fit P) (i : BOPath.Successor.Code P) : O := (h.good_iff.mp i.property).choose
theorem rep (h : Fit P) (i : BOPath.Successor.Code P) : least P i.val (h.val i) := (h.good_iff.mp i.property).choose_spec
theorem below (h : Fit P) (r : HasRankRaw P a) (i : BOPath.Successor.Code P) : h.val i < a := Names.lt (h.rep i).1 r
theorem ord (h : Fit P) (i j : BOPath.Successor.Code P) : BOPath.Successor.precedes P i j ↔ h.val i < h.val j := h.lt (h.rep i).1 (h.rep j).1
theorem inj (h : Fit P) : Function.Injective h.val := fun i j e => Subtype.ext (least_unique (h.rep i) (e.symm ▸ h.rep j))
theorem onto (h : Fit P) (r : HasRankRaw P a) (l : b < a) : ∃ i, h.val i = b := by
  obtain ⟨n,⟨g,t⟩,_⟩ := (h.exact r).mpr l
  exact ⟨⟨n,g⟩,Names.unique (h.rep _).1 t⟩
/-- **The accepted names with the scan are the ordinals below the rank.** -/
noncomputable def iso (h : Fit P) (r : HasRankRaw P a) : BOPath.Successor.precedes P ≃r ((· < ·) : Set.Iio a → _ → Prop) where
  toEquiv := Equiv.ofBijective (fun i => ⟨h.val i,h.below r i⟩) (by
    constructor
    · exact fun _ _ e => h.inj (congrArg Subtype.val e)
    rintro ⟨b,l⟩
    obtain ⟨n,e⟩ := h.onto r l
    exact ⟨n,Subtype.ext e⟩)
  map_rel_iff' := (h.ord _ _).symm
theorem well (h : Fit P) : IsWellOrder (BOPath.Successor.Code P) (BOPath.Successor.precedes P) := (h.iso h.ranked.choose_spec).toRelEmbedding.isWellOrder
theorem exact_type (h : Fit P) (r : HasRankRaw P a) [IsWellOrder (BOPath.Successor.Code P) (BOPath.Successor.precedes P)] : Ordinal.type (BOPath.Successor.precedes P) = a := by
  let e := (h.iso r).trans Ordinal.ToType.mk.toRelIsoLT
  exact (Ordinal.type_eq.mpr ⟨e⟩).trans (Ordinal.type_toType _)
theorem exact_pos (h : Fit P) [IsWellOrder (BOPath.Successor.Code P) (BOPath.Successor.precedes P)] (i : BOPath.Successor.Code P) : Ordinal.typein (BOPath.Successor.precedes P) i = h.val i := by
  let t := h.iso h.ranked.choose_spec
  let e := t.trans Ordinal.ToType.mk.toRelIsoLT
  have w : Ordinal.ToType.mk.symm (e i) = t i := Ordinal.ToType.mk.symm_apply_apply _
  change Ordinal.typein (BOPath.Successor.precedes P) i = (t i).val
  rw [← w]
  exact (Ordinal.typein_apply e.toInitialSeg i).symm
end Fit

/-! ## The canonical names for all valid ranked roots that pass the test -/

theorem Tried.good_iff (h : Tried P) : good P n = true ↔ ∃ a, least P n a := h.fit.good_iff
theorem Tried.least_canon (h : Tried P) (t : names P n a) : least P (canon P n) a := h.fit.least_canon t
/-- **One accepted name for every ordinal below the rank.** -/
theorem Tried.exact (h : Tried P) (r : HasRankRaw P a) : (∃! n, good P n = true ∧ names P n b) ↔ b < a := h.fit.exact r
/-- **The accepted names, ordered by the scan, are the ordinals below the rank**: the statement of A-R2022 without stability. -/
noncomputable def Tried.iso (h : Tried P) (r : HasRankRaw P a) : BOPath.Successor.precedes P ≃r ((· < ·) : Set.Iio a → _ → Prop) := h.fit.iso r
theorem Tried.well (h : Tried P) : IsWellOrder (BOPath.Successor.Code P) (BOPath.Successor.precedes P) := h.fit.well
theorem Tried.exact_type (h : Tried P) (r : HasRankRaw P a) [IsWellOrder (BOPath.Successor.Code P) (BOPath.Successor.precedes P)] : Ordinal.type (BOPath.Successor.precedes P) = a := h.fit.exact_type r
theorem Tried.exact_pos (h : Tried P) [IsWellOrder (BOPath.Successor.Code P) (BOPath.Successor.precedes P)] (i : BOPath.Successor.Code P) : Ordinal.typein (BOPath.Successor.precedes P) i = h.fit.val i := h.fit.exact_pos i
/-- For a stable root the values are those of A-R2022. -/
theorem Tried.val_stable (h : Ready P) (i : BOPath.Successor.Code P) : (Tried.stable h).fit.val i = h.val i := Names.unique ((Tried.stable h).fit.rep i).1 (h.rep i).1


/-! ## Where the names are not canonical -/

/-- The root of `stable_needed` is ranked, and the scan is not the order of the ranks there. -/
theorem limR_not_fit : ¬ Fit limR := by
  intro h
  have key := h.lt (m:=number adA) (n:=number adB) (a:=((3 : ℕ) : O)) (b:=((3 : ℕ) : O)) (by rw [names,path_number]; exact name_A) (by rw [names,path_number]; exact name_B)
  rw [earlierAt,path_number,path_number] at key
  exact lt_irrefl _ (key.mp scan_false_less.1)

/-! ## The test is primitive recursive -/

/-- Completed already: a primitive recursive form of `stableOK`. -/
def full (P : Pat) : Bool := decide (completed P = P)
theorem full_iff (v : Valid P) : full P = true ↔ Stable P := by
  rw [full,decide_eq_true_eq]
  refine ⟨fun e => ?_,completed_id⟩
  have : Stable (completed P) := RawStableSweep.to_stable (completed_valid v) (RawStableSweep.sweep_ready P P.length v le_rfl rfl (fun j ge lt => (Nat.not_lt_of_ge ge lt).elim))
  rwa [e] at this
/-- One step of the test: 0 running, 1 yes, 2 no. -/
def tstep (s : Pat × ℕ) : Pat × ℕ :=
  if s.2 = 0 then
    if completed s.1 = s.1 then (s.1,1)
    else if Primitive.tag (Raw.case s.1) = 3 then (s.1,2)
    else if Primitive.tag (Raw.case s.1) = 0 then (s.1,1)
    else if Primitive.tag (Raw.case s.1) = 4 then (s.1,1)
    else (s.1.dropLast,0)
  else s
/-- The test on all tapes, valid or not. -/
def tameP (P : Pat) : Bool := decide ((tstep^[P.length+1] (P,0)).2 = 1)
theorem completed_pr : Primrec completed := Primitive.complete
theorem tstep_pr : Primrec tstep := by
  have f : Primrec (fun s : Pat × ℕ => s.1) := Primrec.fst
  have c := Primitive.case_pr.comp f
  have ans (n : ℕ) : Primrec (fun s : Pat × ℕ => (s.1,n)) := f.pair (Primrec.const n)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp (completed_pr.comp f) f) (ans 1) (Primrec.ite (Primrec.eq.comp c (Primrec.const 3)) (ans 2)
      (Primrec.ite (Primrec.eq.comp c (Primrec.const 0)) (ans 1) (Primrec.ite (Primrec.eq.comp c (Primrec.const 4)) (ans 1) ((Primitive.init.comp f).pair (Primrec.const 0))))))
    Primrec.id
/-- **The test is primitive recursive in the tape.** -/
theorem tameP_pr : Primrec tameP :=
  (Primrec.eq.comp (Primrec.snd.comp (Primrec.nat_iterate (Primrec.succ.comp Primrec.list_length) (Primrec.id.pair (Primrec.const 0)) (tstep_pr.comp Primrec.snd).to₂)) (Primrec.const 1)).decide
theorem tstep_stop (h : l ≠ 0) : ∀ n, tstep^[n] (P,l) = (P,l)
  | 0 => rfl
  | n+1 => by rw [iterate_succ_apply,show tstep (P,l) = (P,l) by simp [tstep,h],tstep_stop h n]
theorem tame_run : ∀ n {P : Pat}, Valid P → P.length ≤ n+2 → ((tstep^[n+1] (P,0)).2 = 1 ↔ tameB n P = true)
  | n,P,v,l => by
    have one := tstep_stop (P:=P) (l:=1) (by omega) n
    have two := tstep_stop (P:=P) (l:=2) (by omega) n
    rw [iterate_succ_apply]
    by_cases s : Stable P
    · have : tameB n P = true := (tameB_spec n v l).mpr (stable_tame v s)
      rw [show tstep (P,0) = (P,1) by simp [tstep,completed_id s],one]
      exact iff_of_true rfl this
    have nc : completed P ≠ P := fun e => s ((full_iff v).mp (by rw [full,decide_eq_true_eq]; exact e))
    have sb : stableOK P = false := Bool.eq_false_iff.mpr fun h => s ((stableOK_iff v).mp h)
    have nz : Raw.case P ≠ .zero := fun c => s (case_zero_stable v c)
    have big := case_nonzero_size v nz
    obtain ⟨n,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
    rw [tameB,sb,Bool.false_or]
    have next (c : Raw.case P = .del ∨ Raw.case P = .successor) : (tstep^[n+1] (tstep (P,0))).2 = 1 ↔ tameB n P.dropLast = true := by
      rw [show tstep (P,0) = (P.dropLast,0) by rcases c with c|c <;> simp [tstep,nc,c,Primitive.tag]]
      exact tame_run n (v.dropLast big) (by rw [List.length_dropLast]; omega)
    cases c : Raw.case P with
    | zero => exact absurd c nz
    | limit => rw [show tstep (P,0) = (P,2) by simp [tstep,nc,c,Primitive.tag],two]; simp
    | M => rw [show tstep (P,0) = (P,1) by simp [tstep,nc,c,Primitive.tag],one]; simp
    | del => exact next (.inl c)
    | successor => exact next (.inr c)
theorem tameP_iff (v : Valid P) : tameP P = true ↔ Tame P := by
  rw [tameP,decide_eq_true_eq,tame_run _ v (by omega),tameB_spec _ v (by omega)]
theorem tameP_eq (v : Valid P) : tameP P = tameB P.length P := by
  rw [Bool.eq_iff_iff,tameP_iff v,tameB_spec _ v (by omega)]
/-- **Everything at once**: the test, the accepted names and the scan are primitive recursive in the tape and the numbers, and for a valid ranked tape that passes, the accepted names are the ordinals below the rank. -/
theorem canonical_uniform : Primrec tameP ∧ Primrec₂ good ∧ Primrec (fun q : Pat × ℕ × ℕ => earlierAt q.1 q.2.1 q.2.2) ∧
    ∀ P a, Valid P → tameP P = true → HasRankRaw P a → Nonempty (BOPath.Successor.precedes P ≃r ((· < ·) : Set.Iio a → _ → Prop)) :=
  ⟨tameP_pr,uniform.1,uniform.2.2,fun _ _ v t r => ⟨(Tried.of v ⟨_,r⟩ ((tameP_iff v).mp t)).iso r⟩⟩

variable {A B C D T X₁ X₂ Y₁ Y₂ : Pat} {ws : List ℕ}
-- variable {P Q R U V X Y H A B C D T X₁ X₂ Y₁ Y₂ : Pat} {a b x y : O} {i j k l m n N : ℕ} {xs ys zs us vs ws : List ℕ}

/-! ## Walks that stay long -/

/-- `xs` leads from `P` to `T`, and all its tapes have at least `n` rows. -/
inductive Hi (n : ℕ) : Pat → List ℕ → Pat → Prop
  | nil {P : Pat} : n ≤ P.length → Hi n P [] P
  | cons {P Q T : Pat} {i : ℕ} {ys : List ℕ} : rawStep P i = some Q → n ≤ P.length → Hi n Q ys T → Hi n P (i::ys) T
theorem Hi.walk (h : Hi n P xs T) : RawCallOrder.walk rawStep P xs = some T := by
  induction h with
  | nil => rfl
  | cons e _ _ ih => simp [RawCallOrder.walk,e,ih]
theorem Hi.trans (h : Hi n P xs Q) (g : Hi n Q ys T) : Hi n P (xs++ys) T := by
  induction h with
  | nil => exact g
  | cons e l _ ih => exact .cons e l (ih g)
theorem Hi.mono (h : Hi n P xs T) (l : m ≤ n) : Hi m P xs T := by
  induction h with
  | nil g => exact .nil (l.trans g)
  | cons e g _ ih => exact .cons e (l.trans g) ih
/-- **A stable ranked tape goes down to each of its prefixes without a shorter tape before.** -/
theorem hi_prefix (v : Valid P) (s : Stable P) (r : Ranked P) (d : D <+: P) (two : 2 ≤ D.length) : ∃ xs, Hi D.length P xs D := by
  have w : Reaches P D := (List.prefix_iff_eq_take.mp d).symm ▸ RawStablePrefixAccess.complete_prefix_reached v s r two d.length_le
  clear r
  induction w with
  | refl => exact ⟨[],.nil le_rfl⟩
  | @tail Q P w e ih =>
    by_cases l : D.length = P.length
    · exact ⟨[],d.eq_of_length l ▸ .nil le_rfl⟩
    have le := d.length_le
    have g : D <+: P.dropLast := List.prefix_of_prefix_length_le d (List.dropLast_prefix P) (by rw [List.length_dropLast]; omega)
    obtain ⟨i,e'⟩ := id e
    obtain ⟨xs,h⟩ := ih (raw_call_valid v e') (raw_stable v s e) (g.trans (RawStablePrefixAccess.stable_step_prefix v s e))
    exact ⟨i::xs,.cons e' le h⟩
/-- If the first tape is shorter than all tapes of the second walk, the scan says "earlier", whatever the first address is. -/
theorem scan_high (h : Hi n B ys T) (l : A.length < n) : ∀ k, ys.length ≤ k → BOPath.scan k A B xs ys = true := by
  induction h with
  | nil g => intro k _; cases k <;> simp [BOPath.scan,l.trans_le g]
  | cons e g _ ih =>
    intro k q
    obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by simp only [List.length_cons] at q; omega⟩
    rw [BOPath.scan.eq_def]
    dsimp only
    rw [if_pos (l.trans_le g),e,Option.getD_some]
    exact ih k (by simp only [List.length_cons] at q; omega)
theorem walk_of_reaches (w : Reaches P Q) : ∃ xs, RawCallOrder.walk rawStep P xs = some Q := by
  induction w with
  | refl => exact ⟨[],rfl⟩
  | tail _ e ih => obtain ⟨i,e⟩ := e; obtain ⟨xs,h⟩ := ih; exact ⟨i::xs,by simp [RawCallOrder.walk,e,h]⟩
theorem names_of_reaches (r : Ranked P) (w : Reaches P Q) (c : Raw.case Q = .successor) : ∃ xs a, Names P xs a ∧ HasRankRaw Q.dropLast a := by
  obtain ⟨xs,h⟩ := walk_of_reaches w
  have e : rawStep Q 0 = some Q.dropLast := by simp [rawStep,c]
  obtain ⟨a,g⟩ := (w.trans (.call ⟨0,e⟩)).ranked r
  exact ⟨xs,a,⟨Q,h,c,g⟩,g⟩

/-! ## Two children of an unstable limit tape -/

/-- The data of a wrong answer: `A`, `B` are two children of `R` by rule 2, `X₁`, `X₂` their completed forms, and the successor tape `T`, longer than `A`, is met below both. -/
structure Clash (R A B X₁ X₂ Y₁ Y₂ T V : Pat) (i j n : ℕ) (ws : List ℕ) : Prop where
  goA : rawStep R i = some A
  goB : rawStep R j = some B
  caseA : Raw.case A = .M
  caseB : Raw.case B = .M
  doneA : M A = some X₁
  doneB : M B = some X₂
  size : 2 ≤ n ∧ n ≤ X₁.length ∧ n ≤ X₂.length ∧ A.length < n ∧ n ≤ B.length ∧ n ≤ T.length
  stepA : rawStep (X₁.take n) 0 = some Y₁
  stepB : rawStep (X₂.take n) 0 = some Y₂
  inA : T <+: Y₁
  inB : T <+: Y₂
  last : Raw.case T = .successor
  more : RawCallOrder.walk rawStep (X₁.take (n+1)) ws = some V ∧ n+1 ≤ X₁.length
  top : ∃ t, X₁.take n++[t] <+: V ∧ Raw.case (X₁.take n++[t]) = .successor
theorem reach_prefix (v : Valid P) (s : Stable P) (r : Ranked P) (d : D <+: P) (two : 2 ≤ D.length) : Reaches P D := by
  obtain ⟨_,h⟩ := hi_prefix v s r d two
  exact walk_reaches h.walk
/-- **What follows if the root has a rank.** There are two addresses of the same tape `T` for which the scan says "earlier";
and an address of a tape with a greater rank for which it also says "earlier" than an address of `T`. -/
theorem Clash.wrong (h : Clash R A B X₁ X₂ Y₁ Y₂ T V i j n ws) (v : Valid R) (r : Ranked R) :
    ∃ xs ys zs, ∃ a b : O, Names R xs a ∧ Names R ys a ∧ BOPath.earlier R xs ys = true ∧ Names R zs b ∧ a < b ∧ BOPath.earlier R zs ys = true := by
  obtain ⟨two,n1,n2,small,nB,nT⟩ := h.size
  have vA := raw_call_valid v h.goA
  have vB := raw_call_valid v h.goB
  have wA : Reaches R A := .call ⟨_,h.goA⟩
  have wB : Reaches R B := .call ⟨_,h.goB⟩
  have s1 := RawStableSweep.M_stabilizes vA h.doneA
  have s2 := RawStableSweep.M_stabilizes vB h.doneB
  have e1 : rawStep A 0 = some X₁ := by simp [rawStep,h.caseA,h.doneA]
  have e2 : rawStep B 0 = some X₂ := by simp [rawStep,h.caseB,h.doneB]
  have v1 := raw_call_valid vA e1
  have v2 := raw_call_valid vB e2
  have w1 : Reaches R X₁ := wA.trans (.call ⟨_,e1⟩)
  have w2 : Reaches R X₂ := wB.trans (.call ⟨_,e2⟩)
  -- the first `n` rows
  have p1 : (X₁.take n).length = n := by rw [List.length_take]; omega
  have p2 : (X₂.take n).length = n := by rw [List.length_take]; omega
  have u1 := reach_prefix v1 s1 (w1.ranked r) (List.take_prefix n X₁) (by omega)
  have vp1 := reaches_valid v1 u1
  have sp1 := stable_reaches v1 s1 u1
  have wy1 : Reaches (X₁.take n) T := (Reaches.call ⟨_,h.stepA⟩).trans
    (reach_prefix (raw_call_valid vp1 h.stepA) (raw_stable vp1 sp1 ⟨_,h.stepA⟩) (((w1.trans u1).trans (.call ⟨_,h.stepA⟩)).ranked r) h.inA (by omega))
  -- the address below `B`
  obtain ⟨us,g1⟩ := hi_prefix v2 s2 (w2.ranked r) (List.take_prefix n X₂) (by omega)
  have u2 := walk_reaches g1.walk
  have vp2 := reaches_valid v2 u2
  have sp2 := stable_reaches v2 s2 u2
  obtain ⟨vs,g2⟩ := hi_prefix (raw_call_valid vp2 h.stepB) (raw_stable vp2 sp2 ⟨_,h.stepB⟩) (((w2.trans u2).trans (.call ⟨_,h.stepB⟩)).ranked r) h.inB (by omega)
  have hi : Hi n B (0::(us++0::vs)) T := .cons e2 nB ((g1.mono (by omega)).trans (.cons h.stepB (by omega) (g2.mono nT)))
  -- the same tape below `A`
  obtain ⟨xs,x⟩ := walk_of_reaches (((.call ⟨_,e1⟩ : Reaches A X₁).trans u1).trans wy1)
  have eT : rawStep T 0 = some T.dropLast := by simp [rawStep,h.last]
  have wT : Reaches R T := (w1.trans u1).trans wy1
  obtain ⟨a,ha⟩ := (wT.trans (.call ⟨_,eT⟩)).ranked r
  -- a greater one below `A`
  obtain ⟨t,pre,ct⟩ := h.top
  have u3 := reach_prefix v1 s1 (w1.ranked r) (List.take_prefix (n+1) X₁) (by rw [List.length_take]; omega)
  have vp3 := reaches_valid v1 u3
  have sp3 := stable_reaches v1 s1 u3
  have u4 := walk_reaches h.more.1
  have wW := reach_prefix (reaches_valid vp3 u4) (stable_reaches vp3 sp3 u4) (((w1.trans u3).trans u4).ranked r) pre (by rw [List.length_append]; omega)
  obtain ⟨zs,z⟩ := walk_of_reaches ((((.call ⟨_,e1⟩ : Reaches A X₁).trans u3).trans u4).trans wW)
  have eW : rawStep (X₁.take n++[t]) 0 = some (X₁.take n) := by simp [rawStep,ct]
  obtain ⟨b,hb⟩ := (w1.trans u1).ranked r
  have less : a < b := by
    obtain ⟨ks,q⟩ := walk_of_reaches wy1
    obtain ⟨c,le,hc⟩ := DotConeDescent.rank_below_walk hb q
    have := hasRankRaw_unique hc (.succ h.last ha)
    rw [this] at le
    exact (Order.lt_succ a).trans_le le
  have cut : ∀ ts, BOPath.earlier R (i::ts) (j::(0::(us++0::vs))) = true := fun ts => by
    unfold BOPath.earlier
    rw [show (i::ts).length+(j::(0::(us++0::vs))).length = (ts.length+1+(0::(us++0::vs)).length)+1 by simp only [List.length_cons]; omega,BOPath.scan.eq_def]
    simp only [lt_irrefl,if_false,h.goA,h.goB,Option.getD_some]
    exact scan_high hi small _ (by omega)
  refine ⟨i::xs,j::(0::(us++0::vs)),i::zs,a,b,⟨T,by simp [RawCallOrder.walk,h.goA,x],h.last,ha⟩,⟨T,?_,h.last,ha⟩,cut xs,⟨X₁.take n++[t],by simp [RawCallOrder.walk,h.goA,z],ct,by rw [List.dropLast_concat]; exact hb⟩,less,cut zs⟩
  have := hi.walk
  simp only [RawCallOrder.walk,h.goB,Option.bind_some] at this ⊢
  exact this
theorem Clash.not_fit (h : Clash R A B X₁ X₂ Y₁ Y₂ T V i j n ws) (v : Valid R) : ¬ Fit R := by
  intro f
  obtain ⟨xs,ys,zs,a,b,p,q,s,_⟩ := h.wrong v f.ranked
  have key := f.lt (m:=number xs) (n:=number ys) (by rw [names,path_number]; exact p) (by rw [names,path_number]; exact q)
  rw [earlierAt,path_number,path_number] at key
  exact lt_irrefl _ (key.mp s)

/-! ## The two roots with five rows -/

def headF : Pat := base++[([0,1,2,3,4],2),([0,1,3,4,5],2)]
def rootF (c : ℕ) : Pat := headF++[([0,1,2,c,5,6],3)]

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

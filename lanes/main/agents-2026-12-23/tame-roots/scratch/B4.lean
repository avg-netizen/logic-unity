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

theorem clash_three : Clash (rootF 3) ((rawStep (rootF 3) 0).getD []) ((rawStep (rootF 3) 1).getD []) ((M ((rawStep (rootF 3) 0).getD [])).getD []) ((M ((rawStep (rootF 3) 1).getD [])).getD [])
    ((rawStep (((M ((rawStep (rootF 3) 0).getD [])).getD []).take 7) 0).getD []) ((rawStep (((M ((rawStep (rootF 3) 1).getD [])).getD []).take 7) 0).getD [])
    (((M ((rawStep (rootF 3) 0).getD [])).getD []).take 6++[sR 7])
    ((RawCallOrder.walk rawStep (((M ((rawStep (rootF 3) 0).getD [])).getD []).take 8) [0,0,0]).getD []) 0 1 7 [0,0,0] where
  goA := by decide +kernel
  goB := by decide +kernel
  caseA := by decide +kernel
  caseB := by decide +kernel
  doneA := by decide +kernel
  doneB := by decide +kernel
  size := by decide +kernel
  stepA := by decide +kernel
  stepB := by decide +kernel
  inA := by decide +kernel
  inB := by decide +kernel
  last := by decide +kernel
  more := by decide +kernel
  top := ⟨sR 8,by decide +kernel⟩
theorem clash_four : Clash (rootF 4) ((rawStep (rootF 4) 0).getD []) ((rawStep (rootF 4) 1).getD []) ((M ((rawStep (rootF 4) 0).getD [])).getD []) ((M ((rawStep (rootF 4) 1).getD [])).getD [])
    ((rawStep (((M ((rawStep (rootF 4) 0).getD [])).getD []).take 6) 0).getD []) ((rawStep (((M ((rawStep (rootF 4) 1).getD [])).getD []).take 6) 0).getD [])
    (((M ((rawStep (rootF 4) 0).getD [])).getD []).take 5++[sR 6])
    ((RawCallOrder.walk rawStep (((M ((rawStep (rootF 4) 0).getD [])).getD []).take 7) [0,0,0]).getD []) 0 1 6 [0,0,0] where
  goA := by decide +kernel
  goB := by decide +kernel
  caseA := by decide +kernel
  caseB := by decide +kernel
  doneA := by decide +kernel
  doneB := by decide +kernel
  size := by decide +kernel
  stepA := by decide +kernel
  stepB := by decide +kernel
  inA := by decide +kernel
  inB := by decide +kernel
  last := by decide +kernel
  more := by decide +kernel
  top := ⟨sR 7,by decide +kernel⟩
theorem rootF_valid : Valid (rootF 3) ∧ Valid (rootF 4) := ⟨valid_iff_syntax.mpr (by decide +kernel),valid_iff_syntax.mpr (by decide +kernel)⟩
/-- **Two roots with five rows where the comparison is not the order of ranks**: without the question whether they have a rank, for `Fit` contains that they have one. -/
theorem five_not_fit : ¬ Fit (rootF 3) ∧ ¬ Fit (rootF 4) := ⟨clash_three.not_fit rootF_valid.1,clash_four.not_fit rootF_valid.2⟩

/-! ## Rows of five entries -/

/-- No row with five entries. -/
def NoFive (P : Pat) : Prop := ∀ r ∈ P, r.1.length ≠ 5
theorem copied_rows (e : copied P = some Q) : ∃ t l L, P.getLast? = some (t,l) ∧ Q = P.dropLast++L ∧
    List.Forall₂ (fun (r s : Row × ℕ) => ap r.1 t l = some s.1 ∧ s.2 = r.2) ((P.drop (fromEnd t (l+2)-1)).take (fromEnd t (l+1)-fromEnd t (l+2))) L := by
  unfold copied at e
  split at e
  · cases e
  split at e
  · cases e
  rename_i t l g
  unfold copiedWith at e
  split at e
  · cases e
  obtain ⟨L,q,rfl⟩ := Option.map_eq_some_iff.mp e
  refine ⟨t,l,L,g,rfl,(optMap_rel _ q).imp fun r s h => ?_⟩
  obtain ⟨u,h',rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨h',rfl⟩
theorem forall2_right {α β : Type} {p : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ p l l') : ∀ y ∈ l', ∃ x ∈ l, p x y := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,a⟩
    · obtain ⟨x,m,q⟩ := ih y m; exact ⟨x,List.mem_cons_of_mem _ m,q⟩
theorem NoFive.copied (h : NoFive P) (e : copied P = some Q) : NoFive Q := by
  obtain ⟨t,l,L,_,rfl,f⟩ := copied_rows e
  intro r m
  rcases List.mem_append.mp m with m|m
  · exact h r (List.dropLast_subset _ m)
  · obtain ⟨s,ms,q,_⟩ := forall2_right f r m
    exact ap_length q ▸ h s (List.mem_of_mem_drop (List.mem_of_mem_take ms))
/-- A row with five entries whose completion adds an entry: row `s[2]` has its third entry from the end above `s[1]`. -/
def Grows (P : Pat) (r : Row × ℕ) : Prop := r.2 = 2 ∧ r.1.getD 1 0 < fromEnd (P.getD (r.1.getD 2 0-1) ([],0)).1 3
def AllGrow (P : Pat) : Prop := ∀ r ∈ P, r.1.length = 5 → Grows P r
theorem comp_len {T : List ℕ} (pre : ∃ s l, X[n]? = some (s,l) ∧ l < s.length ∧ 5 ≤ s.length ∧ (s.length = 5 → T ≠ [])) (rest : ∀ r ∈ X.drop (n+1), r.1.length ≠ 5) :
    (comp X (n+1) T).take n = X.take n ∧ ∀ r ∈ (comp X (n+1) T).drop n, r.1.length ≠ 5 := by
  obtain ⟨s,l,e,ls,s5,ne⟩ := pre
  have ln : n < X.length := (List.getElem?_eq_some_iff.mp e).1
  have tl : (X.take n).length = n := by rw [List.length_take]; omega
  unfold comp
  dsimp only
  rw [Nat.add_sub_cancel,e,List.length_insertionSort]
  by_cases z : T.length = 0
  · rw [if_pos z]
    refine ⟨rfl,fun r m => ?_⟩
    rw [List.drop_eq_getElem_cons ln] at m
    rcases List.mem_cons.mp m with rfl|m
    · rw [(List.getElem?_eq_some_iff.mp e).2]
      exact fun h => ne h (List.length_eq_zero_iff.mp z)
    · exact rest r m
  rw [if_neg z]
  dsimp only
  rw [List.append_assoc,List.append_assoc,List.take_left' tl,List.drop_left' tl]
  refine ⟨rfl,fun r m => ?_⟩
  rcases List.mem_append.mp m with m|m
  · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    have := List.mem_range.mp mq
    simp only [List.length_append,List.length_take,List.length_dropLast,List.length_drop,List.length_range',List.length_insertionSort]
    omega
  rcases List.mem_append.mp m with m|m
  · rw [List.mem_singleton.mp m]
    simp only [List.length_append,List.length_take,List.length_dropLast,List.length_drop,List.length_range',List.length_insertionSort]
    omega
  · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    rw [List.length_map]; exact rest q mq
theorem chain_ne {lo x f : ℕ} (h1 : lo < x) (h2 : lo < fromEnd (P.getD (x-1) ([],0)).1 3) (f2 : 2 ≤ f) : ((chainXs P lo f x).drop 1).dropLast ≠ [] := by
  obtain ⟨f,rfl⟩ : ∃ k, f = k+2 := ⟨f-2,by omega⟩
  rw [chainXs,if_pos h1,chainXs,if_pos h2]
  have : chainXs P lo f (fromEnd (P.getD (fromEnd (P.getD (x-1) ([],0)).1 3-1) ([],0)).1 3) ≠ [] := by
    cases f with
    | zero => simp [chainXs]
    | succ f => rw [chainXs]; split <;> simp
  intro e
  have := congrArg List.length e
  simp only [List.drop_succ_cons,List.drop_zero,List.length_dropLast,List.length_cons,List.length_nil] at this
  have := List.length_pos_iff.mpr ‹chainXs P lo f _ ≠ []›
  omega
theorem getD_take {α : Type} {l l' : List α} {d : α} (h : l.take n = l'.take n) (i : ℕ) (g : i < n) : l.getD i d = l'.getD i d := by
  have := congrArg (·[i]?) h
  simp only [List.getElem?_take,if_pos g] at this
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,this]
/-- **Completion leaves no row with five entries**, if every such row grows. -/
theorem completed_noFive (v : Valid P) (g : AllGrow P) : NoFive (completed P) := by
  have key : ∀ n, n ≤ P.length → ∀ X : Pat, X.take n = P.take n → (∀ r ∈ X.drop n, r.1.length ≠ 5) →
      NoFive (((List.range n).reverse.filter fun j => suitable (P.getD j ([],0)).1).foldl (fun X j => fullcomp X (j+1)) X) := by
    intro n
    induction n with
    | zero => intro _ X _ h; simpa [NoFive] using h
    | succ n ih =>
      intro l X e h
      have eX : X[n]? = some P[n] := by
        have := congrArg (·[n]?) e
        simp only [List.getElem?_take,if_pos (Nat.lt_succ_self n),List.getElem?_eq_getElem (show n < P.length by omega)] at this
        exact this
      have nX : n < X.length := (List.getElem?_eq_some_iff.mp eX).1
      have e' : X.take n = P.take n := by
        have := congrArg (List.take n) e
        rwa [List.take_take,List.take_take,Nat.min_eq_left (by omega)] at this
      rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.filter_cons]
      have row := v.rows n (by omega)
      have gr : P.getD n ([],0) = P[n] := List.getD_eq_getElem _ _ (show n < P.length by omega)
      rw [gr]
      by_cases s : suitable P[n].1 = true
      · rw [if_pos s,List.foldl_cons]
        have s5 : 5 ≤ P[n].1.length := by
          simp only [suitable,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at s; omega
        have c := comp_len (X:=X) (n:=n) (T:=((chainXs X (P[n].1.getD (P[n].2-1) 0) (P[n].1.getD P[n].2 0) (P[n].1.getD P[n].2 0)).drop 1).dropLast)
          ⟨P[n].1,P[n].2,eX,by have := row.step_fits; omega,s5,fun five => by
            obtain ⟨g1,g2⟩ := g P[n] (List.getElem_mem _) five
            rw [g1]
            have inc := row.increasing
            have own := row.own
            generalize P[n] = r at five g1 g2 inc own
            obtain ⟨t,q⟩ := r
            dsimp only at five g1 g2 inc own ⊢
            match t,five with
            | [t0,t1,t2,t3,t4],_ =>
              simp [RawOrderedCopy.Increasing,fromEnd] at inc own g2 ⊢
              have := chain_ne (P:=X) (lo:=t1) (x:=t2) (f:=t2) (by omega) (by
                rw [getD_take e' (t2-1) (by omega)]
                simpa [fromEnd] using g2) (by omega)
              simpa using this⟩ h
        have fc : fullcomp X (n+1) = comp X (n+1) ((chainXs X (P[n].1.getD (P[n].2-1) 0) (P[n].1.getD P[n].2 0) (P[n].1.getD P[n].2 0)).drop 1).dropLast := by
          unfold fullcomp
          rw [Nat.add_sub_cancel,eX]
        rw [fc]
        exact ih (by omega) _ (c.1.trans e') c.2
      · rw [if_neg s]
        refine ih (by omega) X e' fun r m => ?_
        rw [List.drop_eq_getElem_cons nX] at m
        rcases List.mem_cons.mp m with rfl|m
        · rw [(List.getElem?_eq_some_iff.mp eX).2]
          intro five
          exact s (by simp [suitable,five])
        · exact h r m
  have := key P.length le_rfl P rfl (by simp)
  exact this

theorem five_entries {r : Row × ℕ} (ra : RowAt n r) (h : r.1.length = 5) : fromEnd r.1 4 = r.1.getD 1 0 ∧ fromEnd r.1 3 = r.1.getD 2 0 ∧ r.2 = 2 ∧ r.1.getD 1 0 < r.1.getD 2 0 ∧ r.1.getD 2 0 < n ∧ 2 ≤ r.1.getD 2 0 := by
  have inc := ra.increasing
  have own := ra.own
  have st := ra.step
  obtain ⟨t,q⟩ := r
  dsimp only at h
  match t,h with
  | [t0,t1,t2,t3,t4],_ =>
    simp [RawOrderedCopy.Increasing,fromEnd,StepAllowed] at inc own st ⊢
    omega
/-- **Copying keeps "every row with five entries grows"**, for a last row with three entries and for one that copies from row 1 or 2 on. -/
theorem AllGrow.copied (v : Valid P) (big : 2 < P.length) (g : AllGrow P) {r₀ : Row × ℕ} (last : P.getLast? = some r₀) (cond : r₀.1.length = 3 ∨ cutLo r₀ ≤ 2) (e : copied P = some Q) : AllGrow Q := by
  obtain ⟨t,l,L,g0,rfl,f⟩ := copied_rows e
  obtain rfl := Option.some.inj (last.symm.trans g0)
  have tag : RowAt P.length (t,l) := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
    have := v.rows (P.length-1) (by omega)
    rw [Option.some.inj last,show P.length-1+1 = P.length by omega] at this
    exact this
  have f : List.Forall₂ (fun (r s : Row × ℕ) => ap r.1 t l = some s.1 ∧ s.2 = r.2) (spanRows P (t,l)) L := f
  have sp := f.length_eq
  have cu := cuts tag
  have dl : P.dropLast.length = P.length-1 := List.length_dropLast
  have old : ∀ x, x < P.length-1 → ∀ D : Pat, (P.dropLast++D).getD x ([],0) = P.getD x ([],0) := fun x hx D => by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),List.getElem?_dropLast,if_pos hx,← List.getD_eq_getElem?_getD]
  intro r m five
  rcases List.mem_append.mp m with m|m
  · obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
    rw [dl] at hi
    have em : P.dropLast[i] = P[i]'(by omega) := List.getElem_dropLast ..
    rw [em] at five ⊢
    obtain ⟨_,_,s2,_,lt,_⟩ := five_entries (v.rows i (by omega)) five
    refine ⟨s2,?_⟩
    rw [old _ (by omega)]
    exact (g _ (List.getElem_mem _) five).2
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
  have hs : j < (spanRows P (t,l)).length := sp ▸ hj
  obtain ⟨c1,c2⟩ := f.get hs hj
  obtain ⟨hp,es⟩ := span_get j hs
  change ap (spanRows P (t,l))[j].1 t l = some L[j].1 at c1
  change L[j].2 = (spanRows P (t,l))[j].2 at c2
  rw [es] at c1 c2
  have len := ap_length c1
  have row := v.rows _ hp
  obtain ⟨q4,q3,s2,lt,bound,x2⟩ := five_entries row (len.trans five)
  have g2 := (g _ (List.getElem_mem hp) (len.trans five)).2
  rw [← q3] at lt bound x2 g2
  rw [← q4] at lt g2
  refine ⟨c2.trans s2,?_⟩
  have z4 : L[j].1.getD 1 0 = fromEnd L[j].1 4 := by unfold fromEnd; rw [five]
  have z3 : L[j].1.getD 2 0 = fromEnd L[j].1 3 := by unfold fromEnd; rw [five]
  rw [z3,z4]
  have a4 := ap_fromEnd c1 (j:=4) (by omega) (by omega)
  have a3 := ap_fromEnd c1 (j:=3) (by omega) (by omega)
  have fit := tag.step_fits
  have pos := tag.step_pos
  dsimp only at fit pos
  have own : fromEnd t 2 = P.length := tag.own
  generalize hx : fromEnd (P[cutLo (t,l)-1+j]).1 3 = x at *
  generalize fromEnd (P[cutLo (t,l)-1+j]).1 4 = lo at *
  generalize fromEnd L[j].1 3 = y at *
  generalize fromEnd L[j].1 4 = lo' at *
  by_cases ax : cutLo (t,l) ≤ x
  · -- the row named by the middle entry is copied too
    have pc : 1 ≤ cutLo (t,l) := by
      by_contra h0
      have : (spanRows P (t,l)).length ≤ _ := List.length_take_le ..
      unfold Raw.copied at e
      rw [if_neg (by omega),last] at e
      dsimp only at e
      unfold copiedWith at e
      rw [if_pos (.inr (by unfold cutLo at h0; dsimp only at h0; omega))] at e
      cases e
    have hx' : x < cutHi (t,l) := by
      rw [span_length pc cu.2] at hs
      omega
    have ey := entry_affine tag.increasing fit ax hx'.le
    rw [a3,own] at ey
    have ey : y = P.length+x-cutLo (t,l) := Option.some.inj ey
    have hk : x-cutLo (t,l) < (spanRows P (t,l)).length := by rw [span_length pc cu.2]; omega
    have hk' : x-cutLo (t,l) < L.length := sp ▸ hk
    obtain ⟨d1,_⟩ := f.get hk hk'
    obtain ⟨hp',es'⟩ := span_get _ hk
    change ap (spanRows P (t,l))[x-cutLo (t,l)].1 t l = some L[x-cutLo (t,l)].1 at d1
    rw [es'] at d1
    have d3 := ap_fromEnd d1 (j:=3) (by omega) (v.rows _ hp').nontrivial
    have at1 : (P.dropLast++L).getD (y-1) ([],0) = L[x-cutLo (t,l)] := by
      have : y-1 = P.dropLast.length+(x-cutLo (t,l)) := by rw [dl]; omega
      rw [this,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem hk',Option.getD_some]
    rw [at1]
    rw [List.getD_eq_getElem _ _ (show x-1 < P.length by omega)] at g2
    have same : P[cutLo (t,l)-1+(x-cutLo (t,l))] = P[x-1] := by congr 1; omega
    rw [same] at d3
    exact RawOrderedCopy.apEntry_strict tag.increasing pos fit g2 a4 d3
  · -- a last row with three entries, and the entries below the cut stay
    have t3 : t.length = 3 := cond.resolve_right (by omega)
    have l1 : l = 1 := by omega
    subst l1
    have hd : cutLo (t,1) = t.headD 0 := by
      unfold cutLo fromEnd
      rw [RawOrderedCopy.head_getD]; dsimp only; rw [t3]
    rw [hd] at ax
    have keep : ∀ w w', w < t.headD 0 → apEntry t 1 w = some w' → w' = w := fun w w' hw h => by
      unfold apEntry at h
      split at h
      · cases h
      · exact (Option.some.inj h).symm
    rw [keep _ _ (by omega) a3,keep _ _ (by omega) a4,old _ (by unfold cutLo at hd cu; dsimp only at hd cu; omega)]
    exact g2

/-- The last row is `(0,1,p,n,n+1)/2` with `p` at least 3. -/
def LowLast (P : Pat) : Prop := ∃ p, 3 ≤ p ∧ P.getLast? = some ([0,1,p,P.length,P.length+1],2)
theorem Estep_low (v : Valid P) (g : AllGrow P) (w : LowLast P) (a3 : 3 ≤ i) (ai : i ≤ P.length) (e : Estep i P = some Q) : Valid Q ∧ AllGrow Q ∧ LowLast Q ∧ i ≤ Q.length := by
  obtain ⟨Q',e',vQ,lQ⟩ := estep_total v (by omega) ai
  obtain rfl := Option.some.inj (e'.symm.trans e)
  have ra : RowAt (P.length+1) (expansionTag i P.length) := expansionTag_at ai
  have v' : Valid (P++[expansionTag i P.length]) := valid_snoc v ra
  have g' : AllGrow (P++[expansionTag i P.length]) := by
    intro r m five
    rcases List.mem_append.mp m with m|m
    · obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem m
      obtain ⟨_,_,s2,_,lt,_⟩ := five_entries (v.rows k hk) five
      refine ⟨s2,?_⟩
      have same : (P++[expansionTag i P.length]).getD (P[k].1.getD 2 0-1) ([],0) = P.getD (P[k].1.getD 2 0-1) ([],0) := by
        rw [List.getD_eq_getElem?_getD (l:=P++_),List.getElem?_append_left (by omega),← List.getD_eq_getElem?_getD]
      rw [same]
      exact (g _ m five).2
    · rw [List.mem_singleton.mp m] at five; simp [expansionTag] at five
  have b := v.base_len
  refine ⟨vQ,g'.copied v' (by rw [List.length_append,List.length_singleton]; omega) List.getLast?_concat (.inl rfl) e,?_,by omega⟩
  obtain ⟨p,p3,l⟩ := w
  obtain ⟨t,q,L,l0,rfl,f⟩ := copied_rows e
  rw [List.getLast?_concat] at l0
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj l0)
  rw [show fromEnd [i,P.length+1,P.length+2] (1+2) = i from rfl,show fromEnd [i,P.length+1,P.length+2] (1+1) = P.length+1 from rfl] at f
  have span : ((P++[(([i,P.length+1,P.length+2] : Row),1)]).drop (i-1)).take (P.length+1-i) = P.drop (i-1) := by
    rw [List.drop_append_of_le_length (by omega),List.take_left' (by rw [List.length_drop]; omega)]
  rw [span] at f
  have dn : P.drop (i-1) ≠ [] := by simp; omega
  have Ln : L ≠ [] := by rintro rfl; exact dn (List.forall₂_nil_right_iff.mp f)
  have rel : ap (P.drop (i-1)).getLast?.get!.1 [i,P.length+1,P.length+2] 1 = some (L.getLast Ln).1 ∧ (L.getLast Ln).2 = (P.drop (i-1)).getLast?.get!.2 := by
    have le := f.length_eq
    have h1 : (P.drop (i-1)).length-1 < (P.drop (i-1)).length := by have := List.length_pos_iff.mpr dn; omega
    have := f.get h1 (by omega)
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem h1,Option.get!_some,List.getLast_eq_getElem]
    simp only [List.get_eq_getElem] at this
    have e2 : L[L.length-1]'(by omega) = L[(P.drop (i-1)).length-1]'(by omega) := by congr 1; omega
    rw [e2]; exact this
  have dl : (P.drop (i-1)).getLast? = P.getLast? := by rw [List.getLast?_drop,if_neg (by omega)]
  rw [dl,l,Option.get!_some] at rel
  obtain ⟨d,hd⟩ : ∃ d, P.length+1 = i+d := ⟨P.length+1-i,by omega⟩
  rw [show P.length+2 = i+d+1 by omega,hd] at rel
  rw [ap_shift (by omega) (by
    have pl : p < P.length := by
      have := v.rows (P.length-1) (by omega)
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at l
      rw [Option.some.inj l] at this
      have inc := this.increasing
      simp [RawOrderedCopy.Increasing] at inc
      omega
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega)] at rel
  have r1 := Option.some.inj rel.1
  have Lq : (L.getLast Ln) = ((L.getLast Ln).1,(L.getLast Ln).2) := rfl
  refine ⟨Raw.sh i d p,by unfold Raw.sh; split <;> omega,?_⟩
  rw [List.getLast?_append_of_ne_nil _ Ln,List.getLast?_eq_getLast_of_ne_nil Ln,Lq,← r1,rel.2,lQ]
  simp only [List.map_cons,List.map_nil,Option.some.injEq,Prod.mk.injEq,and_true,List.cons.injEq]
  refine ⟨by unfold Raw.sh; rw [if_pos (by omega)],by unfold Raw.sh; rw [if_pos (by omega)],trivial,?_,?_⟩
  · unfold Raw.sh; rw [if_neg (by omega)]; omega
  · unfold Raw.sh; rw [if_neg (by omega)]; omega
theorem Eiter_low : ∀ (m : ℕ) {P Q : Pat}, Valid P → AllGrow P → LowLast P → 3 ≤ i → i ≤ P.length → Eiter i m P = some Q → Valid Q ∧ AllGrow Q ∧ LowLast Q
  | 0,P,Q,v,g,w,a3,ai,e => by obtain rfl := Option.some.inj e; exact ⟨v,g,w⟩
  | m+1,P,Q,v,g,w,a3,ai,e => by
    obtain ⟨R,e1,e2⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨v',g',w',l'⟩ := Estep_low v g w a3 ai e1
    exact Eiter_low m v' g' w' a3 l' e2
/-- Such a tape is transient. -/
theorem LowLast.case (v : Valid P) (w : LowLast P) : Raw.case P = .M := by
  obtain ⟨p,p3,l⟩ := w
  have b := v.base_len
  have ne : P.length ≠ 2 := by
    intro h
    have := v.starts.eq_of_length (by rw [h]; rfl)
    rw [← this] at l
    simp [base] at l
  have tag : RowAt P.length ([0,1,p,P.length,P.length+1],2) := by
    have := v.rows (P.length-1) (by omega)
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at l
    rw [Option.some.inj l,show P.length-1+1 = P.length by omega] at this
    exact this
  have pl : p < P.length := by have inc := tag.increasing; simp [RawOrderedCopy.Increasing] at inc; omega
  have some : Raw.copied P ≠ none := by
    unfold Raw.copied
    rw [if_neg ne,l]
    dsimp only
    unfold copiedWith
    rw [show fromEnd [0,1,p,P.length,P.length+1] (2+2) = 1 from rfl,show fromEnd [0,1,p,P.length,P.length+1] (2+1) = p from rfl,if_neg (by simp)]
    obtain ⟨C,hC⟩ := optMap_total (fun r : Row × ℕ => (ap r.1 [0,1,p,P.length,P.length+1] 2).map (fun s => (s,r.2))) (s:=(P.drop (1-1)).take (p-1)) fun r m => by
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem m
      have hk' := hk
      rw [List.length_take,List.length_drop] at hk'
      rw [List.getElem_take,List.getElem_drop]
      have row := v.rows (1-1+k) (by omega)
      have run : ∀ x ∈ (P[1-1+k]'(by omega)).1, ∃ y, apEntry [0,1,p,P.length,P.length+1] 2 x = some y := by
        intro x mx
        have up := row.entry_le mx
        unfold apEntry
        rw [show fromEnd [0,1,p,P.length,P.length+1] (2+1) = p from rfl,show fromEnd [0,1,p,P.length,P.length+1] (2+2) = 1 from rfl,if_neg (by omega),if_neg (by simp)]
        by_cases x0 : x < 1
        · obtain rfl : x = 0 := by omega
          rw [if_pos (by omega),if_pos (by simp)]; exact ⟨_,rfl⟩
        · rw [if_neg x0]; exact ⟨_,rfl⟩
      obtain ⟨Y,hY⟩ := optMap_total _ run
      refine ⟨(Y,(P[1-1+k]'(by omega)).2),?_⟩
      unfold ap
      rw [if_neg (by simp [fromEnd]),hY]; rfl
    rw [hC]; simp
  unfold Raw.case
  rw [if_neg ne,if_neg some]
  unfold kind
  rw [if_neg ne,l]
  dsimp only
  rw [if_neg (by simp),if_neg (by simp; omega)]

/-! ## Cones without successor tapes -/

theorem NoFive.completed (v : Valid P) (h : NoFive P) : NoFive (completed P) := completed_noFive v fun r m five => absurd five (h r m)
theorem M_eq : M P = (Raw.copied P).map completed := rfl
theorem NoFive.estep (h : NoFive P) (e : Estep i P = some Q) : NoFive Q := by
  refine NoFive.copied (fun r m => ?_) e
  rcases List.mem_append.mp m with m|m
  · exact h r m
  · rw [List.mem_singleton.mp m]; simp
theorem NoFive.eiter : ∀ (m : ℕ) {P Q : Pat}, NoFive P → Eiter i m P = some Q → NoFive Q
  | 0,P,Q,h,e => by obtain rfl := Option.some.inj e; exact h
  | m+1,P,Q,h,e => by
    obtain ⟨R,e1,e2⟩ := Option.bind_eq_some_iff.mp e
    exact NoFive.eiter m (h.estep e1) e2
theorem NoFive.move (v : Valid P) (h : NoFive P) (e : M P = some Q) : NoFive Q := by
  rw [M_eq] at e
  obtain ⟨C,c,rfl⟩ := Option.map_eq_some_iff.mp e
  exact (h.copied c).completed (copied_valid v c)
theorem NoFive.step (v : Valid P) (h : NoFive P) (e : rawStep P i = some Q) : NoFive Q := by
  have dr : NoFive P.dropLast := fun r m => h r (List.dropLast_subset _ m)
  cases c : Raw.case P with
  | zero => simp [rawStep,c] at e
  | del | successor => simp [rawStep,c] at e; exact e.2 ▸ dr
  | M => simp [rawStep,c] at e; exact h.move v e.2
  | limit =>
    simp [rawStep,c] at e
    unfold E at e
    split at e
    · cases e
    · exact dr.eiter _ e
theorem NoFive.reaches (v : Valid P) (h : NoFive P) (w : Reaches P Q) : NoFive Q := by
  induction w with
  | refl => exact h
  | tail _ e ih => obtain ⟨i,e⟩ := e; exact ih (raw_call_valid v e) (h.step v e)
theorem successor_five (c : Raw.case P = .successor) : ∃ r ∈ P, r.1.length = 5 ∧ r.1.take 3 = [0,1,2] := by
  unfold Raw.case at c
  split at c
  · cases c
  split at c
  · cases c
  unfold kind at c
  split at c
  · cases c
  split at c
  · cases c
  · rename_i t l e
    split at c
    · cases c
    · split at c
      · rename_i h; exact ⟨(t,l),List.mem_of_getLast? e,h.2,h.1⟩
      · cases c
/-- **A valid tape without a row of five entries reaches no successor tape**, ranked or not. -/
theorem noFive_free (v : Valid P) (h : NoFive P) (w : Reaches P Q) : Raw.case Q ≠ .successor := fun c => by
  obtain ⟨r,m,five,_⟩ := successor_five c
  exact h.reaches v w r m five
/-- **The first call of a limit tape.** If each row of five entries above its last row grows and the row before the last is `(0,1,p,n,n+1)/2` with `p ≥ 3`, then no successor tape is reached. -/
theorem limit_free (v : Valid P) (c : Raw.case P = .limit) (g : AllGrow P.dropLast) (l : LowLast P.dropLast) (w : Reaches P Q) : Raw.case Q ≠ .successor := by
  rcases Relation.ReflTransGen.cases_tail w with h|⟨S,w,j,e⟩
  · rw [← h,c]; decide
  have e : E P (j+1) = some S := by simpa [rawStep,c] using e
  obtain ⟨r,l1,_,l3⟩ := limit_terminal v c
  obtain ⟨t,q,l2,l6,l0⟩ := limit_last c
  obtain rfl := Option.some.inj (l1.symm.trans l2)
  have size := case_nonzero_size v (by rw [c]; decide)
  have a3 : 3 ≤ fromEnd t 3 := by
    have row := v.rows (P.length-1) (by omega)
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at l1
    rw [Option.some.inj l1] at row
    have inc := row.increasing
    match t,l6 with
    | [x0,x1,x2,x3,x4,x5],_ =>
      simp [RawOrderedCopy.Increasing,fromEnd] at inc l0 ⊢
      omega
  unfold E at e
  rw [l1] at e
  obtain ⟨vS,gS,lS⟩ := Eiter_low (j+1) (v.dropLast size) g l a3 l3 e
  have cS := lS.case vS
  rcases Relation.ReflTransGen.cases_tail w with h|⟨C,w,k,e'⟩
  · rw [← h,cS]; decide
  have eM : M S = some C := (show k = 0 ∧ M S = some C by simpa [rawStep,cS] using e').2
  have vC := raw_call_valid vS e'
  rw [M_eq] at eM
  obtain ⟨D,d,rfl⟩ := Option.map_eq_some_iff.mp eM
  have sS := case_nonzero_size vS (by rw [cS]; decide)
  obtain ⟨p,p3,lp⟩ := lS
  exact noFive_free vC (completed_noFive (copied_valid vS d) (gS.copied vS sS lp (.inr (by simp [cutLo,fromEnd])) d)) w


/-! ## The eight roots with five rows -/

/-- Row 3 of six of the eight roots. -/
def threeF : List (Row × ℕ) := [([2,3,4],1),([0,2,3,4],1),([1,2,3,4],1)]
def rootG (r : Row × ℕ) (c : ℕ) : Pat := base++[r,([0,1,3,4,5],2),([0,1,2,c,5,6],3)]
def growB (P : Pat) : Bool := P.all fun r => decide (r.1.length = 5 → r.2 = 2 ∧ r.1.getD 1 0 < fromEnd (P.getD (r.1.getD 2 0-1) ([],0)).1 3)
theorem growB_iff : growB P = true ↔ AllGrow P := by simp only [growB,List.all_eq_true,decide_eq_true_eq]; rfl
/-- **Six of the eight roots reach no successor tape**: they have no names at all. -/
theorem six_free : ∀ r ∈ threeF, ∀ c ∈ [3,4], ∀ Q, Reaches (rootG r c) Q → Raw.case Q ≠ .successor := by
  have key : ∀ r ∈ threeF, ∀ c ∈ [3,4], OmegaLinedSeeds.patternSyntax (rootG r c) = true ∧ Raw.case (rootG r c) = .limit ∧ growB (rootG r c).dropLast = true ∧
      (rootG r c).dropLast.getLast? = some ([0,1,3,(rootG r c).dropLast.length,(rootG r c).dropLast.length+1],2) := by decide +kernel
  intro r hr c hc Q w
  obtain ⟨k1,k2,k3,k4⟩ := key r hr c hc
  exact limit_free (valid_iff_syntax.mpr k1) k2 (growB_iff.mp k3) ⟨3,le_rfl,k4⟩ w
/-- Without names the scan has nothing to compare. -/
theorem Fit.free (r : Ranked P) (h : ∀ Q, Reaches P Q → Raw.case Q ≠ .successor) : Fit P := by
  refine ⟨r,fun {m n a b} t _ => ?_⟩
  obtain ⟨Q,w,c,_⟩ := t
  exact absurd c (h Q (walk_reaches w))
/-- The eight roots. -/
def eightF : List Pat := [rootF 3,rootF 4]++threeF.flatMap fun r => [rootG r 3,rootG r 4]
/-- **All valid tapes with at most five rows**: the test fails on the eight roots and on no other. -/
theorem eight_iff (v : Valid P) (l : P.length ≤ 5) : tameB P.length P = false ↔ P ∈ eightF := by
  have run : ∀ k ∈ [0,1,2,3], ∀ P ∈ tapes k, (tameB P.length P == !decide (P ∈ eightF)) = true := by decide +kernel
  have b := v.base_len
  have m : P ∈ tapes (P.length-2) := (tapes_iff _ P).mpr ⟨v,by omega⟩
  have := run (P.length-2) (by simp; omega) P m
  rw [beq_iff_eq] at this
  rw [this]; simp
/-- **All roots with at most five rows.** For a valid ranked root with at most five rows the scan of A-R2022 orders the names as their ranks, and the canonical names are the ordinals below the rank, if and only if
the root is not one of `rootF 3`, `rootF 4`. Whether these two have a rank is not said. -/
theorem five_iff (v : Valid P) (r : Ranked P) (l : P.length ≤ 5) : Fit P ↔ P ≠ rootF 3 ∧ P ≠ rootF 4 := by
  constructor
  · intro f
    exact ⟨fun e => five_not_fit.1 (e ▸ f),fun e => five_not_fit.2 (e ▸ f)⟩
  rintro ⟨n3,n4⟩
  cases t : tameB P.length P with
  | true => exact (Tried.mk v r t).fit
  | false =>
    have m := (eight_iff v l).mp t
    simp only [eightF,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,n3,n4,false_or,List.mem_flatMap] at m
    obtain ⟨q,hq,e⟩ := m
    refine .free r fun Q w => ?_
    rcases e with rfl|rfl
    · exact six_free q hq 3 (by simp) Q w
    · exact six_free q hq 4 (by simp) Q w
/-- With at most four rows there is no exception. -/
theorem four_fit (v : Valid P) (r : Ranked P) (l : P.length ≤ 4) : Fit P :=
  (five_iff v r (by omega)).mpr ⟨fun e => by rw [e] at l; exact absurd l (by decide),fun e => by rw [e] at l; exact absurd l (by decide)⟩
/-- **What a rank of one of the two roots would mean**: a root with five rows with two addresses of one tape that the scan calls earlier, and an address of a greater rank that it calls earlier than a smaller one. -/
theorem five_wrong (h : P = rootF 3 ∨ P = rootF 4) (r : Ranked P) :
    ∃ xs ys zs, ∃ a b : O, Names P xs a ∧ Names P ys a ∧ BOPath.earlier P xs ys = true ∧ Names P zs b ∧ a < b ∧ BOPath.earlier P zs ys = true := by
  rcases h with rfl|rfl
  · exact clash_three.wrong rootF_valid.1 r
  · exact clash_four.wrong rootF_valid.2 r
/-- **The least number of rows with an exception**: six, if neither of the two roots has a rank; five, if one has. -/
theorem least_rows : (∃ P, Valid P ∧ Ranked P ∧ P.length = 5 ∧ ¬ Fit P) ↔ Ranked (rootF 3) ∨ Ranked (rootF 4) := by
  constructor
  · rintro ⟨P,v,r,l,f⟩
    by_contra h
    rw [not_or] at h
    exact f ((five_iff v r l.le).mpr ⟨fun e => h.1 (e ▸ r),fun e => h.2 (e ▸ r)⟩)
  · rintro (r|r)
    · exact ⟨_,rootF_valid.1,r,by decide,five_not_fit.1⟩
    · exact ⟨_,rootF_valid.2,r,by decide,five_not_fit.2⟩

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

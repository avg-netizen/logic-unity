import LogicUnity.CrossRepo.RoadCrossRootBasesUnstCone

/-!
# The canonical names of A-R2022 for roots with finitely many unstable tapes

* `Fit P`: ranked, and the scan orders the names of `P` as their ranks. All statements of A-R2022 on `good`, `canon` and the order of the accepted names follow from this alone (`Fit.exact`, `Fit.iso`, `Fit.exact_type`, `Fit.exact_pos`).
* `Tried P`: valid, ranked, `tameB P.length P = true`. **`Tried.iso`**, `Tried.exact`, `Tried.exact_type`: the same programs, the same statements. `Tried.stable`: the stable roots are an instance, with the same values (`Tried.val_stable`).
* **`tameP_pr`**: the test is primitive recursive; `canonical_uniform`: test, names and scan together.
* `limR_not_fit`: the root of `stable_needed` is not `Fit`.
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

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

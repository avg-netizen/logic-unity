import LogicUnity.CrossRepo.RoadCrossRootOpsNamTape

/-!
# CROSS-ROOT: additive parts of canonical names

* `leadP a`: the largest additively indecomposable name `≤ a` (`ord_headP`: ω^(log a)), read from the first digit block of the name; `leadP 0 = 0`.
* `Indec a`: decided by `leadP`. **`indec_iff`**: `a ≠ 0` and `b + a = a` for all `b < a`. `indec_pow`: the ordinal is a power of ω.
* **`parts a`**: the non-increasing list of the parts. **`parts_unique`**: it is the only non-increasing list of indecomposable names with sum `a`.
* **`lt_cnt`**: `a < b` exactly if at the largest part with different multiplicities `b` has more.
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
variable {x y : O}

namespace CNam
variable {a b c p q : CNam} {l m : List CNam}

/-! ## The first part -/

/-- The name of the first digit block. -/
def headR (f : ℕ) (i : CutAddr) : Option CutAddr :=
  (digitsOf epsStep (i.1+1) f i).bind fun r => match r.1 with
    | [] => some i
    | (X,_)::_ => endpointE epsStep f (stem++X)

/-- The largest power of ω below an ordinal, and 0 for 0. -/
noncomputable def topO (x : O) : O := if x = 0 then 0 else ω^Ordinal.log ω x

theorem top_digit {B X : Pat} {k : ℕ} {ds : Digits} (h : Fits B ((X,k)::ds) x) (p : 0 < k) : Block X (topO x) := by
  cases h with
  | @cons _ _ u v _ _ b _ r =>
    obtain ⟨e,rfl⟩ := (RankLinked.ofBlock b).power
    have k0 : (k:O) ≠ 0 := by exact_mod_cast p.ne'
    have l : v < ω^e := r.lt b
    have n : (ω:O)^e*k+v ≠ 0 := fun z => (mul_pos b.positive (pos_iff_ne_zero.mpr k0)).ne' (Ordinal.add_eq_zero_iff.mp z).1
    rw [topO,if_neg n,log_opow_mul_add one_lt_omega0 k0 l,log_eq_zero (natCast_lt_omega0 k),add_zero]
    exact b

theorem digit_place {B X : Pat} {k : ℕ} {ds : Digits} (h : Fits B ((X,k)::ds) x) : InPlace B (initial X) := by
  cases h with
  | cons _ t _ => exact t
theorem digit_none {B : Pat} (h : Fits B [] x) : x = 0 := by cases h; rfl

theorem headR_ok (a : CNam) : RunOk (fun f => headR f a.1) (topO a.ord) := by
  have g := epsilon_jump
  have d := a.ord_spec
  have l := below_root g d (Nat.lt_succ_self _)
  constructor
  · obtain ⟨N,⟨ds,w⟩,h⟩ := digitsOf_halts g d l
    have f := digitsOf_sound g d l (h N le_rfl)
    have S : Walk.Settles (fun f => digitsOf epsStep (a.1.1+1) f a.1) (ds,w) := ⟨N,h⟩
    suffices ∃ j, Walk.Settles (fun f => headR f a.1) j from settle_some this.choose_spec
    cases ds with
    | nil => exact ⟨a.1,S.bind (.pure a.1)⟩
    | cons p ds =>
      have v := top_digit f.fits (f.pos p List.mem_cons_self)
      have re : Reaches (family epsStep (a.1.1+1)) (stem++p.1) := 
        (stem_root epsStep _).trans ((digit_place f.fits).forget.reaches (ceiling_block (support g _)))
      obtain ⟨j,s,_⟩ := endpointE_settles g re v.rank
      exact ⟨j,S.bind s⟩
  · intro N i h
    obtain ⟨⟨ds,w⟩,e,q⟩ := Option.bind_eq_some_iff.mp h
    have f := digitsOf_sound g d l e
    cases ds with
    | nil =>
      obtain rfl := Option.some.inj q
      have z : a.ord = 0 := digit_none f.fits
      rw [topO,if_pos z,← z]; exact d
    | cons p ds => exact endpointE_rank g q (top_digit f.fits (f.pos p List.mem_cons_self)).rank

/-- **The first part.** -/
def leadP (a : CNam) : CNam := runNm (fun f => headR f a.1) ⟨_,headR_ok a⟩
theorem ord_headP (a : CNam) : a.leadP.ord = topO a.ord := ord_runNm _ (headR_ok a)

theorem ord_ne : a ≠ 0 ↔ a.ord ≠ 0 := by rw [ne_eq,ord_iff,ord_zero]
theorem ord_head (h : a ≠ 0) : a.leadP.ord = ω^Ordinal.log ω a.ord := by rw [ord_headP,topO,if_neg (ord_ne.mp h)]
theorem headP_zero : (0:CNam).leadP = 0 := ord_inj (by rw [ord_headP,topO,if_pos ord_zero,ord_zero])

theorem headP_le (a : CNam) : a.leadP ≤ a := by
  by_cases h : a = 0
  · subst h; rw [headP_zero]
  · rw [le_ord,ord_head h]; exact opow_log_le_self _ (ord_ne.mp h)

theorem headP_mono (h : a ≤ b) : a.leadP ≤ b.leadP := by
  by_cases z : a = 0
  · subst z; rw [headP_zero]; exact zero_le' _
  · have w : b ≠ 0 := fun e => z (le_antisymm (e ▸ h) (zero_le' _))
    rw [le_ord,ord_head z,ord_head w]
    exact opow_le_opow_right omega0_pos (log_mono_right _ (le_ord.mp h))

/-! ## Indecomposable names -/

/-- **Additively indecomposable**, as a decided test. -/
def Indec (a : CNam) : Prop := a ≠ 0 ∧ a.leadP = a
instance (a : CNam) : Decidable (Indec a) := inferInstanceAs (Decidable (_ ∧ _))

theorem indec_pow : Indec a ↔ ∃ e : O, a.ord = ω^e := by
  constructor
  · rintro ⟨z,h⟩; exact ⟨_,by rw [← ord_head z,h]⟩
  · rintro ⟨e,h⟩
    have z : a ≠ 0 := ord_ne.mpr (h ▸ (opow_pos e omega0_pos).ne')
    exact ⟨z,ord_inj (by rw [ord_head z,h,log_opow one_lt_omega0])⟩

theorem indec_iff_ord : Indec a ↔ a.ord ≠ 0 ∧ ∀ y < a.ord, y+a.ord = a.ord := by
  rw [indec_pow,← isPrincipal_add_iff_add_left_eq_self,isPrincipal_add_iff_zero_or_omega0_opow]
  constructor
  · rintro ⟨e,h⟩; exact ⟨h ▸ (opow_pos e omega0_pos).ne',.inr ⟨e,h.symm⟩⟩
  · rintro ⟨z,h|⟨e,h⟩⟩
    exacts [absurd h z,⟨e,h.symm⟩]

/-- **The test in terms of the sum.** -/
theorem indec_iff : Indec a ↔ a ≠ 0 ∧ ∀ b < a, b+a = a := by
  rw [indec_iff_ord,ord_ne]
  refine and_congr_right fun _ => ⟨fun h b l => ord_inj (by rw [ord_add]; exact h _ l),fun h y l => ?_⟩
  obtain ⟨b,rfl⟩ := ord_onto (l.trans a.ord_lt)
  rw [← ord_add,h b l]

theorem headP_indec (h : a ≠ 0) : Indec a.leadP := indec_pow.mpr ⟨_,ord_head h⟩

theorem Indec.add_lt (h : Indec p) (ha : a < p) (hb : b < p) : a+b < p := by
  obtain ⟨e,k⟩ := indec_pow.mp h
  rw [lt_ord,k] at ha hb ⊢
  rw [ord_add]; exact isPrincipal_add_omega0_opow e ha hb

theorem Indec.pos (h : Indec p) : 0 < p := lt_of_le_of_ne (zero_le' _) h.1.symm

theorem Indec.mulW (h : Indec p) : Indec p.mulW := by
  obtain ⟨e,k⟩ := indec_pow.mp h
  exact indec_pow.mpr ⟨e+1,by rw [ord_mulW,k,opow_add_one]⟩

theorem Indec.lt_mulW (h : Indec p) : p < p.mulW := CNam.lt_mulW.mpr ⟨2,by
  rw [two_nsmul]; nth_rw 1 [← add_zero p]; exact add_lt_iff.mpr h.pos⟩

theorem sum_lt (h : Indec p) : ∀ {l : List CNam}, (∀ q ∈ l, q < p) → l.sum < p
  | [], _ => by rw [List.sum_nil]; exact h.pos
  | q::l, k => by
    rw [List.sum_cons]
    exact h.add_lt (k q List.mem_cons_self) (sum_lt h fun r m => k r (List.mem_cons_of_mem _ m))

/-! ## The list of parts -/

theorem rest_lt (h : a ≠ 0) : a-a.leadP < a := by
  rw [lt_ord,ord_sub,ord_head h]; exact sub_omega0_opow_log_lt (ord_ne.mp h)

instance wfNames : WellFoundedRelation CNam := ⟨(· < ·),wellFounded_lt⟩

/-- **The parts**, the largest first. -/
def parts (a : CNam) : List CNam := if h : a = 0 then [] else a.leadP :: parts (a-a.leadP)
termination_by a
decreasing_by exact rest_lt h

theorem parts_zero : parts 0 = [] := by rw [parts,dif_pos rfl]
theorem parts_cons (h : a ≠ 0) : a.parts = a.leadP :: (a-a.leadP).parts := by rw [parts,dif_neg h]

/-- Non-increasing lists of indecomposable names. -/
def IsParts (l : List CNam) : Prop := l.Pairwise (fun a b => b ≤ a) ∧ ∀ p ∈ l, Indec p

theorem le_head : ∀ {a : CNam}, p ∈ a.parts → p ≤ a.leadP := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases h : a = 0
    · subst h; rw [parts_zero]; intro m; cases m
    · rw [parts_cons h]
      intro m
      rcases List.mem_cons.mp m with rfl|m
      · exact le_rfl
      · exact (ih _ (rest_lt h) m).trans (headP_mono (rest_lt h).le)

/-- **The parts are indecomposable and do not increase.** -/
theorem parts_is (a : CNam) : IsParts a.parts := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases h : a = 0
    · subst h; rw [parts_zero]; exact ⟨.nil,fun _ m => by cases m⟩
    · rw [parts_cons h]
      obtain ⟨u,v⟩ := ih _ (rest_lt h)
      refine ⟨List.pairwise_cons.mpr ⟨fun q m => (le_head m).trans (headP_mono (rest_lt h).le),u⟩,fun q m => ?_⟩
      rcases List.mem_cons.mp m with rfl|m
      exacts [headP_indec h,v q m]

/-- **Their sum is the name.** -/
theorem parts_sum (a : CNam) : a.parts.sum = a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases h : a = 0
    · subst h; rw [parts_zero]; rfl
    · rw [parts_cons h,List.sum_cons,ih _ (rest_lt h),add_sub_of_le (headP_le a)]

theorem IsParts.tail (h : IsParts (p::l)) : IsParts l := ⟨(List.pairwise_cons.mp h.1).2,fun q m => h.2 q (List.mem_cons_of_mem _ m)⟩
theorem IsParts.head (h : IsParts (p::l)) : Indec p := h.2 p List.mem_cons_self
theorem IsParts.below (h : IsParts (p::l)) : ∀ q ∈ p::l, q ≤ p := fun q m => by
  rcases List.mem_cons.mp m with rfl|m
  exacts [le_rfl,(List.pairwise_cons.mp h.1).1 q m]

theorem head_sum (h : IsParts (p::l)) : (p::l).sum.leadP = p := by
  have u : (p::l).sum < p.mulW := sum_lt h.head.mulW fun q m => (h.below q m).trans_lt h.head.lt_mulW
  have v : p ≤ (p::l).sum := by rw [List.sum_cons]; exact le_add_right' _ _
  have z : (p::l).sum ≠ 0 := fun e => h.head.1 (le_antisymm (e ▸ v) (zero_le' _))
  obtain ⟨e,k⟩ := indec_pow.mp h.head
  refine ord_inj ?_
  rw [ord_head z,k]
  congr 1
  rw [lt_ord,ord_mulW,k,← opow_add_one] at u
  rw [le_ord,k] at v
  exact (log_eq_iff one_lt_omega0 (ord_ne.mp z) e).mpr ⟨v,u⟩

theorem parts_of_sum : ∀ {l : List CNam}, IsParts l → l.sum.parts = l
  | [], _ => by rw [List.sum_nil,parts_zero]
  | p::l, h => by
    have z : (p::l).sum ≠ 0 := fun e => h.head.1 (le_antisymm (by rw [← e,List.sum_cons]; exact le_add_right' _ _) (zero_le' _))
    rw [parts_cons z,head_sum h,List.sum_cons,add_sub_left,parts_of_sum h.tail]

/-- **Exactly one non-increasing list of indecomposable names has sum `a`.** -/
theorem parts_unique : IsParts l ∧ l.sum = a ↔ l = a.parts :=
  ⟨fun ⟨h,e⟩ => by rw [← e,parts_of_sum h],fun e => e ▸ ⟨parts_is a,parts_sum a⟩⟩

theorem parts_inj : a.parts = b.parts ↔ a = b := ⟨fun h => by rw [← parts_sum a,h,parts_sum],fun h => h ▸ rfl⟩
theorem parts_indec (h : Indec p) : p.parts = [p] := by
  have : IsParts [p] := ⟨List.pairwise_singleton _ _,fun q m => List.mem_singleton.mp m ▸ h⟩
  simpa using parts_of_sum this
theorem parts_length : a.parts.length = 1 ↔ Indec a := by
  constructor
  · intro h
    obtain ⟨p,e⟩ := List.length_eq_one_iff.mp h
    have s := parts_sum a
    rw [e,List.sum_singleton] at s
    exact s ▸ (parts_is a).2 p (e ▸ List.mem_singleton_self p)
  · intro h; rw [parts_indec h]; rfl

/-! ## Multiplicities -/

/-- How often `p` is a part of `a`. -/
def multP (a p : CNam) : ℕ := a.parts.count p

theorem list_lt : ∀ {l m : List CNam}, IsParts l → IsParts m → l.sum < m.sum →
    ∃ p, l.count p < m.count p ∧ ∀ q, p < q → l.count q = m.count q
  | l, [], _, _, h => absurd h (zero_le' _).not_gt
  | [], y::m, _, k, _ => by
    refine ⟨y,by rw [List.count_nil,List.count_cons_self]; exact Nat.succ_pos _,fun q l => ?_⟩
    rw [List.count_nil,List.count_eq_zero_of_not_mem fun m => (k.below q m).not_gt l]
  | x::l, y::m, h, k, s => by
    rcases lt_trichotomy x y with c|rfl|c
    · refine ⟨y,?_,fun q r => ?_⟩
      · rw [List.count_eq_zero_of_not_mem fun m => (h.below y m).not_gt c,List.count_cons_self]; exact Nat.succ_pos _
      · rw [List.count_eq_zero_of_not_mem fun m => (h.below q m).not_gt (c.trans r),
          List.count_eq_zero_of_not_mem fun m => (k.below q m).not_gt r]
    · rw [List.sum_cons,List.sum_cons,add_lt_iff] at s
      obtain ⟨p,u,v⟩ := list_lt h.tail k.tail s
      exact ⟨p,by simp only [List.count_cons]; omega,fun q r => by simp only [List.count_cons,v q r]⟩
    · have u := sum_lt h.head fun q r => (k.below q r).trans_lt c
      rw [List.sum_cons] at s
      exact absurd (s.trans u) (le_add_right' _ _).not_gt

/-- **The order by multiplicities**: at the largest part where they differ, `b` has more. -/
theorem lt_cnt : a < b ↔ ∃ p, a.multP p < b.multP p ∧ ∀ q, p < q → a.multP q = b.multP q := by
  have key : ∀ {a b : CNam}, a < b → ∃ p, a.multP p < b.multP p ∧ ∀ q, p < q → a.multP q = b.multP q := fun {a b} h =>
    list_lt (parts_is a) (parts_is b) (by rw [parts_sum,parts_sum]; exact h)
  refine ⟨key,fun ⟨p,u,v⟩ => ?_⟩
  rcases lt_trichotomy a b with h|rfl|h
  · exact h
  · exact absurd u (lt_irrefl _)
  · obtain ⟨q,u',v'⟩ := key h
    rcases lt_trichotomy p q with r|rfl|r
    · rw [v q r] at u'; exact absurd u' (lt_irrefl _)
    · exact absurd u u'.not_gt
    · rw [v' p r] at u; exact absurd u (lt_irrefl _)

theorem cnt_ext (h : ∀ p, a.multP p = b.multP p) : a = b := by
  rcases lt_trichotomy a b with k|k|k
  · obtain ⟨p,u,_⟩ := lt_cnt.mp k; exact absurd (h p) u.ne
  · exact k
  · obtain ⟨p,u,_⟩ := lt_cnt.mp k; exact absurd (h p).symm u.ne

theorem cnt_zero (p : CNam) : (0:CNam).multP p = 0 := by rw [multP,parts_zero,List.count_nil]
theorem cnt_pos : 0 < a.multP p ↔ p ∈ a.parts := List.count_pos_iff

end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.parts_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.indec_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.lt_cnt

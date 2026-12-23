import LogicUnity.CrossRepo.RoadCrossRootOpsPart

/-!
# CROSS-ROOT: the natural sum on canonical names

`nsum a b`: the sum of the merged lists of parts. **`cnt_nsum`**: multiplicities add.
* Laws, without hypotheses: **`nsum_comm`**, **`nsum_assoc`**, `nsum_zero`, **`nsum_cancel`**, **`nsum_lt_left`**, **`nsum_lt_right`** (strictly monotone
  in both arguments), `add_le_nsum`.
* **`nsum_le_iff`**: `nsum a b` is the least name above all `nsum a' b`, `a' < a`, and all `nsum a b'`, `b' < b`.
* **`ord_nsum`**: its ordinal is `hsum`, the natural sum of ordinals by the usual recursion (this mathlib has no `Ordinal.nadd`).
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
variable {x y z : O}

namespace CNam
variable {a b c d p q : CNam} {l m : List CNam}

/-- **The natural sum.** -/
def nsum (a b : CNam) : CNam := (a.parts.merge b.parts fun x y => decide (y ≤ x)).sum

theorem merge_perm (l m : List CNam) : (l.merge m fun x y => decide (y ≤ x)).Perm (l++m) := List.merge_perm_append _

theorem merge_is (h : IsParts l) (k : IsParts m) : IsParts (l.merge m fun x y => decide (y ≤ x)) := by
  constructor
  · have t := List.pairwise_merge (le:=fun x y : CNam => decide (y ≤ x)) (fun a b c => by simpa using fun u v => le_trans v u)
      (fun a b => by simpa using le_total b a) l m (by simpa using h.1) (by simpa using k.1)
    simpa using t
  · intro p u
    rcases List.mem_append.mp ((merge_perm l m).mem_iff.mp u) with u|u
    exacts [h.2 p u,k.2 p u]

/-- The parts of the natural sum are the merged parts. -/
theorem parts_nsum (a b : CNam) : (nsum a b).parts = a.parts.merge b.parts fun x y => decide (y ≤ x) :=
  parts_of_sum (merge_is (parts_is a) (parts_is b))

/-- **Multiplicities add.** -/
theorem cnt_nsum (a b p : CNam) : (nsum a b).multP p = a.multP p+b.multP p := by
  rw [multP,parts_nsum,(merge_perm _ _).count_eq,List.count_append]; rfl

theorem length_nsum (a b : CNam) : (nsum a b).parts.length = a.parts.length+b.parts.length := by
  rw [parts_nsum,(merge_perm _ _).length_eq,List.length_append]

theorem nsum_comm (a b : CNam) : nsum a b = nsum b a := cnt_ext fun p => by rw [cnt_nsum,cnt_nsum,Nat.add_comm]
theorem nsum_assoc (a b c : CNam) : nsum (nsum a b) c = nsum a (nsum b c) := cnt_ext fun p => by simp only [cnt_nsum,Nat.add_assoc]
theorem nsum_zero (a : CNam) : nsum a 0 = a := cnt_ext fun p => by rw [cnt_nsum,cnt_zero,Nat.add_zero]
theorem zero_nsum (a : CNam) : nsum 0 a = a := by rw [nsum_comm,nsum_zero]

/-- **Cancellation.** -/
theorem nsum_cancel : nsum a b = nsum a c ↔ b = c :=
  ⟨fun h => cnt_ext fun p => by have := congrArg (multP · p) h; simp only [cnt_nsum] at this; omega,fun h => h ▸ rfl⟩
theorem nsum_cancel_right : nsum b a = nsum c a ↔ b = c := by rw [nsum_comm b,nsum_comm c,nsum_cancel]

/-- **Strictly monotone in both arguments.** -/
theorem nsum_lt_right : nsum a b < nsum a c ↔ b < c := by
  rw [lt_cnt,lt_cnt]
  simp only [cnt_nsum,Nat.add_lt_add_iff_left,Nat.add_left_cancel_iff]
theorem nsum_lt_left : nsum b a < nsum c a ↔ b < c := by rw [nsum_comm b,nsum_comm c,nsum_lt_right]
theorem nsum_le_right : nsum a b ≤ nsum a c ↔ b ≤ c := by rw [← not_lt,nsum_lt_right,not_lt]
theorem nsum_le_left : nsum b a ≤ nsum c a ↔ b ≤ c := by rw [← not_lt,nsum_lt_left,not_lt]
theorem nsum_mono (h : a ≤ b) (k : c ≤ d) : nsum a c ≤ nsum b d := (nsum_le_left.mpr h).trans (nsum_le_right.mpr k)

theorem le_nsum_left (a b : CNam) : a ≤ nsum a b := by
  have := nsum_le_right (a:=a).mpr (zero_le' b); rwa [nsum_zero] at this
theorem le_nsum_right (a b : CNam) : b ≤ nsum a b := by rw [nsum_comm]; exact le_nsum_left b a

/-- The ordinary sum is at most the natural sum. -/
theorem add_le_nsum (a b : CNam) : a+b ≤ nsum a b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    by_contra h
    have h := not_le.mp h
    obtain ⟨c,e⟩ := le_iff_add.mp (le_nsum_left a b)
    have l : c < b := add_lt_iff.mp (e ▸ h)
    have := (ih c l).trans_lt (nsum_lt_right.mpr l)
    rw [e] at this
    exact lt_irrefl _ this

/-- With a part that is not below any part of `s`, both sums agree. -/
theorem nsum_part (h : Indec p) (k : ∀ q ∈ a.parts, q ≤ p) : nsum p a = p+a := by
  have i : IsParts (p::a.parts) := by
    refine ⟨List.pairwise_cons.mpr ⟨k,(parts_is a).1⟩,fun q m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    exacts [h,(parts_is a).2 q m]
  have e : (p+a).parts = p::a.parts := by
    have := parts_of_sum i
    rwa [List.sum_cons,parts_sum] at this
  refine cnt_ext fun q => ?_
  rw [cnt_nsum,multP,multP,multP,e,parts_indec h,List.count_cons,List.count_cons,List.count_nil]
  omega

theorem split_head (h : a ≠ 0) : nsum a.leadP (a-a.leadP) = a := by
  rw [nsum_part (headP_indec h) fun q m => (le_head m).trans (headP_mono (rest_lt h).le),add_sub_of_le (headP_le a)]

/-- One step towards `lt_nsum`, for the summand with the larger first part. -/
theorem step_nsum (h : a ≠ 0) (k : b.leadP ≤ a.leadP) (l : c < nsum a b)
    (ih : ∀ c, c < nsum (a-a.leadP) b → (∃ a' < a-a.leadP, c ≤ nsum a' b) ∨ ∃ b' < b, c ≤ nsum (a-a.leadP) b') :
    (∃ a' < a, c ≤ nsum a' b) ∨ ∃ b' < b, c ≤ nsum a b' := by
  rcases lt_or_ge c a.leadP with u|u
  · exact .inl ⟨c,u.trans_le (headP_le a),le_nsum_left c b⟩
  have e := split_head h
  set p := a.leadP
  set r := a-p
  have s : nsum a b = p+nsum r b := by
    rw [← nsum_part (headP_indec h) (a:=nsum r b),← nsum_assoc,e]
    intro q m
    have m := cnt_pos.mpr m
    rw [cnt_nsum] at m
    rcases Nat.eq_zero_or_pos (r.multP q) with z|z
    · exact (le_head (cnt_pos.mp (by omega : 0 < b.multP q))).trans k
    · exact (le_head (cnt_pos.mp z)).trans (headP_mono (rest_lt h).le)
  obtain ⟨d,rfl⟩ := le_iff_add.mp u
  rw [s,add_lt_iff] at l
  rcases ih d l with ⟨a',t,v⟩|⟨b',t,v⟩
  · refine .inl ⟨nsum p a',?_,?_⟩
    · have := nsum_lt_right (a:=p).mpr t; rwa [e] at this
    · rw [nsum_assoc]; exact (add_mono le_rfl v).trans (add_le_nsum _ _)
  · refine .inr ⟨b',t,?_⟩
    have := (add_mono (le_refl p) v).trans (add_le_nsum _ _)
    rwa [← nsum_assoc,e] at this

/-- **Below `nsum a b`** lie only names bounded by a smaller natural sum. -/
theorem lt_nsum : c < nsum a b ↔ (∃ a' < a, c ≤ nsum a' b) ∨ ∃ b' < b, c ≤ nsum a b' := by
  constructor
  · suffices H : ∀ n (a b c : CNam), a.parts.length+b.parts.length = n → c < nsum a b →
        (∃ a' < a, c ≤ nsum a' b) ∨ ∃ b' < b, c ≤ nsum a b' from H _ a b c rfl
    intro n
    induction n with
    | zero =>
      intro a b c e l
      rw [← nsum_zero (nsum a b)] at l
      have z : nsum a b = 0 := by
        have := length_nsum a b
        rw [e] at this
        rw [← parts_inj,parts_zero]; exact List.length_eq_zero_iff.mp this
      rw [z,nsum_zero] at l
      exact absurd l (zero_le' _).not_gt
    | succ n ih =>
      intro a b c e l
      have len : ∀ {a : CNam}, a ≠ 0 → a.parts.length = (a-a.leadP).parts.length+1 := fun h => by rw [parts_cons h]; rfl
      rcases le_total b.leadP a.leadP with k|k
      · have h : a ≠ 0 := by
          rintro rfl
          rw [headP_zero] at k
          have hb : b = 0 := by
            by_contra hb
            exact (headP_indec hb).1 (le_antisymm k (zero_le' _))
          subst hb
          simp [parts_zero] at e
        exact step_nsum h k l fun c l => ih _ _ c (by have := len h; omega) l
      · have h : b ≠ 0 := by
          rintro rfl
          rw [headP_zero] at k
          have ha : a = 0 := by
            by_contra ha
            exact (headP_indec ha).1 (le_antisymm k (zero_le' _))
          subst ha
          simp [parts_zero] at e
        rw [nsum_comm] at l
        have := step_nsum h k l fun c l => ih _ _ c (by have := len h; omega) l
        simp only [nsum_comm _ a,nsum_comm b] at this
        exact this.symm
  · rintro (⟨a',l,h⟩|⟨b',l,h⟩)
    exacts [h.trans_lt (nsum_lt_left.mpr l),h.trans_lt (nsum_lt_right.mpr l)]

/-- **The recursion of the natural sum**: the least name above all smaller natural sums. -/
theorem nsum_le_iff : nsum a b ≤ c ↔ (∀ a' < a, nsum a' b < c) ∧ ∀ b' < b, nsum a b' < c := by
  rw [← not_lt,lt_nsum]
  push Not
  rfl

end CNam

/-! ## The natural sum of ordinals -/

/-- **The natural sum of ordinals**, by the usual recursion. A notion for proofs, not a program. -/
noncomputable def hsum (x y : O) : O :=
  max (⨆ u : Set.Iio x, Order.succ (hsum u.1 y)) (⨆ v : Set.Iio y, Order.succ (hsum x v.1))
termination_by (x,y)
decreasing_by
  · exact Prod.Lex.left _ _ u.2
  · exact Prod.Lex.right _ v.2

theorem hsum_le_iff : hsum x y ≤ z ↔ (∀ u < x, hsum u y < z) ∧ ∀ v < y, hsum x v < z := by
  rw [hsum,max_le_iff,Ordinal.iSup_le_iff,Ordinal.iSup_le_iff]
  simp only [Order.succ_le_iff,Subtype.forall,Set.mem_Iio]

namespace CNam
variable {a b : CNam}

/-- **The program computes the natural sum of the ordinals.** -/
theorem ord_nsum (a b : CNam) : (nsum a b).ord = hsum a.ord b.ord := by
  induction a using WellFoundedLT.induction generalizing b with
  | ind a iha =>
  induction b using WellFoundedLT.induction with
  | ind b ihb =>
    have up : hsum a.ord b.ord ≤ (nsum a b).ord := by
      refine hsum_le_iff.mpr ⟨fun u l => ?_,fun v l => ?_⟩
      · obtain ⟨a',rfl⟩ := ord_onto (l.trans a.ord_lt)
        rw [← iha a' l]; exact nsum_lt_left.mpr l
      · obtain ⟨b',rfl⟩ := ord_onto (l.trans b.ord_lt)
        rw [← ihb b' l]; exact nsum_lt_right.mpr l
    refine le_antisymm ?_ up
    obtain ⟨c,e⟩ := ord_onto (up.trans_lt (nsum a b).ord_lt)
    rw [← e]
    refine nsum_le_iff.mpr ⟨fun a' l => ?_,fun b' l => ?_⟩
    · rw [lt_ord,iha a' l,e]; exact (hsum_le_iff.mp le_rfl).1 _ l
    · rw [lt_ord,ihb b' l,e]; exact (hsum_le_iff.mp le_rfl).2 _ l

/-- The ordinals below the height are closed under the natural sum. -/
theorem hsum_lt (h : x < height εF) (k : y < height εF) : hsum x y < height εF := by
  obtain ⟨a,rfl⟩ := ord_onto h
  obtain ⟨b,rfl⟩ := ord_onto k
  rw [← ord_nsum]; exact ord_lt _

end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.ord_nsum
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.nsum_cancel

import LogicUnity.CrossRepo.DeepTermSuccessorStem
import LogicUnity.CrossRepo.DeepTermCompare7Blocks

/-! # Executable comparison beyond the successor-stem obstruction

The two-entry reader evaluates an arbitrary positive block of a successor literal stem,
followed by one more occurrence of that stem.  `readTail` applies it to actual `DeepItems`
forests with an empty-count last chain body, including every previously missing
same-stem successor tail in `chainRead`.
-/
namespace LogicUnity.CrossRepo.DeepTermSuccessorStemCompare

open Ordinal Order
open LogicUnity.TrackA.Raw (HasRankRaw)
open LogicUnity.Lanes.AstraA (action)
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (iter_one)
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare (root)
open LogicUnity.CrossRepo.DeepCalibration (lit)
open LogicUnity.CrossRepo.DeepTermCompare6 (TC)
open LogicUnity.CrossRepo.DeepTermCompare7 (AK KOK AK_append AK_nil kok_single kok_push
  nextK nextK_spec power_ne_zero val_ne_zero natC natC_spec nfV nfV_spec
  nfW nfWc nfW_spec nfWc_spec InW)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (F plus plus_spec one one_spec power power_spec
  good_zero eval_zero)
open LogicUnity.CrossRepo.VeblenLink (epsilonBase_F base_action)
open LogicUnity.CrossRepo.DeepTermSuccessorStem (epsilonBase_sec block unit_succ)

abbrev O := Ordinal.{0}
local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval

/-- The preceding positive repetition block and the final successor-stem readout. -/
def successorK (q a x : TC) : List (TC × TC) :=
  [(plus q one, a), (q, power (power x))]

/-- All entries are valid, nonzero in their coefficients, and strictly decreasing. -/
theorem successorK_ok {q a x : TC} (hq : q.Good) (ha : a.Good) (ha0 : a ≠ .zero)
    (hx : x.Good) : KOK (successorK q a x) := by
  obtain ⟨qg, qv⟩ := plus_spec q one hq one_spec.1
  have h1 := kok_single qg ha ha0
  have px := (power_spec hx).1
  have ppx := (power_spec px).1
  have lt : tev q < tev (plus q one) := by rw [qv, one_spec.2]; exact lt_add_one _
  have h2 := kok_push (K := []) h1 hq ppx (power_ne_zero _) lt
  simpa [successorK] using h2

/-- The actual section represented by the two-entry code list. -/
theorem successorK_val {q a x : TC} (hq : q.Good) (hx : x.Good) :
    AK (successorK q a x) =
      Sec (tev q) (Sec (tev q + 1) F (tev a)) (ω ^ ω ^ tev x) := by
  change AK ([(plus q one, a)] ++ [(q, power (power x))]) = _
  rw [AK_append]
  change Sec (tev q) (AK ([] ++ [(plus q one, a)])) (tev (power (power x))) = _
  rw [AK_append, AK_nil, (plus_spec q one hq one_spec.1).2, one_spec.2,
    (power_spec (power_spec hx).1).2, (power_spec hx).2]

/-- Executable code for the extra successor stem following a positive repetition block. -/
def repeatCode (q a x : TC) : TC := nextK (successorK q a x) x

/-- **General executable readout**, with arbitrary transfinite coded repetition count. -/
theorem repeatCode_spec {q a x : TC} (hq : q.Good) (ha : a.Good) (ha0 : a ≠ .zero)
    (hx : x.Good) : (repeatCode q a x).Good ∧
      tev (repeatCode q a x) =
        lit (tev q + 1) (it (lit (tev q + 1)) (tev a) (action 0)) (tev x) := by
  obtain ⟨ng, nl⟩ := nextK_spec (successorK_ok hq ha ha0 hx) hx
  refine ⟨ng, nl.unique ?_⟩
  rw [successorK_val hq hx]
  have hγ : (1 : O) ≤ tev q + 1 := Order.one_le_iff_pos.2 (by positivity)
  have hb := block epsilonBase_F base_action hγ (val_ne_zero ha ha0)
  exact unit_succ (epsilonBase_sec epsilonBase_F _ _) hb _ _

/-- Actual term readout.  The prefix is a nonempty same-stem chain forest; the last body
has count zero and successor stem.  Codes for the prefix and body come from `nfV`. -/
def readTail (l : Forest) (b : Body) (x : TC) : Option TC :=
  match (nfV l).mc, (nfV b).ch with
  | some (g0, n, A, _, _), some (g1, m+1, v) =>
    if g0 = g1 ∧ n = m+1 ∧ v = .zero then
      some (repeatCode (plus g1 (natC m)) A x)
    else none
  | _, _ => none

/-- **The tail reader agrees with the real forest evaluator.** -/
theorem readTail_spec (l : Forest) (b : Body) {x c : TC} (hx : x.Good)
    (hc : readTail l b x = some c) :
    c.Good ∧ tev c = (Term.mark l b).eval.op (tev x) := by
  unfold readTail at hc
  split at hc
  next g0 n A cnt lv g1 m v el eb =>
    split_ifs at hc with he
    · obtain ⟨rfl, rfl, rfl⟩ := he
      cases hc
      obtain ⟨-, g1g, Ag, -, A0, -, -, -, lop⟩ := (nfV_spec l).2.2 _ _ _ _ _ el
      obtain ⟨-, -, -, bv, bs⟩ := (nfV_spec b).2.1 _ _ _ eb
      obtain ⟨qg, qv⟩ := plus_spec g0 (natC m) g1g (natC_spec m).1
      obtain ⟨cg, cv⟩ := repeatCode_spec qg Ag A0 hx
      refine ⟨cg, ?_⟩
      change _ = it b.eval.stem (ω ^ b.eval.val) l.eval.op (tev x)
      rw [bv, eval_zero, opow_zero, iter_one, bs _ (Term.expansive l).1, lop]
      have eq : tev (plus g0 (natC m)) + 1 = tev g0 + ((m+1 : ℕ) : O) := by
        rw [qv, (natC_spec m).2, Nat.cast_add, Nat.cast_one, add_assoc]
      rwa [eq] at cv
  next => simp at hc

/-- A small extension of `InW`: existing reads plus successor tails and enclosing nodes. -/
def nfS : Term z → Option TC
  | .nil => some .zero
  | .node i k =>
    match nfS i, nfS k with
    | some a, some b => some (plus a (power b))
    | _, _ => none
  | .unit i l =>
    if InW (Term.unit i l) then some (nfWc (Term.unit i l)) else
      match l, nfS i with
      | .mark l' b, some a => readTail l' b a
      | _, _ => none
  | .om i => nfW (Term.om i)
  | .mark l b => nfW (Term.mark l b)
  | .copy b k => nfW (Term.copy b k)
  | .omega => nfW .omega
  | .kf => nfW .kf

/-- The extended normal-form reader is sound on every accepted source term. -/
theorem nfS_spec : ∀ {z} (t : Term z) {c : TC}, nfS t = some c →
    c.Good ∧ tev c = t.eval.val := by
  intro z t
  induction t with
  | nil =>
    intro c hc
    simp only [nfS, Option.some.injEq] at hc
    subst hc
    exact ⟨good_zero, eval_zero⟩
  | node i k hi hk =>
    intro c hc
    simp only [nfS] at hc
    split at hc
    next a b ea eb =>
      cases hc
      obtain ⟨ag, av⟩ := hi ea
      obtain ⟨bg, bv⟩ := hk eb
      obtain ⟨pg, pv⟩ := power_spec bg
      obtain ⟨cg, cv⟩ := plus_spec a (power b) ag pg
      refine ⟨cg, ?_⟩
      change _ = i.eval.val + ω ^ k.eval.val
      rw [cv, pv, av, bv]
    next => simp at hc
  | unit i l hi _ =>
    intro c hc
    simp only [nfS] at hc
    split_ifs at hc with hw
    · cases hc
      exact nfWc_spec hw
    · split at hc
      next l' b a ea _ =>
        obtain ⟨ag, av⟩ := hi ea
        obtain ⟨cg, cv⟩ := readTail_spec l' b ag hc
        refine ⟨cg, ?_⟩
        change _ = (Term.mark l' b).eval.op i.eval.val
        rwa [av] at cv
      next => simp at hc
  | mark l b _ _ => intro c hc; exact nfW_spec _ hc
  | copy b k _ _ => intro c hc; exact nfW_spec _ hc
  | omega => intro c hc; exact nfW_spec _ hc
  | om i _ => intro c hc; exact nfW_spec _ hc
  | kf => intro c hc; exact nfW_spec _ hc

/-- All old reads survive exactly, so the new fragment includes `InW`. -/
theorem nfS_of_nfW : ∀ {z} (t : Term z) {c : TC}, nfW t = some c → nfS t = some c := by
  intro z t
  induction t with
  | nil => intro c hc; exact hc
  | node i k hi hk =>
    intro c hc
    simp only [nfW] at hc
    split at hc
    next a b ea eb =>
      cases hc
      simp only [nfS, hi ea, hk eb]
    next => simp at hc
  | unit i l _ _ =>
    intro c hc
    have hw : InW (Term.unit i l) = true := by simp [InW, hc]
    simp [nfS, hw, nfWc, hc]
  | mark l b _ _ => intro c hc; exact hc
  | copy b k _ _ => intro c hc; exact hc
  | omega => intro c hc; exact hc
  | om i _ => intro c hc; exact hc
  | kf => intro c hc; exact hc

/-- Admission is executable on the original source terms. -/
def InS (t : Term z) : Bool := (nfS t).isSome

def nfSc (t : Term z) : TC := (nfS t).getD .zero

theorem inW_inS {t : Term z} (h : InW t = true) : InS t = true := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  simp [InS, nfS_of_nfW t hc]

theorem nfSc_spec {t : Term z} (h : InS t = true) : (nfSc t).Good ∧ tev (nfSc t) = t.eval.val := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  rw [nfSc, hc, Option.getD_some]
  exact nfS_spec t hc

def cmpS (t u : Term z) : Ordering :=
  LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp (nfSc t) (nfSc u)

/-- **Exact executable comparison** for every accepted source term. -/
theorem cmpS_spec {t u : Term z} (ht : InS t = true) (hu : InS u = true) :
    cmpS t u = compare t.eval.val u.eval.val := by
  unfold cmpS
  rw [LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp_spec (nfSc_spec ht).1 (nfSc_spec hu).1,
    (nfSc_spec ht).2, (nfSc_spec hu).2]

/-- **Comparison of original Candidate A ranks** on the enlarged fragment. -/
theorem cmpS_rank {t u : Roots} (ht : InS t = true) (hu : InS u = true) {α β : O}
    (ha : HasRankRaw t.rows α) (hb : HasRankRaw u.rows β) : cmpS t u = compare α β := by
  rw [(Term.rank_iff t α).1 ha, (Term.rank_iff u β).1 hb]
  exact cmpS_spec ht hu

/-- Every admitted value remains strictly below the literal `L(1)` threshold. -/
theorem value_lt_L1 {t : Term z} (h : InS t = true) :
    t.eval.val < LogicUnity.CrossRepo.longMinimum 1 := by
  rw [← (nfSc_spec h).2]
  exact LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge.eval_lt_L1 _ (nfSc_spec h).1

/-- The same bound for the actual rank of an admitted literal root. -/
theorem rank_lt_L1 {t : Roots} (h : InS t = true) {α : O} (ha : HasRankRaw t.rows α) :
    α < LogicUnity.CrossRepo.longMinimum 1 := by
  rw [(Term.rank_iff t α).1 ha]
  exact value_lt_L1 h

/-- The new successor-tail case is admitted over any already admitted owner. -/
theorem tail_inS {i : Items} {l : Forest} {b : Body} {g0 A lv : TC} {m cnt : ℕ}
    (hi : InS i = true) (hl : (nfV l).mc = some (g0, m+1, A, cnt, lv))
    (hb : (nfV b).ch = some (g0, m+1, .zero)) : InS (Term.unit i (.mark l b)) = true := by
  by_cases hw : InW (Term.unit i (.mark l b)) = true
  · exact inW_inS hw
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hi
    simp [InS, nfS, hw, ha, readTail, hl, hb]

theorem node_inS {i : Term z} {k : Term z.under} (hi : InS i = true) (hk : InS k = true) :
    InS (Term.node i k) = true := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hk
  simp [InS, nfS, ha, hb]

/-- **A-R1031's named successor-stem witness is now inside the reader.** -/
theorem u₁_inS : InS DeepTermCompare7.u₁ = true := by
  obtain ⟨g0, hb⟩ := DeepTermCompare7.C₁_ch
  have hl : (nfV (Term.mark .nil DeepTermCompare7.C₁ : Forest)).mc =
      some (g0, 1, power .zero, 1, .zero) := by
    simp [nfV, DeepTermCompare7.markMc, DeepTermCompare7.isNil, hb]
  exact tail_inS (m := 0) (by simp [InS, nfS]) hl hb

/-- The corresponding literal pattern root is admitted as well. -/
theorem root_u₁_inS : InS (root DeepTermCompare7.u₁) = true := by
  apply node_inS (by simp [InS, nfS])
  exact node_inS (by simp [InS, nfS]) u₁_inS

/-- The inclusion over `InW` is strict on original literal roots. -/
theorem strict_extension : ∃ t : Roots, InS t = true ∧ InW t = false :=
  ⟨root DeepTermCompare7.u₁, root_u₁_inS, DeepTermCompare7.succ_not_inW⟩

end LogicUnity.CrossRepo.DeepTermSuccessorStemCompare

#print axioms LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.repeatCode_spec
#print axioms LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.nfS_spec

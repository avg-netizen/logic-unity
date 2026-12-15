import LogicUnity.CrossRepo.DeepTermMixedStemRead

/-! # Executable literal comparison for mixed copy forests

The reader preserves InS and admits every unit over a mixed forest accepted by mst.
It is closed under ordinary nodes and om over admitted owners.  No general call-closure
claim is made: the source bodies still need the established nfV chain certificate.
-/
namespace LogicUnity.CrossRepo.DeepTermMixedStemCompare

open Ordinal Order
open LogicUnity.TrackA.Raw (HasRankRaw)
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare (root TermCall move_call)
open LogicUnity.CrossRepo.DeepTermCompare6 (TC secCode secCode_spec om_val)
open LogicUnity.CrossRepo.DeepTermCompare7 (u₁ C₁)
open LogicUnity.CrossRepo.DeepTermSuccessorStemCompare (InS nfS nfSc nfSc_spec)
open LogicUnity.CrossRepo.DeepTermMixedStem (mst readMixed readMixed_spec readMixed_complete)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (plus plus_spec power power_spec good_zero eval_zero)

abbrev O := Ordinal.{0}
local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval

/-- Exact old reads take precedence; new units retain mixed prefix bases. -/
def nfM : Term z → Option TC
  | .nil => some .zero
  | .node i k =>
    if InS (Term.node i k) then some (nfSc (Term.node i k)) else
      match nfM i,nfM k with
      | some a,some b => some (plus a (power b))
      | _,_ => none
  | .unit i l =>
    if InS (Term.unit i l) then some (nfSc (Term.unit i l)) else
      match nfM i with
      | some a => readMixed l a
      | _ => none
  | .om i =>
    if InS (Term.om i) then some (nfSc (Term.om i)) else
      (nfM i).map fun a => secCode (power (power a))
  | .mark l b => if InS (Term.mark l b) then some (nfSc (Term.mark l b)) else none
  | .copy b k => if InS (Term.copy b k) then some (nfSc (Term.copy b k)) else none
  | .omega => if InS Term.omega then some (nfSc .omega) else none
  | .kf => if InS Term.kf then some (nfSc .kf) else none

/-- Soundness against the actual DeepItems evaluator. -/
theorem nfM_spec : ∀ {z} (t : Term z) {c : TC}, nfM t = some c →
    c.Good ∧ tev c = t.eval.val := by
  intro z t
  induction t with
  | nil =>
    intro c hc
    simp only [nfM,Option.some.injEq] at hc
    subst c
    exact ⟨good_zero,eval_zero⟩
  | node i k hi hk =>
    intro c hc
    rw [nfM] at hc
    split_ifs at hc with h
    · cases hc; exact nfSc_spec h
    · split at hc
      next a b ea eb =>
        cases hc
        obtain ⟨ag,av⟩ := hi ea
        obtain ⟨bg,bv⟩ := hk eb
        obtain ⟨pg,pv⟩ := power_spec bg
        obtain ⟨cg,cv⟩ := plus_spec a (power b) ag pg
        refine ⟨cg,?_⟩
        change _ = i.eval.val + ω ^ k.eval.val
        rw [cv,pv,av,bv]
      next => simp at hc
  | unit i l hi _ =>
    intro c hc
    rw [nfM] at hc
    split_ifs at hc with h
    · cases hc; exact nfSc_spec h
    · split at hc
      next a ea =>
        obtain ⟨ag,av⟩ := hi ea
        obtain ⟨cg,cv⟩ := readMixed_spec l ag hc
        refine ⟨cg,?_⟩
        change _ = l.eval.op i.eval.val
        rwa [av] at cv
      next => simp at hc
  | om i hi =>
    intro c hc
    rw [nfM] at hc
    split_ifs at hc with h
    · cases hc; exact nfSc_spec h
    · simp only [Option.map_eq_some_iff] at hc
      obtain ⟨a,ea,rfl⟩ := hc
      obtain ⟨ag,av⟩ := hi ea
      obtain ⟨pg,pv⟩ := power_spec ag
      obtain ⟨ppg,ppv⟩ := power_spec pg
      obtain ⟨cg,cv⟩ := secCode_spec ppg
      have lt : i.eval.val < LogicUnity.CrossRepo.longMinimum 1 :=
        av ▸ TransfiniteVeblenCodeBridge.eval_lt_L1 a ag
      refine ⟨cg,?_⟩
      rw [cv,ppv,pv,av,om_val i lt]
  | mark l b _ _ =>
    intro c hc
    rw [nfM] at hc
    split_ifs at hc with h
    · cases hc; exact nfSc_spec h
  | copy b k _ _ =>
    intro c hc
    rw [nfM] at hc
    split_ifs at hc with h
    · cases hc; exact nfSc_spec h
  | omega =>
    intro c hc
    rw [nfM] at hc
    split_ifs at hc with h
    · cases hc; exact nfSc_spec h
  | kf =>
    intro c hc
    rw [nfM] at hc
    split_ifs at hc with h
    · cases hc; exact nfSc_spec h

/-- Every old normal form is retained exactly. -/
theorem nfM_of_nfS {t : Term z} {c : TC} (h : nfS t = some c) : nfM t = some c := by
  have hs : InS t = true := by simp [InS,h]
  cases t <;> first
    | exact h
    | rw [nfM,if_pos hs,nfSc,h,Option.getD_some]

def InM (t : Term z) : Bool := (nfM t).isSome

def nfMc (t : Term z) : TC := (nfM t).getD .zero

theorem inS_inM {t : Term z} (h : InS t = true) : InM t = true := by
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.1 h
  simp [InM,nfM_of_nfS hc]

theorem nfMc_spec {t : Term z} (h : InM t = true) :
    (nfMc t).Good ∧ tev (nfMc t) = t.eval.val := by
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.1 h
  rw [nfMc,hc,Option.getD_some]
  exact nfM_spec t hc

def cmpM (t u : Term z) : Ordering :=
  TransfiniteVeblenCode.cmp (nfMc t) (nfMc u)

theorem cmpM_spec {t u : Term z} (ht : InM t = true) (hu : InM u = true) :
    cmpM t u = compare t.eval.val u.eval.val := by
  unfold cmpM
  rw [TransfiniteVeblenCode.cmp_spec (nfMc_spec ht).1 (nfMc_spec hu).1,
    (nfMc_spec ht).2,(nfMc_spec hu).2]

/-- Exact comparison of the ranks of admitted literal Candidate A roots. -/
theorem cmpM_rank {t u : Roots} (ht : InM t = true) (hu : InM u = true) {α β : O}
    (ha : HasRankRaw t.rows α) (hb : HasRankRaw u.rows β) :
    cmpM t u = compare α β := by
  rw [(Term.rank_iff t α).1 ha,(Term.rank_iff u β).1 hb]
  exact cmpM_spec ht hu

theorem value_lt_L1 {t : Term z} (h : InM t = true) :
    t.eval.val < LogicUnity.CrossRepo.longMinimum 1 := by
  rw [← (nfMc_spec h).2]
  exact TransfiniteVeblenCodeBridge.eval_lt_L1 _ (nfMc_spec h).1

theorem rank_lt_L1 {t : Roots} (h : InM t = true) {α : O} (ha : HasRankRaw t.rows α) :
    α < LogicUnity.CrossRepo.longMinimum 1 := by
  rw [(Term.rank_iff t α).1 ha]
  exact value_lt_L1 h

theorem node_inM {i : Term z} {k : Term z.under} (hi : InM i = true) (hk : InM k = true) :
    InM (Term.node i k) = true := by
  by_cases hs : InS (Term.node i k) = true
  · exact inS_inM hs
  · obtain ⟨a,ha⟩ := Option.isSome_iff_exists.1 hi
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.1 hk
    simp [InM,nfM,hs,ha,hb]

theorem root_inM {i : Items} (hi : InM i = true) : InM (root i) = true :=
  node_inM rfl (node_inM rfl hi)

theorem om_inM {i : Items} (hi : InM i = true) : InM (Term.om i) = true := by
  by_cases hs : InS (Term.om i) = true
  · exact inS_inM hs
  · obtain ⟨a,ha⟩ := Option.isSome_iff_exists.1 hi
    simp [InM,nfM,hs,ha]

/-- Every accepted mixed forest can be read over every admitted owner. -/
theorem mixed_unit_inM {i : Items} {l : Forest} {K0 : List (TC × TC)} {γ α : TC}
    (hi : InM i = true) (hm : mst l = some (K0,γ,α)) : InM (Term.unit i l) = true := by
  by_cases hs : InS (Term.unit i l) = true
  · exact inS_inM hs
  · obtain ⟨a,ha⟩ := Option.isSome_iff_exists.1 hi
    obtain ⟨c,hc⟩ := readMixed_complete hm a
    simp [InM,nfM,hs,ha,hc]

/-- The next actual copy move after A-R1031's successor-tail witness. -/
def mixedCall : Items :=
  .unit .nil (.mark (.mark .nil C₁) (.node (.copy .nil DeepTermCompare6.k1) .nil))

theorem mixed_is_call : TermCall (root u₁) (root mixedCall) :=
  move_call (.node (.node (.unit (.mark .copy))))

end LogicUnity.CrossRepo.DeepTermMixedStemCompare

import LogicUnity.CrossRepo.BOPathSize
import LogicUnity.CrossRepo.RoadCrossRootLeafCount

/-!
# CROSS-ROOT: tapes of one cone are ordered, and a fuel bound for the navigator to a tape

* `linear`: of two tapes in the cone of a root, the one of larger rank reaches the other.
* `over_child`: a prefix of a child of `P` that is longer than `X` still reaches `X`, if `P` does.
* `navT_enough`: `navT` succeeds with `tapeFuel X.length` if it succeeds at all. (The same bound
  was proved first by Gemini, `navT_bounded`; the short proof here also serves the digits.)
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q R C X : Pat} {x p : O} {m : ℕ}

/-- As `child_long` in `WalkHalt`. -/
theorem long_child (v : Valid P) (tag : Raw.case P = .limit) :
    ∀ (m : ℕ) {R : Pat}, E P (m+1) = some R → P.length + m ≤ R.length
  | 0,R,e => limit_length v tag e
  | m+1,R,e => by
    obtain ⟨Q,d,_⟩ := limit_E_total v tag (m+1)
    have a := long_child v tag m d
    have b := longer v tag d e
    omega

/-- As `child_exists` in `WalkHalt`: a limit tape has a child at every index, as long as that. -/
theorem some_child (v : Valid P) (tag : Raw.case P = .limit) (m : ℕ) :
    ∃ R, rawStep P m = some R ∧ P.length + m ≤ R.length := by
  obtain ⟨R,d,_⟩ := limit_E_total v tag (m+1)
  exact ⟨R,by simpa [rawStep,tag] using d,long_child v tag m d⟩

/-- As `cstep_trans` in `WalkHalt`. -/
theorem cstep_low {s : Step} (h : Root P) (e : cstep P s = some R) :
    Relation.TransGen (StepR rawStep) R P := by
  cases s with
  | call i => exact .single ⟨i,e⟩
  | cut k =>
    have r := cstep_reach h e
    obtain ⟨_,lt,rfl⟩ := cut_iff.mp e
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp r with x|x
    · have := congrArg List.length x
      rw [List.length_take] at this
      omega
    · exact x

theorem reach_froz (h : Root P) (pre : Q <+: P) (w : Reaches P X) : Q <+: X ∨ Reaches Q X := by
  obtain ⟨xs,wx⟩ := reach_walk w
  rcases frozen h pre wx with a|⟨ys,wy⟩
  · exact .inl a
  · exact .inr (walk_reach wy)

/-- **Two tapes of one cone**: the one of larger rank reaches the other. -/
theorem linear : ∀ {R : Pat}, Acc (Relation.TransGen (StepR rawStep)) R → Root R → Reaches R X →
    Reaches R P → HasRankRaw X x → HasRankRaw P p → x < p → Reaches P X := by
  intro R acc
  induction acc with
  | intro R _ ih =>
    intro h wx wp rx rp lt
    have bad : ¬ Reaches X P := fun w => by
      obtain ⟨y,le,ry⟩ := reach_rank w rx
      rw [hasRankRaw_unique rp ry] at lt
      exact absurd lt (not_lt.mpr le)
    rcases reach_cases wx with e|⟨A,⟨i,ei⟩,ra⟩
    · exact (bad (e ▸ wp)).elim
    rcases reach_cases wp with e|⟨B,⟨j,ej⟩,rb⟩
    · exact e ▸ wx
    have hA := h.child ei
    have hB := h.child ej
    rcases Nat.le_total i j with l|l
    · rcases reach_froz hB (child_prefix ei ej l) rb with pre|w
      · exact (reach_pre (h.reached wp) pre hA.valid.base_len).trans ra
      · exact ih A (.single ⟨i,ei⟩) hA ra w rx rp lt
    · rcases reach_froz hA (child_prefix ej ei l) ra with pre|w
      · exact (bad ((reach_pre (h.reached wx) pre hB.valid.base_len).trans rb)).elim
      · exact ih B (.single ⟨j,ej⟩) hB w rb rx rp lt

theorem root_acc (h : Root P) : Acc (Relation.TransGen (StepR rawStep)) P := by
  obtain ⟨_,r⟩ := h.ranked
  exact (raw_calls_accessible r).transGen

theorem acc_loop {α : Type} {r : α → α → Prop} {a : α} (h : Acc r a) : ¬ r a a := by
  induction h with
  | intro a _ ih => exact fun h => ih a h h

/-- A long prefix of a child still reaches the target. -/
theorem over_child (h : Root P) (e : rawStep P m = some C) (pre : Q <+: C) (l : X.length < Q.length)
    (w : Reaches P X) (ne : P ≠ X) : Reaches Q X := by
  have hC := h.child e
  have key : Reaches C X := by
    rcases reach_cases w with q|⟨B,⟨k,ek⟩,rb⟩
    · exact (ne q).elim
    rcases Nat.le_total k m with t|t
    · exact (reach_pre hC (child_prefix ek e t) (h.child ek).valid.base_len).trans rb
    · rcases reach_froz (h.child ek) (child_prefix e ek t) rb with q|q
      · have := q.length_le; have := pre.length_le; omega
      · exact q
  rcases reach_froz hC pre key with q|q
  · have := q.length_le; omega
  · exact q

/-- A prefix longer than the target still reaches it. -/
theorem over_pre (h : Root P) (pre : Q <+: P) (l : X.length < Q.length) (w : Reaches P X) :
    Reaches Q X := by
  rcases reach_froz h pre w with q|q
  · have := q.length_le; omega
  · exact q

/-! ## The navigator -/

theorem pickT_iff {b : ℕ} : pickT P X b = some m ↔ m < b ∧
    (match rawStep P m with
      | some R => !(decide (R <+: X) && !decide (R = X))
      | none => false) = true ∧ ∀ j < m, (match rawStep P j with
      | some R => !(decide (R <+: X) && !decide (R = X))
      | none => false) = false := by
  unfold pickT
  rw [List.find?_range_eq_some]
  simp only [List.mem_range,Bool.not_eq_true']
  tauto

/-- The index is at most the length of the target. -/
theorem pickT_le (v : Valid P) {b : ℕ} (h : pickT P X b = some m) : m ≤ X.length := by
  obtain ⟨_,a,least⟩ := pickT_iff.mp h
  by_contra l
  have q := least X.length (by omega)
  cases c : Raw.case P with
  | limit =>
    obtain ⟨C,e,len⟩ := some_child v c X.length
    rw [e] at q
    have := v.base_len
    have np : ¬ C <+: X := fun p => by have := p.length_le; omega
    simp [np] at q
  | zero => simp [rawStep,c] at a
  | del | successor | M => simp [rawStep,c,show m ≠ 0 by omega] at a

theorem pickT_less {b b' : ℕ} (h : pickT P X b = some m) (l : m < b') : pickT P X b' = some m := by
  rw [pickT_iff] at h ⊢
  exact ⟨l,h.2⟩

/-- The fuel for a target of length `L`. -/
def tapeFuel (L : ℕ) : ℕ := 2*validBound (L+2)+L+3

theorem tapeFuel_mono {L M : ℕ} (h : L ≤ M) : tapeFuel L ≤ tapeFuel M := by
  have := validBound_mono (show L+2 ≤ M+2 by omega)
  unfold tapeFuel; omega

theorem lcp_cut (P X : Pat) (h : lcp P X+1 < P.length) :
    lcp (P.take (lcp P X+1)) X = lcp P X := by
  have a := lcp_le_right P X
  apply le_antisymm
  · by_contra q
    have b := lcp_le_left (P.take (lcp P X+1)) X
    rw [List.length_take] at b
    have c := lcp_le_right (P.take (lcp P X+1)) X
    have e := lcp_take (P.take (lcp P X+1)) X
    rw [show lcp (P.take (lcp P X+1)) X = lcp P X+1 by omega,List.take_take,Nat.min_self] at e
    exact lcp_stop P X (by omega) (by omega) (e ▸ List.take_prefix _ X)
  · have q : X.take (lcp P X) <+: P.take (lcp P X+1) := by
      rw [← lcp_take P X]
      exact List.take_prefix_take_left (Nat.le_succ _)
    have := le_lcp q (List.take_prefix _ X)
    rwa [List.length_take,Nat.min_eq_left a] at this

/-- The tapes at which the run makes a call are different and short, so the run is short. -/
theorem navT_list : ∀ (f : ℕ) {P : Pat} {ms : List Step}, Root P → navT f P X = some ms →
    ∃ ps : List Pat, ps.Nodup ∧ (∀ R ∈ ps, Valid R ∧ R.length ≤ X.length+2 ∧ Reaches P R) ∧
      navT (2*ps.length+X.length+3) P X = some ms ∧
      (P.length ≤ lcp P X+1 → navT (2*ps.length+X.length+2) P X = some ms)
  | f, P, ms, h, e => by
    by_cases dn : P = X
    · have st : ∀ k, navT k P X = some [] := fun k => by cases k <;> rw [navT,if_pos dn]
      rw [st] at e
      exact ⟨[],List.nodup_nil,fun _ m => (List.not_mem_nil m).elim,by rw [st]; exact e,
        fun _ => by rw [st]; exact e⟩
    cases f with
    | zero => rw [navT,if_neg dn] at e; cases e
    | succ f =>
    rw [navT,if_neg dn] at e
    obtain ⟨s,hs,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨R,hR,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨ms,e',rfl⟩ := Option.map_eq_some_iff.mp e
    have rR := cstep_root h hR
    have wR := cstep_reach h hR
    have tR := cstep_low h hR
    obtain ⟨ps,nd,all,run,run'⟩ := navT_list f rR e'
    unfold navTStep at hs
    split_ifs at hs with c1 c2
    · obtain rfl := Option.some.inj hs
      obtain ⟨_,_,tk⟩ := cut_iff.mp hR
      have RX : R = X := by
        have := lcp_take P X
        rw [c1,List.take_length] at this
        rw [← tk]; exact this
      have st : ∀ k, navT k R X = some [] := fun k => by cases k <;> rw [navT,if_pos RX]
      have ems : ms = [] := by rw [st] at e'; exact (Option.some.inj e').symm
      subst ems
      have go : ∀ k, navT (k+1) P X = some [.cut X.length] := fun k => by
        rw [navT,if_neg dn,navTStep,if_pos c1,Option.bind_some,hR,Option.bind_some,st]; rfl
      exact ⟨[],List.nodup_nil,fun _ m => (List.not_mem_nil m).elim,go _,fun _ => go _⟩
    · obtain rfl := Option.some.inj hs
      obtain ⟨_,_,tk⟩ := cut_iff.mp hR
      refine ⟨ps,nd,fun S m => ⟨(all S m).1,(all S m).2.1,wR.trans (all S m).2.2⟩,?_,
        fun l => by omega⟩
      have := run' (by rw [← tk,lcp_cut P X c2,List.length_take]; omega)
      rw [navT,if_neg dn,navTStep,if_neg c1,if_pos c2,Option.bind_some,hR,Option.bind_some,this]
      rfl
    · obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp hs
      have ml := pickT_le h.valid hm
      have go : navT (2*(P::ps).length+X.length+2) P X = some (.call m::ms) := by
        rw [show 2*(P::ps).length+X.length+2 = (2*ps.length+X.length+3)+1 by
          rw [List.length_cons]; omega]
        rw [navT,if_neg dn,navTStep,if_neg c1,if_neg c2,pickT_less hm (by omega),Option.map_some,
          Option.bind_some,hR,Option.bind_some,run]
        rfl
      refine ⟨P::ps,List.nodup_cons.mpr ⟨fun m => ?_,nd⟩,fun S m => ?_,
        navT_mono (Nat.le_succ _) go,fun _ => go⟩
      · refine acc_loop (root_acc h) ?_
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp (all P m).2.2 with q|q
        · rw [q] at tR; exact tR
        · exact q.trans tR
      · rcases List.mem_cons.mp m with rfl|m
        · have := lcp_le_right S X
          exact ⟨h.valid,by omega,Reaches.refl _⟩
        · exact ⟨(all S m).1,(all S m).2.1,wR.trans (all S m).2.2⟩

/-- **The navigator needs no more than `tapeFuel X.length`.** -/
theorem navT_enough {f : ℕ} {ms : List Step} (h : Root P) (e : navT f P X = some ms) :
    navT (tapeFuel X.length) P X = some ms := by
  obtain ⟨ps,nd,all,run,_⟩ := navT_list f h e
  have := nodup_valid_length_le nd fun R m => ⟨(all R m).1,(all R m).2.1⟩
  exact navT_mono (by unfold tapeFuel; omega) run

theorem endpointE_enough (g : Jumps T F) {f : ℕ} {i : CutAddr} (e : endpointE T f X = some i) :
    endpointE T (tapeFuel X.length) X = some i := by
  obtain ⟨ms,h,rfl⟩ := Option.map_eq_some_iff.mp e
  rw [endpointE,navT_enough (rootAt g _).1 h]; rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.linear
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.endpointE_enough

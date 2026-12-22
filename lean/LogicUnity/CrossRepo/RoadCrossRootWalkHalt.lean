import LogicUnity.CrossRepo.RoadCrossRootWalkCut
import LogicUnity.CrossRepo.BOPathSize

/-!
# CROSS-ROOT: the navigator halts on every root, with or without a name

The children of a limit tape strictly increase in length (`BOPath.longer`, already in the
repository). So the child index that the navigator needs is at most the length of the
target, and the search for it needs no fuel.

* `child_long`: the child with index `m` of a valid limit tape `P` has at least
  `P.length + m` rows.
* `navD`: the navigator with the child index bounded by the length of the target, and three
  answers: out of fuel, no name, or a walk with cuts.
* `navD_halts`: on every root it returns an answer for some fuel. `navD_sound`,
  `navD_complete`, `navD_mono`.
* **`navD_decides`**: on a root `P`, the answer "no name" is returned exactly if no successor
  call with child `U` is in the cone of `P`. So "the tape `U` has a name in the cone of `P`"
  is decided, and the walk with cuts is returned when it has.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open BOPath.Notation (pathOf number path_number number_path)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {P Q N U R : Pat} {s : Step} {m : ℕ}

/-- The child with index `m` of a valid limit tape has at least `P.length + m` rows. -/
theorem child_long (v : Valid P) (tag : Raw.case P = .limit) :
    ∀ (m : ℕ) {R : Pat}, E P (m+1) = some R → P.length + m ≤ R.length
  | 0,R,e => limit_length v tag e
  | m+1,R,e => by
    obtain ⟨Q,d,_⟩ := limit_E_total v tag (m+1)
    have a := child_long v tag m d
    have b := longer v tag d e
    omega

/-- The children of a limit tape exist at every index. -/
theorem child_exists (v : Valid P) (tag : Raw.case P = .limit) (m : ℕ) :
    ∃ R, rawStep P m = some R ∧ P.length + m ≤ R.length := by
  obtain ⟨R,d,_⟩ := limit_E_total v tag (m+1)
  exact ⟨R,by simpa [rawStep,tag] using d,child_long v tag m d⟩

/-- One step of the navigator and the tape after it. -/
def nextD (P U : Pat) : Option (Step × Pat) :=
  (navStep (U.length+1) P U).bind fun s => (cstep P s).map fun R => (s,R)

theorem nextD_some {sr : Step × Pat} (h : nextD P U = some sr) :
    navStep (U.length+1) P U = some sr.1 ∧ cstep P sr.1 = some sr.2 := by
  obtain ⟨s,a,b⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨R,c,rfl⟩ := Option.map_eq_some_iff.mp b
  exact ⟨a,c⟩

theorem nextD_of {R : Pat} (a : navStep (U.length+1) P U = some s) (c : cstep P s = some R) :
    nextD P U = some (s,R) := by
  rw [nextD,a,Option.bind_some,c]
  rfl

/-- The navigator with three answers: `none` is "out of fuel", `some none` is "no name",
`some (some ms)` is a walk with cuts. The child index is searched below `U.length + 1`. -/
def navD : ℕ → Pat → Pat → Option (Option (List Step))
  | 0,P,U => if done P U then some (some []) else none
  | f+1,P,U =>
    if done P U then some (some []) else
      match nextD P U with
      | none => some none
      | some sr => (navD f sr.2 U).map (Option.map (sr.1 :: ·))

theorem navD_zero (P U : Pat) : navD 0 P U = if done P U then some (some []) else none := rfl

theorem navD_done (f : ℕ) (dn : done P U = true) : navD f P U = some (some []) := by
  cases f <;> simp [navD,dn]

theorem navD_stop (f : ℕ) (dn : ¬ done P U = true) (e : nextD P U = none) :
    navD (f+1) P U = some none := by
  rw [navD,if_neg dn,e]

theorem navD_step (f : ℕ) (dn : ¬ done P U = true) {sr : Step × Pat} (e : nextD P U = some sr) :
    navD (f+1) P U = (navD f sr.2 U).map (Option.map (sr.1 :: ·)) := by
  rw [navD,if_neg dn,e]

theorem navD_succ : ∀ (f : ℕ) {P : Pat} {r : Option (List Step)}, navD f P U = some r →
    navD (f+1) P U = some r
  | 0,P,r,h => by
    by_cases dn : done P U = true
    · rw [navD_done _ dn] at h ⊢
      exact h
    · rw [navD_zero,if_neg dn] at h
      cases h
  | f+1,P,r,h => by
    by_cases dn : done P U = true
    · rw [navD_done _ dn] at h ⊢
      exact h
    · cases e : nextD P U with
      | none =>
        rw [navD_stop _ dn e] at h ⊢
        exact h
      | some sr =>
        rw [navD_step _ dn e] at h ⊢
        obtain ⟨r',h',rfl⟩ := Option.map_eq_some_iff.mp h
        rw [navD_succ f h']
        rfl

theorem navD_mono {f f' : ℕ} {r : Option (List Step)} (l : f ≤ f') (h : navD f P U = some r) :
    navD f' P U = some r := by
  induction l with
  | refl => exact h
  | step _ ih => exact navD_succ _ ih

theorem navD_sound : ∀ (f : ℕ) {P : Pat} {ms : List Step}, navD f P U = some (some ms) →
    ∃ Q, cwalk P ms = some Q ∧ Raw.case Q = .successor ∧ Q.dropLast = U
  | 0,P,ms,h => by
    by_cases dn : done P U = true
    · rw [navD_done _ dn] at h
      obtain rfl := Option.some.inj (Option.some.inj h)
      exact ⟨P,rfl,(done_iff.mp dn).1,(done_iff.mp dn).2⟩
    · rw [navD_zero,if_neg dn] at h
      cases h
  | f+1,P,ms,h => by
    by_cases dn : done P U = true
    · rw [navD_done _ dn] at h
      obtain rfl := Option.some.inj (Option.some.inj h)
      exact ⟨P,rfl,(done_iff.mp dn).1,(done_iff.mp dn).2⟩
    · cases e : nextD P U with
      | none =>
        rw [navD_stop _ dn e] at h
        cases h
      | some sr =>
        rw [navD_step _ dn e] at h
        obtain ⟨r',h',k⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨ms',rfl,rfl⟩ := Option.map_eq_some_iff.mp k
        obtain ⟨Q,w,cq,d⟩ := navD_sound f h'
        exact ⟨Q,by simp [cwalk,(nextD_some e).2,w],cq,d⟩

theorem cstep_trans (h : Root P) (e : cstep P s = some R) :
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

/-- **The navigator halts on every root.** -/
theorem navD_halts (h : Root P) (U : Pat) : ∃ f r, navD f P U = some r := by
  obtain ⟨a,ra⟩ := h.ranked
  have acc := (raw_calls_accessible ra).transGen
  clear ra
  induction acc with
  | intro P _ ih =>
    by_cases dn : done P U = true
    · exact ⟨0,_,navD_done _ dn⟩
    cases e : nextD P U with
    | none => exact ⟨1,none,navD_stop _ dn e⟩
    | some sr =>
      obtain ⟨_,c⟩ := nextD_some e
      obtain ⟨f,r,k⟩ := ih sr.2 (cstep_trans h c) (cstep_root h c)
      exact ⟨f+1,_,by rw [navD_step _ dn e,k]; rfl⟩

/-- **Completeness with the bounded child index.** -/
theorem navD_complete (c : Raw.case Q = .successor) :
    ∀ {P : Pat}, Acc (Relation.TransGen (StepR rawStep)) P → Root P → Reaches P Q →
      ∃ f ms, navD f P Q.dropLast = some (some ms) := by
  intro P acc
  induction acc with
  | intro P _ ih =>
    intro h w
    by_cases dn : done P Q.dropLast = true
    · exact ⟨0,[],navD_done _ dn⟩
    have ne : P ≠ Q := by
      rintro rfl
      exact dn (done_iff.mpr ⟨c,rfl⟩)
    have hQ := h.reached w
    have hU : Root Q.dropLast := hQ.child (show rawStep Q 0 = some Q.dropLast by simp [rawStep,c])
    have key : ∃ s R, cstep P s = some R ∧ Reaches R Q ∧
        navStep (Q.dropLast.length+1) P Q.dropLast = some s := by
      by_cases long : lcp P Q.dropLast + 1 < P.length
      · have two : 2 ≤ lcp P Q.dropLast := le_lcp h.valid.starts hU.valid.starts
        have e : cstep P (.cut (lcp P Q.dropLast + 1)) = some (P.take (lcp P Q.dropLast + 1)) :=
          cut_iff.mpr ⟨by omega,long,rfl⟩
        have out : ¬ P.take (lcp P Q.dropLast + 1) <+: Q.dropLast := by
          rcases Nat.lt_or_ge (lcp P Q.dropLast) Q.dropLast.length with x|x
          · exact lcp_stop P Q.dropLast (by omega) x
          · intro pre
            have := pre.length_le
            rw [List.length_take] at this
            omega
        refine ⟨_,_,e,?_,by rw [navStep,if_pos long]⟩
        obtain ⟨xs,wx⟩ := reach_walk w
        rcases frozen h (List.take_prefix _ P) wx with pre|⟨ys,wy⟩
        · rw [prefix_drop pre out]
          exact Reaches.refl _
        · exact walk_reach wy
      · rcases reach_cases w with x|⟨C,⟨i,ei⟩,rc⟩
        · exact (ne x).elim
        have hC := h.child ei
        have outC : ¬ C <+: Q.dropLast := by
          intro pc
          obtain ⟨x,rx⟩ := hC.ranked
          obtain ⟨y,ry⟩ := hQ.ranked
          have len : C.length < Q.length := by
            have := pc.length_le
            have := hQ.valid.base_len
            rw [List.length_dropLast] at *
            omega
          have gap := prefix_gap hQ.valid hQ.stable hQ.free ry rx
            (pc.trans (List.dropLast_prefix Q)) hC.valid.base_len len
          obtain ⟨y',le,ry'⟩ := reach_rank rc rx
          rw [hasRankRaw_unique ry ry'] at gap
          exact absurd ((lt_add_one x).trans_le gap) (not_lt.mpr le)
        -- an index at most the length of the target whose child is not a prefix of it
        have small : ∃ j C', j ≤ Q.dropLast.length ∧ j ≤ i ∧ rawStep P j = some C' ∧
            ¬ C' <+: Q.dropLast := by
          rcases Nat.le_total i Q.dropLast.length with x|x
          · exact ⟨i,C,x,le_rfl,ei,outC⟩
          · have tag : Raw.case P = .limit := by
              cases t : Raw.case P with
              | limit => rfl
              | zero => simp [rawStep,t] at ei
              | del | successor | M =>
                have i0 : i = 0 := by
                  by_cases u : i = 0
                  · exact u
                  · simp [rawStep,t,u] at ei
                have := hU.valid.base_len
                omega
            obtain ⟨C',ec,lc⟩ := child_exists h.valid tag Q.dropLast.length
            refine ⟨_,C',le_rfl,x,ec,fun pre => ?_⟩
            have := pre.length_le
            have := h.valid.base_len
            omega
        obtain ⟨j,C',jl,ji,ej,outC'⟩ := small
        obtain ⟨m,pm,le⟩ := pick_exists ej outC'
        obtain ⟨R,em,outR⟩ := pick_some pm
        refine ⟨.call m,R,em,?_,by
          rw [navStep,if_neg long,pick_mono (Nat.succ_le_succ jl) pm]; rfl⟩
        obtain ⟨xs,wx⟩ := reach_walk rc
        rcases frozen hC (child_prefix em ei (le.trans ji)) wx with pre|⟨ys,wy⟩
        · rw [prefix_drop pre outR]
          exact Reaches.refl _
        · exact walk_reach wy
    obtain ⟨s,R,e,rq,stp⟩ := key
    obtain ⟨f,ms,hn⟩ := ih R (cstep_trans h e) (cstep_root h e) rq
    exact ⟨f+1,s::ms,by rw [navD_step _ dn (nextD_of stp e),hn]; rfl⟩

/-- **The navigator decides whether a tape has a name in the cone of a root.** -/
theorem navD_decides (h : Root P) (U : Pat) :
    (∃ f, navD f P U = some none) ↔
      ¬ ∃ Q, Reaches P Q ∧ Raw.case Q = .successor ∧ Q.dropLast = U := by
  obtain ⟨a,ra⟩ := h.ranked
  constructor
  · rintro ⟨f,e⟩ ⟨Q,w,c,rfl⟩
    obtain ⟨f',ms,k⟩ := navD_complete c (raw_calls_accessible ra).transGen h w
    have x := navD_mono (le_max_left f f') e
    have y := navD_mono (le_max_right f f') k
    exact absurd (Option.some.inj (x.symm.trans y)) (by simp)
  · intro no
    obtain ⟨f,r,e⟩ := navD_halts h U
    cases r with
    | none => exact ⟨f,e⟩
    | some ms =>
      obtain ⟨Q,w,c,d⟩ := navD_sound f e
      exact (no ⟨Q,cwalk_reach h w,c,d⟩).elim

/-- When there is a name, the bounded navigator returns one. -/
theorem navD_names (h : Root P) (c : Raw.case Q = .successor) (w : Reaches P Q) :
    ∃ f ms, navD f P Q.dropLast = some (some ms) := by
  obtain ⟨a,ra⟩ := h.ranked
  exact navD_complete c (raw_calls_accessible ra).transGen h w

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.child_long
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.navD_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.navD_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.navD_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.navD_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.navD_decides
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.navD_names

import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainFamily

/-!
# Checks for audit 28, part A

* The rule on diagrams uses no ordinals (scan of the definitions).
* `reached_iff`: in `chained H` the names that become marks are the marks themselves.
* `critical_in`: so the critical names map into `chained H` only if each of them is a mark.
* `act_rule`: the arrow of a word on `chained H` is the rule, for each name whose value is the value of a point of a diagram.
* `one_ord`: over ℕ the relation `Val.one` is R₁, for all values with entries below `first`.
* `any_move`: the relations are kept by every strictly increasing map of the numbers; the words do not matter.
-/

namespace LogicUnity.CrossRepo.MainTrack.Chain.Audit28

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Ordinal

variable {H : Leveled}

theorem skips_iota (w : List ℕ) (x : PointedPattern) : ∃ h : ℕ → ℕ, StrictMono h ∧
    ((chained H).skips w x).iota = slide h x.iota := by
  induction w with
  | nil => exact ⟨id,strictMono_id,(slide_id _).symm⟩
  | cons i w ih =>
    obtain ⟨h,m,e⟩ := ih
    refine ⟨slot H i ∘ h,(slot_mono H i).comp m,?_⟩
    change ((chained H).skip i ((chained H).skips w x)).iota = _
    rw [chained_skip,e,slide_comp]

/-- **Only marks become marks.** -/
theorem reached_iff (x : PointedPattern) : (chained H).Reached x ↔ ∃ n, x.iota = mark n := by
  constructor
  · rintro ⟨w,k,q⟩
    obtain ⟨h,-,e⟩ := skips_iota (H := H) w x
    have q' : ((chained H).skips w x).iota = ((chained H).mark k).iota := q
    rw [e,chained_mark] at q'
    rcases places x.iota with l|⟨n,ρ,l,r⟩|l
    · rw [slide_low l] at q'
      exact absurd (q' ▸ first_mark k) (not_le.mpr l)
    · rw [r,slide_at n l,← add_zero (mark k)] at q'
      exact ⟨n,by rw [r,(mark_inj l first_pos q').2,add_zero]⟩
    · rw [slide_high l] at q'; exact ⟨k,q'⟩
  · rintro ⟨n,e⟩
    exact ⟨[],n,e.trans (chained_mark H n).symm⟩

/-- **The critical names map into `chained H` only if each of them is a mark.** -/
theorem critical_in {f : (critical H).Name → PointedPattern} (m : IsMap (critical H) (chained H) f)
    (x : (critical H).Name) : ∃ n, x = (critical H).mark n := by
  have T := chained_frame H
  obtain ⟨w,n,e⟩ := (critical_laws H).reached x
  have r : (chained H).Reached (f x) := by
    refine ⟨w,n,?_⟩
    have key : ∀ w, (chained H).same (f ((critical H).skips w x)) ((chained H).skips w (f x)) := by
      intro w
      induction w with
      | nil => exact T.equiv.refl _
      | cons i w ih => exact T.equiv.trans (m.skip i _) (T.skip_same i ih)
    exact T.equiv.trans (T.equiv.symm (key w)) (T.equiv.trans ((m.same _ _).mpr e) (m.mark n))
  obtain ⟨k,h⟩ := (reached_iff _).mp r
  refine ⟨k,(m.same _ _).mp ?_⟩
  exact T.equiv.trans (show (f x).iota = ((chained H).mark k).iota from h.trans (chained_mark H k).symm) (T.equiv.symm (m.mark k))

/-- **The arrow of a word is the rule** on each name whose value is the value of a point of a diagram. -/
theorem act_rule (c : Code) (D : Diag ℕ) {S : Finset ℕ} {a : Pt ℕ} (ha : a ∈ (full D S).U) {x : PointedPattern}
    (e : x.iota = lab id D a) : ((chained H).act c x).iota =
      lab id (D.map (OrderEmbedding.ofStrictMono (point H c) (point_mono c))) (a.map (point H c)) := by
  rw [chained_act,e]
  exact (lab_move (OrderEmbedding.ofStrictMono (point H c) (point_mono c)) ha).symm

/-- A value whose entries lie below `first`. -/
def Fit : Val ℕ → Prop
  | .low a => a < first
  | .mid _ a => a < first
  | _ => True

/-- **Over ℕ the relation on values is R₁.** -/
theorem one_ord {a b : Val ℕ} (ha : Fit a) (hb : Fit b) : a.one b ↔ R1 a.ord b.ord := by
  have mt (n : ℕ) : mark n < top := mark_top_lt n
  have inn {n : ℕ} {ρ w : Ordinal.{0}} (l : ρ < first) (h : mark (n+1) ≤ w) : ρ = 0 ∧ w ≤ top ↔ R1 (mark n + ρ) w := by
    rcases zero_or ρ with p|rfl
    · exact iff_of_false (fun h => p.ne' h.1) (inner_free n p l h)
    · rw [add_zero,mark_one n ((mark_mono (Nat.lt_succ_self n)).le.trans h)]; simp
  have no {x y : Ordinal.{0}} (l : y < x) : ¬ R1 x y := fun r => absurd (R1_le r) (not_le.mpr l)
  have bt {n : ℕ} {ρ : Ordinal.{0}} (l : ρ < first) : mark n + ρ < base := (block_lt l).trans (mark_base _)
  cases a with
  | low a =>
    cases b with
    | low b => exact Iff.rfl
    | mid n b => exact iff_of_false id (low_free ha ((first_mark n).trans le_self_add))
    | base => exact iff_of_false id (low_free ha first_base.le)
    | top => exact iff_of_false id (low_free ha (first_base.trans base_top).le)
  | mid m a =>
    cases b with
    | low b => exact iff_of_false id (no (lt_of_lt_of_le hb ((first_mark m).trans le_self_add)))
    | mid n b =>
      change (a = 0 ∧ m ≤ n) ∨ (m = n ∧ 0 < a ∧ R1 a b) ↔ R1 (mark m + a) (mark n + b)
      rcases lt_trichotomy m n with l|rfl|l
      · rw [← inn ha ((mark_mono.monotone (Nat.succ_le_of_lt l)).trans le_self_add)]
        have : mark n + b ≤ top := ((bt hb).trans base_top).le
        simp [l.le,l.ne,this]
      · rcases zero_or a with p|rfl
        · rcases le_or_gt a b with q|q
          · rw [inner_iff m p q hb]; simp [p,p.ne']
          · refine iff_of_false ?_ (no ((add_lt_add_iff_left _).mpr q))
            rintro (h|h)
            · exact p.ne' h.1
            · exact no q h.2.2
        · rw [add_zero,mark_one m le_self_add]
          exact iff_of_true (Or.inl ⟨rfl,le_rfl⟩) ((bt hb).trans base_top).le
      · refine iff_of_false ?_ (no ((block_lt hb).trans_le ((mark_mono.monotone (Nat.succ_le_of_lt l)).trans le_self_add)))
        rintro (h|h)
        · exact absurd h.2 (not_le.mpr l)
        · exact l.ne' h.1
    | base => exact (by simp [base_top.le] : a = 0 ↔ a = 0 ∧ base ≤ top).trans (inn ha (mark_base _).le)
    | top => exact (by simp : a = 0 ↔ a = 0 ∧ top ≤ top).trans (inn ha (mt _).le)
  | base =>
    cases b with
    | low b => exact iff_of_false id (no (lt_of_lt_of_le hb first_base.le))
    | mid n b => exact iff_of_false id (no (bt hb))
    | base => exact iff_of_true trivial (R1_refl _)
    | top => exact iff_of_true trivial (R2_R1 base_two)
  | top =>
    cases b with
    | low b => exact iff_of_false id (no (lt_of_lt_of_le hb (first_base.trans base_top).le))
    | mid n b => exact iff_of_false id (no ((bt hb).trans base_top))
    | base => exact iff_of_false id (no base_top)
    | top => exact iff_of_true trivial (R1_refl _)

/-- **Every strictly increasing map of the numbers** acts; that it comes from a word plays no part. -/
theorem any_move (h : ℕ → ℕ) (m : StrictMono h) : StrictMono (slide h) ∧ (∀ x < coreBound, slide h x < coreBound) ∧
    ∀ a b, (R1 (slide h a) (slide h b) ↔ R1 a b) ∧ (R2 (slide h a) (slide h b) ↔ R2 a b) :=
  ⟨slide_mono m,fun _ l => slide_lt l,slide_rel m⟩

end LogicUnity.CrossRepo.MainTrack.Chain.Audit28

#print axioms LogicUnity.CrossRepo.MainTrack.Chain.Audit28.reached_iff
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.Audit28.critical_in
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.Audit28.act_rule
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.Audit28.one_ord
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.Audit28.any_move

/-! ### Which definitions use ordinals (proofs are skipped) -/

open Lean Elab Command in
/-- The constants that the types and the values of definitions rest on; proofs of theorems are not entered. -/
partial def deps (env : Environment) (n : Name) (s : NameSet) : NameSet :=
  if s.contains n then s else
    let s := s.insert n
    match env.find? n with
    | some (.thmInfo t) => t.type.getUsedConstants.foldl (fun s m => deps env m s) s
    | some c =>
      let u := c.type.getUsedConstants ++ (match c.value? with | some v => v.getUsedConstants | none => #[])
      let u := u ++ (match c with | .inductInfo i => i.ctors.toArray | _ => #[])
      u.foldl (fun s m => deps env m s) s
    | none => s

open Lean Elab Command in
elab "#ordinals " ns:ident* : command => do
  let env ← getEnv
  for i in ns do
    let n ← liftCoreM (realizeGlobalConstNoOverload i)
    let s := deps env n {}
    let lev := s.toList.any fun m => m.components.getLast? == some `Leveled
    logInfo m!"{n}: Ordinal {s.contains ``Ordinal}, R1 {s.contains ``Alexander313.Carlson.R1}, Leveled {lev}"

open LogicUnity.CrossRepo.MainTrack.Chain in
#ordinals LogicUnity.CrossRepo.MainTrack.Chain.Small Diag Diag.map Pt Pt.map Pt.enc rule₁ rule₂ full Named Named.map Val.one Named.value chained chainOrd

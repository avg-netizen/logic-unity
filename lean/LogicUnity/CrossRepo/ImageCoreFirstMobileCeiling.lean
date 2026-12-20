import LogicUnity.CrossRepo.ImageCoreCofinalLiftRoomRecovery

/-!
# Uniqueness, exact descent ceiling, and room-failure dichotomy for `FirstMobile`

In the `ImageCore` stage-1 invariance line (`JOINTPINS + stage-1 INVARIANCE`, `I` side,
continuing A-R1987 / `ImageCoreCofinalLiftRoomRecovery`), we establish:

1. `FirstMobile.unique`: for fixed `(b, x, z)`, at most one `r` satisfies `FirstMobile b x z r`.
2. `FirstMobile.descendsTo_le`: every `p ∈ [x, r]` satisfies `DescendsTo b x z p`, including
   `r` itself.
3. `FirstMobile.descends_through_reachMax`: if `r < leastPosCoreI reg` and `r ≤ z`, then
   every `p ∈ [x, reachMax reg r]` inherits all terminal facts `Fact (xs ++ [z]) l` with
   proper labels in `[b, x)`.
4. `FirstMobile.reachBound_le_of_failure`: consequently, the earliest roof `p ≥ x` at which
   such a terminal fact can fail satisfies `reachBound reg r ≤ p`.
5. `FixedBoundary.descent_or_unique_firstMobile`: exact dichotomy for any `FixedBoundary b x z`
   with `Stopped x` and `x ≤ z` between global descent across `[x, z]` (equivalently, no
   `FirstMobile` below `z`) and a unique `FirstMobile b x z r` with `r < z`.
6. `FirstRoom.no_room_at_firstMobile`, `FirstRoom.cofinal_tests_below_firstMobile`, and
   `FirstRoom.sharp_failure_dichotomy`: under `FirstRoom`, if a terminal fact from `z` over
   `[b, stepUp reg q]` fails at `p ∈ [run reg q 2, D]` with `p ≤ z`, then either a next
   admissible room lies in `(stepUp reg q, z)` or there is a unique `FirstMobile` barrier `r`
   strictly below `p` with `reachBound reg r ≤ p`, `¬ (Tests F d r ∧ PinRoom G r)`, full
   terminal descent across `[run reg q 2, reachMax reg r]`, cofinal `F`-test preservation and
   descent below `r`, and the activity/Beyond witness of `FirstRoom.recovery`.
7. `Gap.latePivot_room_descent_obstruction`: connects `Gap` + `LatePivot` directly to
   cofinally many `FirstRoom` cuts with `DifferentProfiles D x`, `Contact x` (when `¬Contact D`),
   and the sharp failure dichotomy up to `D`.
-/

namespace LogicUnity.CrossRepo.ImageCoreFirstMobileCeiling

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreReachMaxAndMinimalScreen
open ImageCoreCofinalLift

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r r₁ r₂ x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

/-- For fixed `(b, x, z)`, `FirstMobile b x z r` uniquely determines `r`. -/
theorem firstMobile_unique (v₁ : FirstMobile b x z r₁) (v₂ : FirstMobile b x z r₂) :
    r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with h | rfl | h
  · exact (v₁.mobile (v₂.lower r₁ v₁.high.le h v₁.stop)).elim
  · rfl
  · exact (v₂.mobile (v₁.lower r₂ v₂.high.le h v₂.stop)).elim

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

include reg in
/-- Every `p ∈ [x, r]` satisfies `DescendsTo b x z p` when `r` is `FirstMobile b x z r`. -/
theorem firstMobile_descendsTo_le (s : FixedBoundary b x z) (v : FirstMobile b x z r)
    (xp : x ≤ p) (pr : p ≤ r) : DescendsTo b x z p :=
  s.through_roots reg v.start xp (fun t xt tp st => v.lower t xt (tp.trans_le pr) st)

include reg in
/-- In particular, `r` itself satisfies `DescendsTo b x z r`. -/
theorem firstMobile_descendsTo_self (s : FixedBoundary b x z) (v : FirstMobile b x z r) :
    DescendsTo b x z r :=
  firstMobile_descendsTo_le reg s v v.high.le le_rfl

/-- Every `p ∈ [x, reachMax reg r]` inherits every terminal fact from `z` over `[b, x)`. -/
theorem firstMobile_descends_through_reachMax (s : FixedBoundary b x z)
    (v : FirstMobile b x z r) (rd : r < D) (rz : r ≤ z)
    (xp : x ≤ p) (pm : p ≤ reachMax reg r)
    (lim : ∀ a ∈ xs, b ≤ a ∧ a < x) (h : Fact (xs ++ [z]) l) :
    Fact (xs ++ [p]) l := by
  rcases le_total p r with pr | rp
  · exact firstMobile_descendsTo_le reg s v xp pr z (pr.trans rz) le_rfl xs l lim h
  · have hr : Fact (xs ++ [r]) l :=
      firstMobile_descendsTo_self reg s v z rz le_rfl xs l lim h
    exact lift_fact ((reach_reachMax reg rd).trim rp pm) hr

/-- Consequently, any roof `p ≥ x` where `Fact (xs ++ [z]) l` fails must lie at or above
`reachBound reg r`. -/
theorem firstMobile_reachBound_le_of_failure (s : FixedBoundary b x z)
    (v : FirstMobile b x z r) (rd : r < D) (rz : r ≤ z)
    (xp : x ≤ p) (lim : ∀ a ∈ xs, b ≤ a ∧ a < x)
    (h : Fact (xs ++ [z]) l) (no : ¬ Fact (xs ++ [p]) l) :
    reachBound reg r ≤ p := by
  have pm : reachMax reg r < p := lt_of_not_ge fun le_m =>
    no (firstMobile_descends_through_reachMax reg s v rd rz xp le_m lim h)
  exact le_of_not_gt fun lt_b => (reachMax_covBy_reachBound reg rd).2 pm lt_b

include reg in
/-- Exact dichotomy for a `FixedBoundary b x z` with `Stopped x`:
either `DescendsTo b x z p` holds for all `p ∈ [x, z]` (and no `FirstMobile` exists below `z`),
or there is a unique `r < z` with `FirstMobile b x z r` and `DescendsTo b x z p` holds for all
`p ∈ [x, r]`. -/
theorem fixedBoundary_descent_or_unique_firstMobile (s : FixedBoundary b x z)
    (sx : Stopped x) :
    ((∀ p, x ≤ p → p ≤ z → DescendsTo b x z p) ∧ (∀ r < z, ¬ FirstMobile b x z r)) ∨
    (∃! r, r < z ∧ FirstMobile b x z r) := by
  by_cases h : ∀ t, x ≤ t → t < z → Stopped t → RootFloor b z t
  · refine .inl ⟨fun p xp pz => s.through_roots reg sx xp
      (fun t xt tp st => h t xt (tp.trans_le pz) st), ?_⟩
    intro r rz fm
    exact fm.mobile (h r fm.high.le rz fm.stop)
  · push Not at h
    let A : Set Ω := {t | x ≤ t ∧ t < z ∧ Stopped t ∧ ¬ RootFloor b z t}
    obtain ⟨t₀, xt₀, t₀z, st₀, nrf₀⟩ := h
    have hne : A.Nonempty := ⟨t₀, xt₀, t₀z, st₀, nrf₀⟩
    let r := wellFounded_lt.min A hne
    have hr : r ∈ A := wellFounded_lt.min_mem A hne
    have xr : x < r := hr.1.lt_of_ne (fun e => hr.2.2.2 (e ▸ s.floor.root))
    have fm : FirstMobile b x z r :=
      ⟨sx, xr, hr.2.2.1, hr.2.2.2, fun y xy yr sy =>
        of_not_not fun nrf =>
          wellFounded_lt.not_lt_min A (show y ∈ A from ⟨xy, yr.trans hr.2.1, sy, nrf⟩) yr⟩
    exact .inr ⟨r, ⟨hr.2.1, fm⟩, fun r' ⟨_, fm'⟩ => firstMobile_unique fm' fm⟩

/-- Under `BeforeNextRoom`, a `FirstMobile` point `r < z` above `run reg q 2` cannot itself
satisfy `Tests F d r ∧ PinRoom G r`. -/
theorem firstRoom_no_room_at_firstMobile (n : BeforeNextRoom reg d q z G F)
    (fm : FirstMobile b (run reg q 2) z r) (rz : r < z) :
    ¬ (Tests F d r ∧ PinRoom G r) := by
  rintro ⟨tr, pr⟩
  exact n r ((run_cov reg q 1).1.trans fm.high) rz tr pr

/-- Below a `FirstMobile` point `r < D` above `run reg q 2`, points preserving `Tests F r p`
and `DescendsTo b (run reg q 2) z p` are cofinal in `r`. -/
theorem firstRoom_cofinal_tests_below_firstMobile (v : FirstRoom d b x G F) (u : Pin x q)
    (k : Fits G x q) (n : BeforeNextRoom reg d q z G F)
    (fm : FirstMobile b (run reg q 2) z r) (rd : r < D) (ar : a < r) :
    ∃ p, a < p ∧ p < r ∧ Tests F r p ∧ DescendsTo b (run reg q 2) z p :=
  fm.old reg rd (v.fixed reg u k n) v.low ar

/-- Sharp failure dichotomy for `FirstRoom`: if a terminal fact from `z` with proper labels in
`[b, stepUp reg q]` fails at `p ∈ [run reg q 2, D]` (`p ≤ z`), then either there is a next
admissible room strictly between `stepUp reg q` and `z`, or there is a unique `FirstMobile`
barrier `r < z` with `reachBound reg r ≤ p`, no next room at `r`, full terminal descent
across `[run reg q 2, reachMax reg r]`, cofinal `F`-tests and descent below `r`, and the
activity/`Beyond` witness below `r`. -/
theorem firstRoom_sharp_failure_dichotomy (v : FirstRoom d b x G F) (u : Pin x q)
    (k : Fits G x q) (m : run reg q 2 ≤ p) (pd : p ≤ D) (pz : p ≤ z)
    (lim : ∀ a ∈ xs, b ≤ a ∧ a ≤ stepUp reg q)
    (h : Fact (xs ++ [z]) l) (no : ¬ Fact (xs ++ [p]) l) :
    (∃ y, stepUp reg q < y ∧ y < z ∧ Tests F d y ∧ PinRoom G y) ∨
    (∃! r, r < z ∧ FirstMobile b (run reg q 2) z r) ∧
    (∃ t r, run reg q 2 < t ∧ t ≤ r ∧ r < p ∧ reachBound reg r ≤ p ∧
      FirstMobile b (run reg q 2) z r ∧
      ¬ (Tests F d r ∧ PinRoom G r) ∧
      (∀ w, run reg q 2 ≤ w → w ≤ reachMax reg r → Fact (xs ++ [w]) l) ∧
      (∀ a < r, ∃ w, a < w ∧ w < r ∧ Tests F r w ∧ DescendsTo b (run reg q 2) z w) ∧
      (∀ a < t, ∃ y, a < y ∧ y < t ∧ Active y) ∧
      (t = r ∧ Active r ∨ ∃ y, Beyond reg t y r)) := by
  by_cases n : BeforeNextRoom reg d q z G F
  · right
    have fb : FixedBoundary b (run reg q 2) z := v.fixed reg u k n
    have sx : Stopped (run reg q 2) := (v.endpoint reg u k).next reg
    have lim' : ∀ a ∈ xs, b ≤ a ∧ a < run reg q 2 :=
      fun a ia => ⟨(lim a ia).1, (lim a ia).2.trans_lt (run_cov reg q 1).1⟩
    obtain ⟨t, r, xt, tr, rp, _, fm, _, hact, hcase⟩ :=
      fb.recovery reg sx m pd pz lim' h no
    have rz : r < z := rp.trans_le pz
    have rd : r < D := rp.trans_le pd
    have huniq : ∃! r', r' < z ∧ FirstMobile b (run reg q 2) z r' :=
      ⟨r, ⟨rz, fm⟩, fun r' ⟨_, fm'⟩ => firstMobile_unique fm' fm⟩
    have hrb : reachBound reg r ≤ p :=
      firstMobile_reachBound_le_of_failure reg fb fm rd rz.le m lim' h no
    have hnoroom : ¬ (Tests F d r ∧ PinRoom G r) :=
      firstRoom_no_room_at_firstMobile reg n fm rz
    have hdesc : ∀ w, run reg q 2 ≤ w → w ≤ reachMax reg r → Fact (xs ++ [w]) l :=
      fun w xw wm => firstMobile_descends_through_reachMax reg fb fm rd rz.le xw wm lim' h
    have hcof : ∀ a < r, ∃ w, a < w ∧ w < r ∧ Tests F r w ∧ DescendsTo b (run reg q 2) z w :=
      fun a ar => firstRoom_cofinal_tests_below_firstMobile reg v u k n fm rd ar
    exact ⟨huniq, t, r, xt, tr, rp, hrb, fm, hnoroom, hdesc, hcof, hact, hcase⟩
  · left
    unfold BeforeNextRoom at n
    push Not at n
    exact n

/-- Combined `Gap` + `LatePivot` room-and-descent obstruction: above every `a ∈ [b, D)` and
finite `F ≤ a`, there is a `FirstRoom D b' x G F` with `a < b' ≤ x < D`, `Cut x`,
`FirstPivot x G q`, `ExactEnd reg (reachRoot reg x) q`, `DifferentProfiles D x`,
`¬ Contact D → Contact x`, and either a further admissible room below `D` or a `FixedBoundary`
at `run reg q 2` obeying the global-descent vs. unique-`FirstMobile` dichotomy up to `D`. -/
theorem gap_latePivot_room_descent_obstruction (u : Gap D O (Set.Ioo b D) z)
    (lp : LatePivot reg G z) (ba : b ≤ a) (ad : a < D) (low : ∀ t ∈ F, t ≤ a) :
    ∃ b' x q, a < b' ∧ x < D ∧ FirstRoom D b' x G F ∧
      Cut x ∧ FirstPivot x G q ∧ ExactEnd reg (reachRoot reg x) q ∧
      DifferentProfiles D x ∧ (¬ Contact D → Contact x) ∧
      ((∃ y, stepUp reg q < y ∧ y < D ∧ Tests F D y ∧ PinRoom G y) ∨
        (FixedBoundary b' (run reg q 2) D ∧
          (((∀ p, run reg q 2 ≤ p → p ≤ D → DescendsTo b' (run reg q 2) D p) ∧
              (∀ r < D, ¬ FirstMobile b' (run reg q 2) D r)) ∨
            (∃! r, r < D ∧ FirstMobile b' (run reg q 2) D r)))) := by
  obtain ⟨b', x, ab', xd, fr⟩ := first_room reg lp.1 low ad
  obtain ⟨q, fp, ee⟩ := fr.pivot reg
  have sc : Cut x := fr.cut reg
  have bx : b < x := ba.trans_lt (ab'.trans_le fr.above)
  have hprof : DifferentProfiles D x :=
    different_of_not_same (u.profiles reg lp bx xd sc fr.room)
  have hcont : ¬ Contact D → Contact x :=
    fun hnc => u.contacts reg lp hnc bx xd sc fr.room
  refine ⟨b', x, q, ab', xd, fr, sc, fp, ee, hprof, hcont, ?_⟩
  by_cases n : BeforeNextRoom reg D q D G F
  · right
    have fb : FixedBoundary b' (run reg q 2) D := fr.fixed reg fp.pin fp.fits n
    exact ⟨fb, fixedBoundary_descent_or_unique_firstMobile reg fb (ee.next reg)⟩
  · left
    unfold BeforeNextRoom at n
    push Not at n
    exact n

end LogicUnity.CrossRepo.ImageCoreFirstMobileCeiling

#print axioms LogicUnity.CrossRepo.ImageCoreFirstMobileCeiling.firstMobile_unique
#print axioms LogicUnity.CrossRepo.ImageCoreFirstMobileCeiling.firstMobile_descendsTo_le
#print axioms LogicUnity.CrossRepo.ImageCoreFirstMobileCeiling.firstMobile_descendsTo_self
#print axioms LogicUnity.CrossRepo.ImageCoreFirstMobileCeiling.firstMobile_descends_through_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreFirstMobileCeiling.firstMobile_reachBound_le_of_failure
#print axioms LogicUnity.CrossRepo.ImageCoreFirstMobileCeiling.fixedBoundary_descent_or_unique_firstMobile
#print axioms LogicUnity.CrossRepo.ImageCoreFirstMobileCeiling.firstRoom_no_room_at_firstMobile
#print axioms LogicUnity.CrossRepo.ImageCoreFirstMobileCeiling.firstRoom_cofinal_tests_below_firstMobile
#print axioms LogicUnity.CrossRepo.ImageCoreFirstMobileCeiling.firstRoom_sharp_failure_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreFirstMobileCeiling.gap_latePivot_room_descent_obstruction

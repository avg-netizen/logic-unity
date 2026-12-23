import LogicUnity.CrossRepo.RoadCrossRootIncInner
import LogicUnity.CrossRepo.RoadCrossRootWqoXlow
import LogicUnity.CrossRepo.RoadCrossRootLeafOut
/-!
# CROSS-ROOT: the classes of the limit programs have members

A law `LimitLawOn K f` says something only about targets in `K`: valid tapes with a rank below the height. For each class below that had no member
in the library, one target in it: `closingG_ex`, `twice_ex`, `indexG_ex`, `epsG_ex`, `innerG_ex`, `epsC_ex`, `innerC_ex`, `innerW_ex`, `self_ex`.
Bases: the Mixed tape `move seed seed`, or the self-position base of level 0. For `ExprG`, `SameG`, `FixG` and `WordG` see `expr_first`, `same_first`
with `sameG_names`, `fixed_raise` with `fixG_names`, and `word_first` with `wordG_names`.
No member of `ReaderClosing` is known; over the self-position bases the reading closing row is a composite input (`reader_composite`).
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {U : Pat} {x z δ : O}

theorem target_of (b : Block U x) (l : x < height εF) : Target (stem++U) x := ⟨b.root.valid,b.rank,l⟩

/-- The base `move seed seed`. -/
theorem first_desc : describe (epsStep 5) (stem ++ mRows epsStep) = some (form first) := by
  rw [mRows_tape]; exact describe_out epsilon_jump first_legal

theorem first_rec : recognized epsStep (stem ++ mRows epsStep) = true := by
  change (describe (epsStep 5) (stem ++ mRows epsStep)).isSome = true
  rw [first_desc]; rfl

theorem first_base : ∃ z, Block (mRows epsStep) z ∧ (ω:O)^z = z ∧ 0 < (mRows epsStep).length ∧ coreBound ≤ z ∧ z < height εF ∧
    z < sectionAfter εF coreBound coreBound 1 := by
  obtain ⟨h,e,l⟩ := base_of_described first_desc
  have g := epsilon_jump
  have r : HasRankRaw (stem ++ mRows epsStep) (first.rank εF) := by
    rw [mRows_tape]; exact (Mixed.literal g first first_legal).2
  have q := hasRankRaw_unique h.rank r
  have j := linked_level factor_block factor_block g
  refine ⟨_,h,e,l,?_,by rw [q]; exact Mixed.below_height g first,?_⟩
  · rw [q,first_rank g]; exact (next_spec j.normal coreBound).1.1.le
  · rw [q,first_rank g]
    refine lt_of_le_of_lt ((next_spec j.normal coreBound).2 ⟨((section_tail g.normal g.eps _ _ _).mp ⟨0,rfl⟩).1,_,rfl⟩) ?_
    exact j.normal.strictMono ((add_lt_add_iff_left _).mpr zero_lt_one)

theorem offset_le {G : O → O} (n : IsNormal G) (z : O) : offset G z ≤ z+1 :=
  (offset_spec n z).2 ((lt_add_one z).trans_le n.strictMono.le_apply)

theorem index_low {G : O → O} (n : IsNormal G) (hz : z < height εF) (hd : δ < height εF) : offset G z + δ < height εF :=
  Gen.height_add ((offset_le n z).trans_lt (Gen.height_add hz Gen.one_low)) hd

theorem level_low (hd : δ < height εF) : level coreBound εF coreBound δ < height εF := by
  have g := epsilon_jump
  have j := linked_level factor_block factor_block g
  refine lt_of_le_of_lt (j.normal.monotone (le_add_self (a:=δ) (b:=offset (level coreBound εF coreBound) coreBound))) ?_
  exact Gen.Wide.height_point 0 Gen.core_low Gen.core_low hd

theorem omega_low : (ω:O) < height εF := ((omega0_lt_epsilon _).trans power_lt_core).trans Gen.core_low
theorem omega_pow_low : (ω:O)^(ω:O) < height εF := Gen.height_opow omega_low omega_low

theorem seed_step : Jumps (gStep .seed .seed) (level coreBound εF coreBound) := by
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := led_data (p:=.seed) (q:=.seed) rfl rfl le_rfl
  have j := linked_level hV hV g
  rwa [show Src.seed.term.rank εF = coreBound from seed_rank g] at j

/-- The self-position base of level 0. -/
theorem self_base : ∃ z, Block (gBase .seed 0 0) z ∧ (ω:O)^z = z ∧ 0 < (gBase .seed 0 0).length ∧ z < height εF := by
  rw [gBase,seqB_zero]
  exact ⟨_,pb_block epsilon_jump 0,Gen.zr_pow,pb_len _ _,Gen.path_outside.2.1.2.2⟩

theorem closingG_ex : ∃ P x, ClosingG P ∧ Target P x := by
  obtain ⟨z,h,e,l,lo,hz,hi⟩ := first_base
  have s : Src.seed.term.rank εF = coreBound := seed_rank epsilon_jump
  have t := target_of (jump_close seed_step h e l) (level_low (index_low seed_step.normal hz omega_low))
  exact ⟨_,_,closingG_led (U:=mRows epsStep) (p:=.seed) (q:=.seed) (t:=1) (n₀:=0) rfl rfl le_rfl (goodBase_mixed first_rec 0)
    (.old (Covered.mixed first_rec)) h.rank (by rw [s]; exact lo) (by rw [s]; exact_mod_cast hi),t⟩

theorem indexG_ex : ∃ P x, IndexG P ∧ Target P x := by
  obtain ⟨z,h,e,l,lo,hz,hi⟩ := first_base
  have s : Src.seed.term.rank εF = coreBound := seed_rank epsilon_jump
  obtain ⟨hV,_⟩ := led_data (p:=.seed) (q:=.seed) rfl rfl le_rfl
  rw [s] at hV
  have t := target_of (index_any seed_step h e l hV ((epsilon_pos _).trans power_lt_core)).1
    (level_low (index_low seed_step.normal hz (Gen.height_times Gen.core_low)))
  exact ⟨_,_,indexG_led (U:=mRows epsStep) (p:=.seed) (q:=.seed) (r:=.seed) (t:=1) (n₀:=0) rfl rfl le_rfl rfl le_rfl (goodBase_mixed first_rec 0)
    (.old (Covered.mixed first_rec)) h.rank (by rw [s]; exact lo) (by rw [s]; exact_mod_cast hi),t⟩

theorem epsG_ex : ∃ P x, EpsG P ∧ Target P x := by
  obtain ⟨z,h,e,l,_,hz,_⟩ := first_base
  exact ⟨_,_,⟨mRows epsStep,.atom (),_,rfl,first_desc⟩,
    target_of (jump_close epsilon_jump h e l) (Gen.Wide.height_index (index_low epsilon_jump.normal hz omega_low))⟩

theorem inner_target {U : Pat} (h : Block U z) (e : (ω:O)^z = z) (l : 0 < U.length) (hz : z < height εF) : ∃ x, Target (innerTape U) x := by
  obtain ⟨α,rfl⟩ := eps_form e
  exact ⟨_,target_of (inner_close h l) (Gen.Wide.height_index (Gen.height_add (epsilon_jump.normal.strictMono.le_apply.trans_lt hz) omega_pow_low))⟩

theorem innerG_ex : ∃ P x, InnerG P ∧ Target P x := by
  obtain ⟨z,h,e,l,_,hz,_⟩ := first_base
  obtain ⟨x,t⟩ := inner_target h e l hz
  exact ⟨_,x,⟨_,_,rfl,first_desc⟩,t⟩

theorem epsC_ex : ∃ P x, EpsC P ∧ Target P x := by
  obtain ⟨z,h,e,l,hz⟩ := self_base
  exact ⟨_,_,⟨.seed,0,0,0,.atom (),rfl,le_rfl,rfl⟩,
    target_of (jump_close epsilon_jump h e l) (Gen.Wide.height_index (index_low epsilon_jump.normal hz omega_low))⟩

theorem innerC_ex : ∃ P x, InnerC P ∧ Target P x := by
  obtain ⟨z,h,e,l,hz⟩ := self_base
  obtain ⟨x,t⟩ := inner_target h e l hz
  exact ⟨_,x,⟨.seed,0,0,0,rfl,le_rfl,rfl⟩,t⟩

theorem innerW_ex : ∃ P x, InnerW P ∧ Target P x := by
  obtain ⟨z,h,e,l,_,hz,_⟩ := first_base
  exact ⟨_,_,⟨mRows epsStep,.seed,.seed,rfl,rfl,rfl,first_rec⟩,
    target_of (inner_jump seed_step h e l) (level_low (index_low seed_step.normal hz omega_pow_low))⟩

/-- The closing row over the same step taken twice. -/
theorem twice_ex : ∃ P x, TwiceClosing P ∧ Target P x := by
  obtain ⟨z,h,e,l,lo,hz,hi⟩ := first_base
  have s : Src.seed.term.rank εF = coreBound := seed_rank epsilon_jump
  have t := target_of (twice_jump seed_step ⟨h,e,l⟩) (level_low (index_low seed_step.normal hz omega_low))
  refine ⟨_,_,?_,t⟩
  have k := closingG_led (U:=mRows epsStep) (p:=.seed) (q:=.seed) (t:=1) (n₀:=0) rfl rfl le_rfl (goodBase_mixed first_rec 0)
    (.old (Covered.mixed first_rec)) h.rank (by rw [s]; exact lo) (by rw [s]; exact_mod_cast hi)
  have q : twiceTry (stem ++ closeAt (mRows epsStep) (two (gStep .seed .seed) (gStep .seed .seed) (slot (mRows epsStep)))) .seed .seed 0 =
      some (closingTape (mRows epsStep) (Src.im4 epsStep .seed) (Src.im4 epsStep .seed)) := by
    unfold twiceTry
    rw [baseOf_close,if_pos ⟨rfl,rfl,goodBase_mixed first_rec 0,rfl⟩]
  have z0 : Nat.unpair 0 = (0,0) := by decide
  refine ⟨1,_,?_,k⟩
  unfold twiceTwin firstSome firstSome
  simp only [z0]
  exact (congrArg (fun o => (none : Option Pat).orElse fun _ => o) q).trans rfl

theorem self_ex (m : ℕ) : ∃ P x, SelfClosing P ∧ Target P x :=
  ⟨_,_,⟨m,rfl⟩,(self_close epsilon_jump m).root.valid,self_twin epsilon_jump m,under_height epsilon_jump 0⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

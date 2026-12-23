import LogicUnity.CrossRepo.RoadCrossRootJointRest
import LogicUnity.CrossRepo.RoadCrossRootWalkInverse
import LogicUnity.CrossRepo.RoadCrossRootLimitMissed
/-!
# The instance with the one-function clause, and a tape that needs it below the top

`nameA` runs the recursion over `allWS`. `wide` is the ω-pointer tape over `missed epsStep`:
it is in the closure, and it is neither a composite input nor in `AllW`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
open Alexander313.Carlson (coreBound)
private abbrev O := Ordinal.{0}
open Trial Compose Compose.Tm OmegaLinedSeeds PointerCover.Stack
variable {P Q U D : Pat} {x y : O} {i j : CutAddr}

def allClause : Clause := fun f P => (allWS P f).map toE

theorem allClause_sound {S : Pat → Prop} : SoundOn S allClause := by
  intro P f i _ h
  obtain ⟨j,e,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨x,r,d⟩ := allWS_free e
  exact ⟨x,r,denotesE_of d⟩

theorem allClause_settles : SettlesOn AllW allClause := by
  intro P k
  obtain ⟨N,h⟩ := allWS_solves k
  exact ⟨N,fun f l => by dsimp only; rw [allClause,Option.isSome_map]; exact h f l⟩

/-- The translator over the one-function clause. -/
def nameA : ℕ → Pat → Option CutAddr := nameJ allClause

/-- **Sound on every tape, for every budget.** -/
theorem nameA_sound {f : ℕ} (h : nameA f P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  nameJ_sound all_closed (allClause_sound (S:=fun _ => True)) trivial h

/-- **Halts on the closure of the composite inputs and `AllW`.** -/
theorem nameA_halts (h : JointInput AllW P) :
    ∃ N, ∀ fuel, N ≤ fuel → (nameA fuel P).isSome = true :=
  nameJ_halts all_closed (allClause_sound (S:=fun _ => True)) allClause_settles h trivial

theorem nameA_cmp {f f' : ℕ} (h : nameA f P = some i) (k : nameA f' Q = some j)
    (r : HasRankRaw P x) (s : HasRankRaw Q y) : (cmpE epsStep i j).Compares x y := by
  obtain ⟨_,_,r',d⟩ := nameA_sound h
  obtain ⟨_,_,s',e⟩ := nameA_sound k
  rw [hasRankRaw_unique r r',hasRankRaw_unique s s']
  exact cmpE_spec epsilon_jump d e

/-! ## The witness -/

def wideRows : Pat := M0.drop 2
def wide : Pat := omegaPointer wideRows

theorem m0_valid : Valid M0 := (missed_block epsilon_jump).root.valid
theorem m0_stable : Stable M0 := (missed_block epsilon_jump).root.stable
theorem wide_peel : base++wideRows = M0 := valid_peel m0_valid

set_option maxRecDepth 100000 in
theorem wide_isolated : Isolated wideRows := isolatedOK_iff.mp (by decide +kernel)

theorem wide_pos : 0 < wideRows.length := by decide +kernel

theorem m0_all : AllW M0 :=
  ⟨mRows epsStep,.seed,.seed,.atom none,rfl,rfl,rfl,by rw [mRows_tape]; decide +kernel⟩

/-- **The tape lies in the closure.** -/
theorem wide_joint : JointInput AllW wide :=
  .times (by rw [wide_peel]; exact .extra m0_valid m0_all) (by rw [wide_peel]; exact m0_stable)
    wide_isolated wide_pos

theorem wide_valid : Valid wide := wide_joint.valid

theorem wide_rank : HasRankRaw wide (sectionAfter (fun a => ε_ a) coreBound coreBound ω*ω) :=
  omega_pointer_rank wide_pos (by rw [wide_peel]; exact m0_valid)
    (by rw [wide_peel]; exact m0_stable) wide_isolated
    (by rw [wide_peel]; exact (missed_block epsilon_jump).rank)

theorem omega_inj' {D E : Pat} (h : omegaPointer D = omegaPointer E) : D = E := by
  have := congrArg List.dropLast h
  simpa [omegaPointer,List.append_assoc] using this

theorem wide_case : Raw.case wide = .limit := case_node _ 3 _

theorem wide_unary : ¬ Unary wide Q := by
  intro w
  rcases w with ⟨c,_⟩|⟨c,_⟩|⟨c,_⟩ <;> rw [wide_case] at c <;> cases c

theorem wide_absent {n : ℕ} : ¬ Reaches (family epsStep n) wide := by
  intro r
  obtain ⟨Q,m,e,h⟩ := omega_reach (by rw [wide_peel]; exact m0_valid)
    (by rw [wide_peel]; exact m0_stable) wide_isolated wide_pos ⟨_,wide_rank⟩
  rw [wide_peel] at h
  have all : Reaches (family epsStep n) M0 := Relation.ReflTransGen.trans (h.tail ⟨m,e⟩) r
  obtain ⟨xs,w⟩ := reach_walk all
  exact missed_absent epsilon_jump w rfl

theorem wide_len : wide.length = 42 := by decide +kernel
theorem wide_back : ∀ n < 42, 3 ≤ n → ∃ y ∈ (wide.getD n ([],0)).1, 3 ≤ y ∧ y ≤ n := by
  decide +kernel

theorem wide_split {U D : Pat} (vU : Valid U) (h : inflate U D = wide) :
    U = wide ∨ (U = base ∧ base ++ D = wide) := by
  rcases D with _|⟨d0,D'⟩
  · left
    simpa [inflate,Lift] using h
  right
  have two : base.length ≤ U.length := vU.starts.length_le
  have b2 : base.length = 2 := rfl
  by_cases n2 : U.length = 2
  · have ub : base = U := vU.starts.eq_of_length_le (by rw [n2,b2])
    subst ub
    refine ⟨rfl,?_⟩
    rw [inflate,show base.length - 2 = 0 from rfl,lift_zero'] at h
    exact h
  · exfalso
    have len : U.length < 42 := by
      have x := congrArg List.length h
      rw [inflate,List.length_append,Lift,List.length_map,List.length_cons,wide_len] at x
      omega
    obtain ⟨y,hy,y3,yn⟩ := wide_back U.length len (by omega)
    have row : wide.getD U.length ([],0) = mapRow (sh 3 (U.length - 2)) d0 := by
      rw [← h,inflate,Lift,List.map_cons,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
      rfl
    rw [row] at hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    unfold sh at y3 yn
    split_ifs at y3 yn <;> omega

/-- The same closure from a class that has neither tape has neither tape. -/
theorem wide_outside : ¬ CompositeInput wide := by
  have none' : ∀ P, JointInput (fun _ => False) P → P ≠ M0 ∧ P ≠ wide := by
    intro P h
    induction h with
    | mixed r =>
      constructor <;> rintro rfl
      · rw [m0_not_recognized] at r; cases r
      · revert r; decide +kernel
    | path r =>
      constructor <;> rintro rfl
      · obtain ⟨xs,w⟩ := reach_walk r
        exact missed_absent epsilon_jump w rfl
      · exact wide_absent r
    | pure v q =>
      constructor <;> rintro rfl
      · exact m0_not_pure q
      · revert q; unfold RawNodeProjection.Pure; decide +kernel
    | block p =>
      refine ⟨block_ne p,fun h => ?_⟩
      have r := hasRankRaw_unique (h ▸ p.block.rank) wide_rank
      have ge : coreBound ≤ sectionAfter (fun a => ε_ a) coreBound coreBound ω*ω :=
        (reach_coeff base_step.normal epsilon_jump.eps ⟨_,rfl⟩).trans
          (Ordinal.le_mul_left _ omega0_pos)
      exact absurd ((r ▸ p.bound).trans power_lt_core) (not_lt.mpr ge)
    | extra _ k => exact k.elim
    | add u v _ _ p q =>
      refine ⟨fun e => ?_,fun e => ?_⟩
      · rcases inflate_cases u.valid e with h|⟨_,h⟩
        · exact p.1 h
        · exact q.1 h
      · rcases wide_split u.valid e with h|⟨_,h⟩
        · exact p.2 h
        · exact q.2 h
    | times u _ _ _ p =>
      refine ⟨omega_ne _,fun e => p.1 ?_⟩
      rw [omega_inj' e]; exact wide_peel
    | back _ _ w _ =>
      constructor <;> rintro rfl
      · exact unary_ne w
      · exact wide_unary w
  exact fun h => (none' _ (of_composite h)).2 rfl

theorem wide_pointer : (wide.getLast?.map fun r => r.1.getD 3 0) = some 3 := by
  simp [wide,omegaPointer,nodeRow]

/-- **Nor is it in the one-function class itself.** -/
theorem wide_not_all : ¬ AllW wide := by
  rintro ⟨U,p,q,e,_,_,h,_⟩
  have h := h ▸ wide_pointer
  simp only [closeAt,←List.append_assoc,List.getLast?_concat,Option.map_some,nodeRow] at h
  have := Option.some.inj h
  simp [slot_eq] at this
  omega

/-- The missed tape itself is prime: the clause is needed there. -/
theorem m0_prime : Prime M0 where
  valid := m0_valid
  limit := m0_case
  outside := missed_outside
  sum := fun U D e dn lu vu _ _ _ => by
    rcases inflate_cases vu e.symm with h|⟨h,_⟩
    · have := congrArg List.length e
      rw [←h] at this
      simp only [inflate,Lift,List.length_append,List.length_map] at this
      exact dn (List.length_eq_zero_iff.mp (by omega))
    · rw [h] at lu; exact absurd lu (by decide)
  omega := fun D e _ => absurd e.symm (omega_ne D)

/-- **The closure is strictly larger than the two classes together**, below the height. -/
theorem closure_larger : ∃ P x, Target P x ∧ JointInput AllW P ∧ ¬ CompositeInput P ∧ ¬ AllW P := by
  obtain ⟨N,h⟩ := nameA_halts wide_joint
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (h N le_rfl)
  obtain ⟨v,x,r,d⟩ := nameA_sound e
  exact ⟨wide,x,⟨v,r,denotesE_lt epsilon_jump d⟩,wide_joint,wide_outside,wide_not_all⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameA_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameA_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameA_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.closure_larger

import LogicUnity.CrossRepo.RoadCrossRootBasesExt
import LogicUnity.CrossRepo.RoadCrossRootBasesRun
import LogicUnity.CrossRepo.DotCrossRootGapAll
/-!
# The first value of the derived base, by a concrete name

`dBase = upgrade epsStep` has the enumeration `deriv ε`; its first value is the least `ζ` with `ε_ ζ = ζ`.
The tape `zetaRows` of that rank lies in the cone of every chain root. The tape and the rank proof are Dot's
(`DotCrossRootIterEpsLibrary`, 22 December, not in this repository at the time of writing); the proof is
repeated here so that the module stands alone.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct RawTransientClosure
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open DotCrossRootGapScalar DotCrossRootGapLift
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Tm OmegaLinedSeeds
variable {T : ℕ → Pat} {F : O → O} {U : Pat} {x : O} {f n : ℕ}

def feedTwo (j : ℕ) : Pat := [stub j,back j (j+1)]

theorem feedTwo_segment : Segment feedTwo := by
  refine ⟨fun j _=>⟨[back j (j+1)],rfl⟩,?_⟩
  intro j g c e l d
  simp [feedTwo,stub,back,liftAt,mapRow,sh,show 3<c by omega,show 4<c by omega,
    show ¬j<c by omega,show ¬j+1<c by omega,show ¬j+2<c by omega]
  omega

theorem omega_eps (a : O) : (ω:O)*ε_ a=ε_ a :=
  mul_absorb (omega0_opow_epsilon a) omega0_pos (omega0_lt_epsilon a)

/-- The two rows `feedTwo` take ε_a to ε_(ε_a), for `a < ε_a`. -/
theorem feedTwo_rank {a : O} (h : Block U (ε_ a)) (l : 0<U.length) (lt : a<ε_ a) :
    Block (U++feedTwo (slot U)) (ε_ (ε_ a)) := by
  have base : Block (ready U) ((ε_ a)^(ε_ a)) := h.diagonal_rank l
  have w := lift_rank h h l
  rw [shift_eq] at w
  have c : copied (stem++(U++[stub (slot U)])++[back (slot U) (slot (U++[stub (slot U)]))]) =
      some (lay (slot U-3) (ready U) U) := copy_back h.root.valid base.root.valid l (by simp)
  have g := slot_gt l
  have e : slot U < slot (U++[stub (slot U)]) := by rw [slot_add];simp
  have t : U++feedTwo (slot U) = (ready U)++[back (slot U) (slot (ready U))] := by
    simp [feedTwo,Calc.ready,slot_add,List.append_assoc]
  have r : Block (U++feedTwo (slot U)) (phi a (ε_ a)) := by
    rw [t]
    exact transient_rank base (back_upper g e) (back_at g e)
      (back_stable l base.root.stable ⟨[],rfl⟩ _) c w.root w.rank
  have eq : a+ε_ a=ε_ a := by
    have w := add_omega0_opow (show a < (ω:O)^(ε_ a) by rwa [omega0_opow_epsilon])
    rwa [omega0_opow_epsilon] at w
  rw [←omega_eps a,phi_mul (epsilon_pos a),eq] at r
  exact r

def zetaRows : Pat := closeAt atomRows (feedTwo (slot atomRows))

noncomputable def tower (n : ℕ) : O := (fun x : O=>ε_ x)^[n] 0

theorem tower_succ (n : ℕ) : tower (n+1)=ε_ (tower n) := Function.iterate_succ_apply' _ _ _

theorem tower_strict : StrictMono tower := strictMono_nat_of_lt_succ fun n=>by
  induction n with
  | zero => rw [tower_succ];exact epsilon_pos _
  | succ n ih =>
    rw [tower_succ (n+1)]
    calc
      tower (n+1) = ε_ (tower n) := tower_succ n
      _ < ε_ (tower (n+1)) := (isNormal_veblen (1:O)).strictMono ih

def towerRows (n : ℕ) : Pat := Product.sequence atomRows (feedTwo (slot atomRows)) (n+1)

theorem tower_rank : ∀ n,Block (towerRows n) (ε_ (tower n))
  | 0 => by rw [show towerRows 0 = rootZero by decide];exact rootZero_block
  | n+1 => by
    rw [show towerRows (n+1) = towerRows n++feedTwo (slot (towerRows n)) from
      feedTwo_segment.repeat_step (U:=atomRows) (by decide) (n+1),tower_succ]
    have l : 0<(towerRows n).length := by simp [towerRows,Product.sequence,atomRows]
    exact feedTwo_rank (tower_rank n) l (by rw [←tower_succ];exact tower_strict (Nat.lt_succ_self n))

theorem tower_sup : (⨆ n:ℕ,tower n)=deriv (fun x : O=>ε_ x) 0 := by
  rw [deriv_zero_right]
  exact iSup_iterate_eq_nfp _ _

/-- **The first fixed point of ε is the rank of `zetaRows`.** -/
theorem zeta_rank : Block zetaRows (deriv (fun x : O=>ε_ x) 0) := by
  have e : (⨆ m:ℕ,ε_ (tower (2^(m+1)-1)))=deriv (fun x : O=>ε_ x) 0 := by
    rw [←tower_sup]
    apply le_antisymm
    · exact Ordinal.iSup_le fun m=>by
        rw [←tower_succ]
        exact Ordinal.le_iSup tower _
    · exact Ordinal.iSup_le fun n=>by
        have h : n≤2^(n+1)-1+1 := by
          have := Nat.lt_two_pow_self (n:=n+1)
          omega
        have q := tower_strict.monotone h
        rw [tower_succ] at q
        exact q.trans (Ordinal.le_iSup (fun m => ε_ (tower (2^(m+1)-1))) n)
  rw [←e]
  apply Block.close (U:=atomRows) (V:=feedTwo (slot atomRows)) (tower_rank 0) (by decide)
  intro m
  have x := tower_rank (2^(m+1)-1)
  simpa [towerRows,Nat.sub_add_cancel (Nat.one_le_two_pow)] using x

theorem zeta_place : InPlace factorRows zetaRows :=
  inplace_complete _ (raw_calls_accessible factor_block.rank) factor_block (.refl _)
    zeta_rank.linked (clips_reach (ks:=[7,7,7,7]) factor_block.root (by decide))

/-- Dot's tape is in the cone of every supported base. -/
theorem zeta_reached (g : Jumps T F) : Reaches (family T 0) (stem++zetaRows) :=
  reached_of_inplace g 0 (.trans (.pre (List.prefix_append ..) (.refl _)) zeta_place)

/-! ## The rule of the derived base with this name -/

/-- The name of the first value of `dBase`. -/
def zetaTab : Table := firstTab dBase fun f => endpointE dBase f (stem++zetaRows)

def zetaRule : Rule := (dBase,bothTab zetaTab (stdTab dBase dBase))

theorem zetaTab_ok : TableOk dBase (deriv fun a => ε_ a) zetaTab :=
  firstTab_ok dBase_jump dBase_jump (fun h => endpointE_rank dBase_jump h zeta_rank.rank)
    fun {_ _ _} l h => endpointE_mono l h

theorem zetaRule_ok : TableOk dBase (deriv fun a => ε_ a) zetaRule.2 :=
  bothTab_ok zetaTab_ok (stdTab_ok dBase_jump dBase_jump)

theorem zetaRules_ok : RulesOk dBase [zetaRule] := fun r m => by
  rw [List.mem_singleton.mp m]; exact ⟨_,dBase_jump,zetaRule_ok⟩

theorem zetaRule_covers (h : x < deriv (fun a => ε_ a) 0 ∨ Band (deriv fun a => ε_ a) (deriv fun a => ε_ a) x) :
    Covers dBase (deriv fun a => ε_ a) zetaRule.2 x := by
  rcases h with h|h
  · refine (firstTab_covers dBase_jump dBase_jump ?_ (fun {_ _ _} l h => endpointE_mono l h) h).left _
    obtain ⟨N,h⟩ := endpointE_halts dBase_jump (zeta_reached dBase_jump)
    exact ⟨N,Option.isSome_iff_exists.mp (h N le_rfl)⟩
  · exact (h.covers dBase_jump dBase_jump (feeds_self _)).right _

/-- **The block rule at the first derived base is a program without unknown data.** -/
theorem dBase_step (p : BlkN dBase dList [zetaRule] true U x)
    (h : x < deriv (fun a => ε_ a) 0 ∨ Band (deriv fun a => ε_ a) (deriv fun a => ε_ a) x) :
    ∃ i, Settles (fun f => nameN dBase dList [zetaRule] f (stem++(U++dBase (slot U)))) i ∧
      HasRankRaw (stem++(U++dBase (slot U))) (nextOf (deriv fun a => ε_ a) x) ∧
      denotesE dBase i (nextOf (deriv fun a => ε_ a) x) :=
  step_settles dBase_jump dList_ok zetaRules_ok (r:=zetaRule) List.mem_cons_self dBase_jump zetaRule_ok p
    (zetaRule_covers h)

/-- **The gap**: for `ζ ≤ x < C` this rule has no window, and the operation on names never answers. -/
theorem zeta_gap (lo : deriv (fun a => ε_ a) 0 ≤ x) (hi : x < coreBound) {i : CutAddr}
    (d : denotesE dBase i x) (f : ℕ) : nextR dBase zetaRule.2 f i = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun _ e =>
    pair_gap dBase_jump dBase_jump
      lo hi (nextR_covers dBase_jump zetaRule_ok d e)

/-! ## The tape of the rule is another tape -/

/-- `rootZero ++ dBase 5`: the first step of the derived base over a block of rank ε₀. -/
def zetaStep : Pat := rootZero++dBase (slot rootZero)

theorem zetaStep_rank : Block zetaStep (deriv (fun a => ε_ a) 0) := by
  have h := dBase_jump.step rootZero_block (omega0_opow_epsilon 0) (by decide)
  have l : ε₀ < deriv (fun a => ε_ a) 0 :=
    (base_step.normal.strictMono indexLimit.pos).trans (deriv_beyond epsilon_jump 0)
  rwa [next_first dBase_jump.normal l] at h

/-- **Same rank, different tapes.** -/
theorem zetaStep_ne : zetaStep ≠ zetaRows := by decide

/-- The search for a walk to the tape of the rule finds nothing with budget 40. (Whether the tape lies in the
cone of `dBase` at all is not decided here.) -/
theorem zetaStep_miss : endpointE dBase 40 (stem++zetaStep) = none := by decide +kernel

/-- The walk to `zetaRows`: a name of the first fixed point of ε. -/
def zetaWalk : CutAddr := (0,[.cut 7,.call 0,.cut 7,.call 0,.call 0,.call 0])

/-- **The translator on the raw tape of the rule**, run in the kernel. -/
theorem zetaStep_is : nameN dBase dList [zetaRule] 6 (stem++zetaStep) = some zetaWalk := by
  decide +kernel

theorem zetaWalk_rank : denotesE dBase zetaWalk (deriv (fun a => ε_ a) 0) := by
  obtain ⟨_,x,r,d⟩ := nameN_sound dBase_jump dList_ok zetaRules_ok zetaStep_is
  exact hasRankRaw_unique r zetaStep_rank.rank ▸ d

/-- A step above `C`: `factorRows ++ dBase 8`. -/
theorem coreStep_is : nameN dBase dList [zetaRule] 1
    (stem++(factorRows++dBase (slot factorRows))) = some (0,[.cut 12]) := by decide +kernel

/-- The product, the power and the sum with a block of rank ε₀ on the left are absorbed. The sum gets
another walk of the same rank. -/
theorem zeta_absorbs : nameN dBase dList [zetaRule] 8 (stem++product rootZero zetaStep) = some zetaWalk ∧
    nameN dBase dList [zetaRule] 8 (stem++layer 1 rootZero zetaStep) = some zetaWalk ∧
    (nameN dBase dList [zetaRule] 16 (inflate (stem++rootZero) ((stem++zetaStep).drop 2))).map
      (cmpE dBase · zetaWalk) = some .eq := by decide +kernel

/-- `ζ < C <` the value of `coreStep_is`, on names. -/
theorem zeta_order : cmpE dBase zetaWalk (0,[.cut 8]) = .lt ∧
    cmpE dBase (0,[.cut 8]) (0,[.cut 12]) = .lt := by decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zeta_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.dBase_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zeta_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaStep_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaStep_ne
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaStep_miss
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaStep_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaWalk_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.coreStep_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zeta_order
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zeta_absorbs

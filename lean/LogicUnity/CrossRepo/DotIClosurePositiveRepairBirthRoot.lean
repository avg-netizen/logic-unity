import LogicUnity.CrossRepo.DotIClosurePositiveRepairGainCell
import LogicUnity.CrossRepo.ImageCoreCofinalLiftRecurrence
import LogicUnity.CrossRepo.ImageCoreCrestBlockExact

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {p q r a b x y z d:Ω} {U V:Ultrafilter (Ω→Ω)}
variable {l n:ℕ} {W:List Ω}

/-- Beyond the wall of the whole bounded component, any
first terminal sign change is unreachable from every older
noncore head. No global cut is assumed. -/
theorem first_terminal_flip_no_noncore_reach
    (R:RelativeRoot a) (N:¬PosCoreI p) (ap:Reach a p)
    (hd:W.head?=some p) (lo:∀ z∈W,z<reachBound reg a)
    (Br:reachBound reg a≤r) (ry:r<y)
    (different:¬(Fact (W++[r]) l ↔ Fact (W++[y]) l))
    (prior:∀ z,r≤z→z<y→(Fact (W++[r]) l ↔ Fact (W++[z]) l)) :
    ∀ z<y,¬PosCoreI z→¬Reach z y := by
  intro z zy NZ Z
  by_cases zb:z<reachBound reg a
  · exact ((global_reach_iff reg NZ).mp Z).2.not_ge
      ((component_bounds reg R NZ zb).1.trans (Br.trans ry.le))
  have Bz:reachBound reg a≤z:=le_of_not_gt zb
  have pB:p<reachBound reg a:=((global_reach_iff reg R.1).mp ap).2
  have Bp:reachBound reg p≤reachBound reg a:=global_laminar reg R.1 ap.1 pB
  have no:¬Reach p z:=fun T=>((global_reach_iff reg N).mp T).2.not_ge (Bp.trans Bz)
  have safe:Safe p z:=safe_of_stop (pB.le.trans Bz) no
  have low:∀ t∈W,t<z:=fun t ht=>(lo _ ht).trans_le Bz
  rcases le_or_gt z r with zr|rz
  · have eqr:=Z.interval (l:=l) zr ry.le safe hd low
    have eqy:=Z.interval (l:=l) zy.le le_rfl safe hd low
    exact different (eqr.trans eqy.symm)
  · have eqy:=Z.interval (l:=l) (c:=y) zy.le le_rfl safe hd low
    exact different ((prior z rz.le zy).trans eqy.symm)

/-- A FIRST genuine positive terminal birth beyond its source
component is necessarily an INACTIVE SINGLETON relative root.
Every older noncore head is stopped before it; the birth itself
cannot reach even its immediate successor, by actual recurrence
at active points. This holds for all row widths and at any height. -/
theorem first_terminal_birth_singleton
    (R:RelativeRoot a) (N:¬PosCoreI p) (ap:Reach a p)
    (hd:W.head?=some p) (lo:∀ z∈W,z<reachBound reg a)
    (Br:reachBound reg a≤r) (ry:r<y)
    (T:Fact (W++[y]) l)
    (prior:∀ z,r≤z→z<y→¬Fact (W++[z]) l) :
    RelativeRoot y∧¬Active y∧reachBound reg y=stepUp reg y := by
  have na:¬Active y:=by
    intro A
    obtain ⟨z,zy,Z,_,Q⟩:=A.returns T {r} (by simp [ry])
    exact prior _ (Z _ (by simp)).le zy Q
  have no:¬Reach y (stepUp reg y):=fun J=>na ⟨_,(cov_step reg y).1,J⟩
  have N':¬PosCoreI y:=fun C=>no ⟨(cov_step reg y).1.le,Local.of_covers C⟩
  have diff:¬(Fact (W++[r]) l↔Fact (W++[y]) l):=
    fun H=>prior _ le_rfl ry (H.mpr T)
  have same:∀ z,r≤z→z<y→(Fact (W++[r]) l↔Fact (W++[z]) l):=
    fun z rz zy=>iff_of_false (prior _ le_rfl ry) (prior _ rz zy)
  have root:RelativeRoot y:=⟨N',first_terminal_flip_no_noncore_reach reg R N ap hd lo Br ry diff same⟩
  have le:reachBound reg y≤stepUp reg y:=reachBound_global_le reg N' (cov_step reg y).1.le no
  have ge:stepUp reg y≤reachBound reg y:=le_of_not_gt
    (fun H=>(cov_step reg y).2 (reachBound_global_mem reg N').1 H)
  exact ⟨root,na,le.antisymm ge⟩

/-- A FIRST negative transition is likewise a relative root
(or positive core). If it is active, then all proper labels
are already below it, and the old row is genuinely recurrent
there but not true: a genuine completion failure, not a
missing finite reflection. If it is inactive it is again a
singleton relative root. -/
theorem first_terminal_death_split
    (R:RelativeRoot a) (N:¬PosCoreI p) (ap:Reach a p)
    (hd:W.head?=some p) (lo:∀ z∈W,z<reachBound reg a)
    (Br:reachBound reg a≤r) (ry:r<y)
    (T:¬Fact (W++[y]) l)
    (prior:∀ z,r≤z→z<y→Fact (W++[z]) l) :
    (PosCoreI y∨RelativeRoot y)∧
    ((Active y∧RecurringFailure y W l)∨
      (RelativeRoot y∧¬Active y∧reachBound reg y=stepUp reg y)) := by
  classical
  have diff:¬(Fact (W++[r]) l↔Fact (W++[y]) l):=fun H=>T (H.mp (prior _ le_rfl ry))
  have same:∀ z,r≤z→z<y→(Fact (W++[r]) l↔Fact (W++[z]) l):=
    fun z rz zy=>iff_of_true (prior _ le_rfl ry) (prior _ rz zy)
  have NR:=first_terminal_flip_no_noncore_reach reg R N ap hd lo Br ry diff same
  have roots:PosCoreI y∨RelativeRoot y:=by
    by_cases C:PosCoreI y
    · exact .inl C
    exact .inr ⟨C,NR⟩
  refine ⟨roots,?_⟩
  by_cases A:Active y
  · left
    refine ⟨A,⟨?_,T⟩⟩
    intro F low
    obtain ⟨z,zy,Z,_⟩:=A.lower (F:=insert r F) (by
      intro t ht;exact (Finset.mem_insert.mp ht).elim (fun e=>e ▸ ry) (low _))
    exact ⟨z,zy,fun _ ht=>Z _ (Finset.mem_insert_of_mem ht),prior _ (Z _ (by simp)).le zy⟩
  · right
    have no:¬Reach y (stepUp reg y):=fun J=>A ⟨_,(cov_step reg y).1,J⟩
    have N':¬PosCoreI y:=fun C=>no ⟨(cov_step reg y).1.le,Local.of_covers C⟩
    have le:reachBound reg y≤stepUp reg y:=reachBound_global_le reg N' (cov_step reg y).1.le no
    have ge:stepUp reg y≤reachBound reg y:=le_of_not_gt
      (fun H=>(cov_step reg y).2 (reachBound_global_mem reg N').1 H)
    exact ⟨⟨N',NR⟩,A,le.antisymm ge⟩

#print axioms first_terminal_flip_no_noncore_reach
#print axioms first_terminal_birth_singleton
#print axioms first_terminal_death_split
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
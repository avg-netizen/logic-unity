import LogicUnity.CrossRepo.CodexSignedILastActive
import LogicUnity.CrossRepo.CodexIClosureSparse
import LogicUnity.CrossRepo.CodexIClosureOneTail

namespace LogicUnity.CrossRepo.CodexIClosureSparse

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreJumpLowCutAndStoppedRoom ImageCoreSignedRestart
open GeminiClosureIPosCoreLastCut CodexSignedILastLate
open CodexSignedILastQuiet CodexSignedILastChamber CodexSignedILastRooted
open CodexSignedILastBuild CodexSignedILastRegion CodexSignedILastGate
open CodexSignedILastMarked CodexSignedILastCompact
open RoadClosureIHead CodexSignedILastStep CodexSignedILastSparse
open CodexSignedILastReflect CodexSignedILastRoot CodexSignedILastBound
open Filter

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω) {a b d e p q r x y z : Ω} {U : Ultrafilter (Ω → Ω)}
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg


/-- With even one interior positive core, isolated failure cannot be
of class III. There is no hypothesis on the signs at S. -/
theorem interior (s : LastCut a S) (no : ¬Contact a) (iso : Isolated reg a)
    (ab : a < b) (bs : b < S) (bc : PosCoreI b) : PosCoreI S := by
  by_contra bad
  obtain ⟨d,bd,ds,dc,h⟩ := previous bc bs.le bad
  have m := start reg s iso (ab.trans_le bd) ds dc
  have n := lower reg s no m ds (fun _ i c => h _ i.le c)
  obtain ⟨U,u⟩ := signedLimit_iff.mp (s.covers reg)
  have pass : PosCovers (stepUp reg d) S := by
    by_cases small : ∀ x, a < x → x < d → ¬PosCoreI x
    · rcases U.em (fun f => f a ≤ d) with low|drift
      · exact through reg s no iso m ds u low
      exact CodexIClosureOne.positive reg s no m ds small u
        (drift.mono fun _ l => lt_of_not_ge l)
    push Not at small
    obtain ⟨x,ax,xd,xc⟩ := small
    exact through reg s no iso m ds u (boundedRoot reg s no m ds n
      (start reg s iso ax (xd.trans ds) xc) xd u)
  have eq := n.antisymm ((posNext_spec reg
    (CodexSignedILastSuccStage.counted reg (countable_below reg ds))).2.2.1 _ pass)
  exact bad (eq.symm ▸ m.after reg s no ds)

/-- In the isolated, no-contact case with an interior positive core,
only a global cut at S could prevent signed closure. -/
theorem uncut (s : LastCut a S) (no : ¬Contact a) (iso : Isolated reg a)
    (ab : a < b) (bs : b < S) (bc : PosCoreI b) (nc : ¬Cut S) : S = K := by
  have c := interior reg s no iso ab bs bc
  have h := marked reg s iso s.lt le_rfl c nc
  by_contra bad
  refine bad (CodexIClosureOne.closed reg s no (start reg s iso ab bs bc) bs ?_ c h)
  intro y ay ys yc
  rcases lt_trichotomy y b with l|eq|l
  · exact (bad ((two reg s no iso ay l bs yc bc).2.2 nc)).elim
  · exact eq
  · exact (bad ((two reg s no iso ab l ys bc yc).2.2 nc)).elim


/-- A missing mark at the positive stage gives a terminal triple.
Descending it across a late relative cut prevents every crossing of
that cut by an old sparse head, contradicting maximality of a. -/
theorem lastPin (s : LastCut a S) (no : ¬Contact a) (iso : Isolated reg a)
    (c : PosCoreI S) (ad : a ≤ d) (ds : d < S) (dc : PosCoreI d)
    (last : ∀ p < S, PosCoreI p → p ≤ d) : Pin a S := by
  have st := cov_step reg d
  have cd := CodexSignedILastSuccStage.counted reg (countable_below reg ds)
  have dn : stepUp reg d ≤ S := le_of_not_gt (st.2 ds)
  have edge : CodexSignedILastWallLow.Edge a (stepUp reg d) := by
    refine ⟨s.cut,sparse_covBy st,ad.trans_lt st.1,?_⟩
    intro p ap pd k y z _ t
    have l := le_of_not_gt fun h => st.2 h pd
    exact (iso _ ap (l.trans_lt ds) (core_of_reach (k.trim l st.1.le) dc)).triple_covBy t
  have eq : S = posNext (stepUp reg d) := by
    have spec := posNext_spec reg cd
    refine le_antisymm (le_of_not_gt fun e =>
      (st.1.trans_le spec.1).not_ge
        (last _ e (CodexSignedILastSuccPositive.positive reg cd edge))) ?_
    apply spec.2.2.1
    intro F
    obtain ⟨f,m,l⟩ := c F
    exact ⟨f,posCopy_mono_param dn m,l⟩
  by_contra miss
  have term : InternalTerminal a S := by
    by_contra h
    have r : Reach a S := ⟨s.lt.le,Local.of_covers (s.positive reg)⟩
    exact miss ((Cut.pin_inside reg s.cut h r le_rfl s.lt).mpr r)
  obtain ⟨p,v,ap,t⟩ := term
  obtain ⟨pv,vs⟩ := triple_shape t
  have dp : d < p := by
    by_contra! pd
    rcases lt_or_ge v d with vd|dv
    · have lt := ap.trans_lt (pv.trans vd)
      exact no ((start reg s iso lt ds dc).pin.contact ap
        (triple_lower t vd ⟨ds.le,Local.of_covers dc⟩))
    have pc := core_of_reach ((show Pin p v from ⟨_,t⟩).reach.trim pd dv) dc
    exact posCoreI_not_covBy reg c ((iso _ ap (pv.trans vs) pc).triple_covBy t)
  have sp : stepUp reg d ≤ p := le_of_not_gt (st.2 dp)
  have sv := sp.trans pv.le
  obtain ⟨w,vw,wn,wall⟩ := CodexSignedILastSuccWall.cofinal reg cd sv (vs.trans_eq eq)
  have ws := wn.trans_eq eq.symm
  have aw := ap.trans_lt (pv.trans vw)
  apply aw.not_ge
  refine s.greatest w ?_ ws
  intro zs l tr n old y i
  by_contra! wy
  obtain ⟨r,j,rw',re,hd,_⟩ := crossing_drop tr n old i wy
  have ar : a ≤ r := le_of_not_gt fun m =>
    (aw.le.trans wy).not_gt (s.cut tr n ⟨r,j,m⟩ y i)
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
  have rd : r ≤ d := by
    by_contra! dr
    have sr : stepUp reg d ≤ r := le_of_not_gt (st.2 dr)
    apply wy.not_gt
    refine wall tr n ?_ old y i
    intro z iz
    obtain ⟨m,u,rfl⟩ := List.mem_iff_getElem.mp iz
    exact sr.trans (hd.ge.trans (low_of_at (fact_shape tr).1 u (Nat.zero_le _) le_rfl))
  have dw := (dp.trans pv).trans vw
  have rc := core_of_reach (re.trim rd dw.le) dc
  have rs := rw'.trans ws
  have ne := List.ne_nil_of_length_pos (show 0 < zs.length by omega)
  have roof := List.getLast?_eq_some_getLast ne
  have len := (sparse_row tr n roof (hd.symm ▸ iso _ ar rs rc)).1
  have pivot : Pin r (zs[l]'(by omega)) := by
    rw [← hd]
    exact ⟨_,pivot_triple tr n roof⟩
  have mark : Pin a (zs[l]'(by omega)) := ar.eq_or_lt.elim
    (fun e => e.symm ▸ pivot) (fun e => (start reg s iso e rs rc).pin.trans pivot)
  obtain ⟨m,u,rfl⟩ := List.mem_iff_getElem.mp i
  have um := u
  rw [List.length_dropLast] at um
  rw [List.getElem_dropLast] at wy
  have lim : w ≤ zs[l]'(by omega) := wy.trans
    (low_of_at (fact_shape tr).1 (show l < zs.length by omega) (show m ≤ l by omega) le_rfl)
  rcases le_total (zs[l]'(by omega)) S with b|b
  · exact no (mark.contact ap (CodexSignedILastWallDescent.descend reg edge wall lim b
      (xs:=[p,v]) (by simp [sp,sv,pv.trans vw,vw]) t))
  exact miss (mark.ancestor s.lt ⟨b,Local.of_covers c⟩)

/-- The signed result is independent of the jump class and the
crossing pattern at S. -/
theorem closed (s : LastCut a S) (no : ¬Contact a) (iso : Isolated reg a)
    (ab : a < b) (bs : b < S) (bc : PosCoreI b) : S = K := by
  by_cases j : stageJump reg = S
  · exact CodexSignedILastCoreTail.isolated reg j s no iso
  have js := (stageJump_le_stageOneI reg).lt_of_ne j
  have lt (x) (xs : x < S) (xc : PosCoreI x) : x < stageJump reg :=
    GeminiClosureIPosCoreLastCut.posCoreI_lt_stageJump reg xs xc
  have ne : ¬PosCoreI (stageJump reg) := fun c => (lt _ js c).false
  obtain ⟨d,bd,dj,dc,h⟩ := previous bc (lt _ bs bc).le ne
  obtain ⟨z,t⟩ := lastPin reg s no iso (interior reg s no iso ab bs bc)
    (ab.le.trans bd) (dj.trans js) dc (fun _ i c => h _ (lt _ i c).le c)
  exact uncut reg s no iso ab bs bc (fun k =>
    (lt_irrefl S) (k t (by simp) ⟨a,by simp,s.lt⟩ S (by simp)))


/-- Under the sparse hypothesis all three jump classes reduce to
the single signed successor of the last cut. -/
theorem firstStep (s : LastCut a S) (no : ¬Contact a) (iso : Isolated reg a) :
    S = K ↔ Covers (stepUp reg a) S := by
  constructor
  · intro e F
    obtain ⟨f,m,l⟩ := (stageOneI_eq_leastCoreI_iff reg).mp e F
    exact ⟨f,copy_param m (le_of_not_gt ((cov_step reg a).2 s.lt)),l⟩
  intro pass
  by_cases h : ∃ b, a < b ∧ b < S ∧ PosCoreI b
  · obtain ⟨_,ab,bs,bc⟩ := h
    exact closed reg s no iso ab bs bc
  have last (p) (ps : p < S) (pc : PosCoreI p) : p ≤ a :=
    le_of_not_gt fun ap => h ⟨p,ap,ps,pc⟩
  have ca := countable_below reg s.lt
  have next := CodexSignedILastSuccStage.afterCut reg s.cut ca
  have spec := posNext_spec reg (CodexSignedILastSuccStage.counted reg ca)
  have eq : S = posNext (stepUp reg a) := by
    refine le_antisymm (le_of_not_gt fun e =>
      ((cov_step reg a).1.trans_le spec.1).not_ge (last _ e next)) ?_
    apply spec.2.2.1
    intro F
    obtain ⟨f,m,l⟩ := pass F
    exact ⟨f,posCopy_of_copy m,l⟩
  have c : PosCoreI S := eq.symm ▸ next
  exact (CodexSignedILastCore.sparse reg c s no
    (lastPin reg s no iso c le_rfl s.lt (s.positive reg) last) iso).mpr pass

/-- A failure with isolated positive cores forces the very first
possible jump and the very first possible signed failure. -/
theorem firstJump (s : LastCut a S) (no : ¬Contact a) (iso : Isolated reg a)
    (bad : S < K) :
    stageJump reg = stepUp reg a ∧ ¬Covers (stepUp reg a) S ∧
    (PosCoreI S → Pin a S ∧ S = posNext (stepUp reg a)) := by
  have last (p) (ps : p < S) (pc : PosCoreI p) : p ≤ a :=
    le_of_not_gt fun ap => bad.ne (closed reg s no iso ap ps pc)
  have ca := countable_below reg s.lt
  have next := CodexSignedILastSuccStage.afterCut reg s.cut ca
  have spec := posNext_spec reg (CodexSignedILastSuccStage.counted reg ca)
  have low : S ≤ posNext (stepUp reg a) := le_of_not_gt fun e =>
    ((cov_step reg a).1.trans_le spec.1).not_ge (last _ e next)
  refine ⟨(stageJump_le_of_le_posNext reg low).antisymm
    (le_of_not_gt ((cov_step reg a).2 (lastCut_lt_stageJump reg s).1)),
    fun h => bad.ne ((firstStep reg s no iso).mpr h),fun c => ?_⟩
  exact ⟨lastPin reg s no iso c le_rfl s.lt (s.positive reg) last,
    low.antisymm (spec.2.2.1 _ (posCovers_mono_left
      (le_of_not_gt ((cov_step reg a).2 s.lt)) c))⟩

/-- A failure after a nonminimal jump forces a concrete five-point
square at the first nonsparse positive core. -/
theorem obstruction (s : LastCut a S) (no : ¬Contact a) (bad : S < K) :
    (stageJump reg = stepUp reg a ∧ ¬Covers (stepUp reg a) S ∧
      (PosCoreI S → Pin a S ∧ S = posNext (stepUp reg a))) ∨
    ∃ p, a < p ∧ p < S ∧ PosCoreI p ∧ Pin a p ∧
      (∀ r, a ≤ r → r < p → PosCoreI r → Sparse r) ∧
      (∀ x < p, ∃ r, x < r ∧ r < p ∧ PosCoreI r) ∧
      Fact [p,run reg p 1,run reg p 2,run reg p 3,run reg p 4] 2 := by
  by_cases h : Isolated reg a
  · exact .inl (firstJump reg s no h bad)
  unfold Isolated at h
  push Not at h
  let A := {p | a ≤ p ∧ p < S ∧ PosCoreI p ∧ ¬Sparse p}
  have ne : A.Nonempty := h
  let p := wellFounded_lt.min A ne
  obtain ⟨ap,ps,pc,n⟩ : a ≤ p ∧ p < S ∧ PosCoreI p ∧ ¬Sparse p :=
    wellFounded_lt.min_mem A ne
  have lt := ap.lt_of_ne fun e => n (e ▸ (Cut.first s.cut).sparse)
  have iso (r) (ar : a ≤ r) (rp : r < p) (rc : PosCoreI r) : Sparse r := by
    by_contra m
    exact wellFounded_lt.not_lt_min A (show r ∈ A from ⟨ar,rp.trans ps,rc,m⟩) rp
  have pin := markedBelow reg s iso lt ps.le pc (fun k => lt.not_ge (s.greatest _ k ps))
  refine .inr ⟨p,lt,ps,pc,pin,iso,(CodexSignedILastBases.active_iff reg s no pin pc).mp n,?_⟩
  refine square_fact (CodexSignedILastActive.square reg s no pin pc ?_ n)
  intro r ar w
  exact sparse_cap (iso _ ar w.lt (core_of_reach w.pin.reach pc)) reg _ w

#print axioms firstStep
#print axioms firstJump
#print axioms obstruction

#print axioms lastPin
#print axioms closed

#print axioms uncut
#print axioms interior
end LogicUnity.CrossRepo.CodexIClosureSparse


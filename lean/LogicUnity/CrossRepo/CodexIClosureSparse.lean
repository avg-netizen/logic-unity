import LogicUnity.CrossRepo.CodexSignedILastCoreTail
import LogicUnity.CrossRepo.CodexSignedILastBases
import LogicUnity.CrossRepo.CodexSignedILastCore

/-! Signed closure on I. Old positive cores below a marked core cannot
disappear in a signed limit over the last cut. -/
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

/-- At an uncut positive point the crossing has a positive head.
If all preceding positive heads are sparse, the pivot reaches the
point. Following these pivots back gives a pin from a. -/
theorem markedBelow (s : LastCut a S)
    (iso : ∀ q, a ≤ q → q < p → PosCoreI q → Sparse q)
    (ap : a < p) (ps : p ≤ S) (pc : PosCoreI p) (nc : ¬Cut p) : Pin a p := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    unfold Cut at nc
    push Not at nc
    obtain ⟨zs,l,t,n,k,y,i,py⟩ := nc
    obtain ⟨x,j,xp⟩ := k
    let r := zs[0]'(by omega)
    have rp : r < p := by
      obtain ⟨m,w,rfl⟩ := List.mem_iff_getElem.mp j
      exact (low_of_at (fact_shape t).1 w (Nat.zero_le _) le_rfl).trans_lt xp
    have ar : a ≤ r := le_of_not_gt fun e => py.not_gt
      ((s.cut t n ⟨_,List.getElem_mem _,e⟩ _ i).trans ap)
    have rc := core_of_reach ((reach_member t n i).trim rp.le py) pc
    have ne := List.ne_nil_of_length_pos (show 0 < zs.length by omega)
    have last := List.getLast?_eq_some_getLast ne
    have len := (sparse_row t n last (iso _ ar rp rc)).1
    have top : Pin r (zs[l]'(by omega)) := ⟨_,pivot_triple t n last⟩
    obtain ⟨m,w,rfl⟩ := List.mem_iff_getElem.mp i
    have wm := w
    rw [List.length_dropLast] at wm
    rw [List.getElem_dropLast] at py
    have lim : p ≤ zs[l]'(by omega) := py.trans
      (low_of_at (fact_shape t).1 (show l < zs.length by omega) (show m ≤ l by omega) le_rfl)
    have h := top.ancestor rp ⟨lim,Local.of_covers pc⟩
    rcases ar.eq_or_lt with eq|lt
    · exact eq.symm ▸ h
    exact (ih _ rp (fun _ l v => iso _ l (v.trans rp)) lt (rp.le.trans ps) rc (fun c =>
      lt.not_ge (s.greatest r c (rp.trans_le ps)))).trans h

theorem marked (s : LastCut a S) (iso : Isolated reg a)
    (ap : a < p) (ps : p ≤ S) (pc : PosCoreI p) (nc : ¬Cut p) : Pin a p :=
  markedBelow reg s (fun _ l v => iso _ l (v.trans_le ps)) ap ps pc nc

theorem start (s : LastCut a S) (iso : Isolated reg a)
    (ap : a < p) (ps : p < S) (pc : PosCoreI p) : Start reg a p := by
  refine ⟨marked reg s iso ap ps.le pc (fun c => ap.not_ge (s.greatest p c ps)),
    pc,iso _ ap.le ps pc,?_⟩
  intro r ar w
  exact sparse_cap (iso _ ar (w.lt.trans ps) (core_of_reach w.pin.reach pc)) reg _ w

/-- If an old positive p lands below a marked positive d, it still
has to be positive. A missing pin is witnessed by a terminal triple.
Its pivot is either earlier than p or covered by the induction. -/
theorem reflects (s : LastCut a S) (no : ¬Contact a)
    (ds : d < S) (dc : PosCoreI d) (pin : Pin a d)
    (u : SignedLimit a S U) (ap : a ≤ p) (pc : PosCoreI p) :
    ∀ᶠ f in U.toFilter, f p ≤ d → PosCoreI (f p) := by
  by_contra bad
  have fail := (U.em (fun f => f p ≤ d → PosCoreI (f p))).resolve_left bad
  have trapped (x) (px : p ≤ x) : ∀ᶠ f in U.toFilter, f x < d := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      rcases px.eq_or_lt with eq|lt
      · subst x
        filter_upwards [fail] with f h
        exact (le_of_not_gt fun k => h (fun i => (k.not_ge i).elim)).lt_of_ne
          (fun e => h (fun _ => e.symm ▸ dc))
      by_cases hx : Pin a x
      · have t := (promote (reg:=reg) s.cut no ap pc lt hx).at_succ (cov_step reg _)
        filter_upwards [fail, u {p,x,stepUp reg x}] with f h k
        have v : Pin (f p) (f x) :=
          ⟨_,(k.1.2.2 [p,x,stepUp reg x] 1 (by simp)).mp t⟩
        exact lt_of_not_ge fun l => h fun m => core_of_reach (v.reach.trim m l) dc
      have term : InternalTerminal a x := by
        by_contra n
        have ax := ap.trans_lt lt
        have re : Reach a x := ⟨ax.le,Local.of_covers (s.positive reg)⟩
        exact hx ((Cut.pin_inside reg s.cut n re le_rfl ax).mpr re)
      obtain ⟨r,y,ar,t⟩ := term
      have yx := (triple_shape t).2
      have low : ∀ᶠ f in U.toFilter, f y < d := by
        rcases le_or_gt p y with py|yp
        · exact ih y yx py
        filter_upwards [u.preserve_lt reg yp,fail] with f v h
        exact v.trans_le (le_of_not_gt fun k => h (fun i => (k.not_ge i).elim))
      filter_upwards [u.high_cut reg s ar,low,u {r,y,x}] with f l m k
      have v : Fact [f r,f y,f x] 1 := (k.1.2.2 [r,y,x] 1 (by simp)).mp t
      exact lt_of_not_ge fun h => no (pin.contact l (triple_lower v m ⟨h,Local.of_covers dc⟩))
  by_cases ps : p ≤ S
  · obtain ⟨_,l,h⟩ := ((trapped _ ps).and (u.external reg ds le_rfl)).exists
    exact l.not_ge h.le
  obtain ⟨_,l,h⟩ := (fail.and (u.external reg ds (le_of_not_ge ps))).exists
  exact l fun k => (h.not_ge k).elim

/-- No downward movement at any old positive label. -/
theorem upwards (s : LastCut a S) (no : ¬Contact a) (iso : Isolated reg a)
    (u : SignedLimit a S U) (ap : a ≤ p) (ps : p < S) (pc : PosCoreI p) :
    ∀ᶠ f in U.toFilter, p ≤ f p := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    rcases ap.eq_or_lt with eq|lt
    · subst p
      exact u.high_cut reg s le_rfl
    have w := start reg s iso lt ps pc
    have h := mt (CodexSignedILastBases.active_iff reg s no w.pin pc).mpr
      (not_not.mpr w.sparse)
    push Not at h
    obtain ⟨x,xp,t⟩ := h
    have ax : a ≤ x := le_of_not_gt fun l => t a l lt (s.positive reg)
    have prev : ∃ b, a ≤ b ∧ b < p ∧ PosCoreI b ∧ ∀ r < p, PosCoreI r → r ≤ b := by
      have le (r) (rp : r < p) (c : PosCoreI r) : r ≤ x :=
        le_of_not_gt fun z => t r z rp c
      by_cases c : PosCoreI x
      · exact ⟨x,ax,xp,c,le⟩
      obtain ⟨b,l,j,k,m⟩ := previous (s.positive reg) ax c
      exact ⟨b,l,j.trans xp,k,fun r i v => m r (le r i v) v⟩
    obtain ⟨b,ab,bp,bc,m⟩ := prev
    filter_upwards [ih b bp ab (bp.trans ps) bc,u.preserve_lt reg bp,
      reflects reg s no ps pc w.pin u ap pc] with f i j k
    exact le_of_not_gt fun l => (i.trans_lt j).not_ge (m _ l (k l.le))

/-- A bounded image of the cut lets us restore its outgoing triples. -/
theorem holds (s : LastCut a S) (no : ¬Contact a) (iso : Isolated reg a)
    (m : Start reg a d) (ds : d < S) (u : SignedLimit a S U)
    (bounded : ∀ᶠ f in U.toFilter, f a ≤ d) :
    Covers (stepUp reg a) S := by
  refine (s.triple_test reg).mpr ⟨U,u,?_⟩
  intro y z h t
  filter_upwards [bounded,u.high_cut reg s le_rfl,
    reflects reg s no ds m.pc m.pin u le_rfl (s.positive reg),u {a,y,z}]
    with f l r k j
  have v := k l
  have link : a = f a ∨ Pin a (f a) :=
    r.eq_or_lt.imp_right fun b => (start reg s iso b (l.trans_lt ds) v).pin
  have q := (j.1.2.2 [a,y,z] 1 (by simp)).mp (h.at_succ t)
  exact (CodexSignedILastQuiet.sameTriple reg s no v link (iso _ r (l.trans_lt ds) v)
    (j.1.1 _ (by simp) _ (by simp) h.lt)).mpr q

/-- The same limit gives positive coverage through d once a is restored. -/
theorem through (s : LastCut a S) (no : ¬Contact a) (iso : Isolated reg a)
    (m : Start reg a d) (ds : d < S) (u : SignedLimit a S U)
    (bounded : ∀ᶠ f in U.toFilter, f a ≤ d) :
    PosCovers (stepUp reg d) S := by
  obtain ⟨V,v,fix⟩ := (signed_step_iff_limit reg).mp (holds reg s no iso m ds u bounded)
  intro F
  let G := insert d (insert (stepUp reg d) (F.filter (d ≤ ·)))
  have high (x) (i : x ∈ G) : d ≤ x := by
    rcases Finset.mem_insert.mp i with rfl|i
    · exact le_rfl
    rcases Finset.mem_insert.mp i with rfl|i
    · exact (cov_step reg _).1.le
    exact (Finset.mem_filter.mp i).2
  obtain ⟨f,⟨k,l⟩,fa,df⟩ := ((v (insert a G)).and
    (Eventually.and fix (upwards reg s no iso v m.pin.lt.le ds m.pc))).exists
  have sub := Finset.subset_insert a G
  have i : d ∈ G := Finset.mem_insert_self ..
  have pos := posCopy_of_copy (copy_mono_subset k sub)
  have copy : PosCopy d G f :=
    ⟨pos.1,fun _ j t => (t.not_ge (high _ j)).elim,pos.2.2⟩
  have low (x) (j : x ∈ G) : d ≤ f x ∧ f x < S := by
    refine ⟨?_,l _ (sub j)⟩
    rcases (high _ j).eq_or_lt with e|h
    · exact df.trans_eq (congrArg f e)
    exact df.trans (pos.1 _ i _ j h).le
  have carry (x) (j : x ∈ G) (y) (b : y ∈ G) (h : Fact [a,x,y] 1) :
      Fact [a,f x,f y] 1 := by
    simpa only [List.map_cons,List.map_nil,fa] using
      (k.2.2 [a,x,y] 1 (by simp [j,b])).mp h
  let B := insert S F
  have nn := Finset.insert_nonempty S F
  let q := stepUp reg (B.max' nn)
  have hq := (cov_step reg (B.max' nn)).1
  have sq : S < q := (B.le_max' S (Finset.mem_insert_self ..)).trans_lt hq
  exact CodexSignedILastReset.reset reg (m.zone reg s no (ds.trans sq).le)
    (fun _ j => (B.le_max' _ (Finset.mem_insert_of_mem j)).trans_lt hq) i
    (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    (fun _ j t => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨j,t⟩))) copy sq.le low carry

/-- A previous positive interval rules out drift of the root beyond d.
No assumption of positivity at S or of a pin into S is needed. -/
theorem boundedRoot (s : LastCut a S) (no : ¬Contact a)
    (m : Start reg a d) (ds : d < S) (n : S ≤ posNext (stepUp reg d))
    (v : Start reg a b) (bd : b < d) (u : SignedLimit a S U) :
    ∀ᶠ f in U.toFilter, f a ≤ d := by
  refine (U.em (fun f => f a ≤ d)).resolve_right fun bad => ?_
  obtain ⟨y,yd,g,_,j⟩ := CodexSignedILastChamber.short reg s no v bd m.pc m bd.le ds ds.le n
  apply unbounded reg s m.pin.lt.le ds
  intro H w
  obtain ⟨f,⟨t,l⟩,bf⟩ := ((u H).and bad).exists
  have low (x) (i : x ∈ H) : d ≤ f x :=
    (lt_of_not_ge bf).le.trans ((w.high _ i).eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun e => (t.1 _ w.root _ i e).le))
  have into (x) (i : x ∈ H.image f) : d ≤ x ∧ x ≤ S := by
    obtain ⟨x,iH,rfl⟩ := Finset.mem_image.mp i
    exact ⟨low _ iH,(l _ iH).le⟩
  have e := (copy_param t (botI_le reg a)).comp
    (fun _ i => Finset.mem_image_of_mem _ i) (j.copy into)
  exact ⟨_,e,fun _ i =>
    ⟨v.pin.lt.le.trans (j.out _ (low _ i) (l _ i).le).1,
      ((j.strict _ _ (low _ i) (l _ i) le_rfl).trans_eq j.finish).trans_le yd⟩⟩

theorem lower (s : LastCut a S) (no : ¬Contact a)
    (m : Start reg a d) (ds : d < S)
    (last : ∀ p < S, PosCoreI p → p ≤ d) : S ≤ posNext (stepUp reg d) := by
  have h := (cov_step reg d).1.trans_le (posNext_spec reg
    (CodexSignedILastSuccStage.counted reg (countable_below reg ds))).1
  exact le_of_not_gt fun lt => h.not_ge (last _ lt (m.after reg s no ds))

/-- Two old positive cores strictly past the last cut suffice in the
isolated case, without a stage-jump hypothesis. If the endpoint is a
cut, we obtain positive closure and coverage of the first signed step. -/
theorem two (s : LastCut a S) (no : ¬Contact a) (iso : Isolated reg a)
    (ab : a < b) (be : b < e) (es : e < S) (bc : PosCoreI b) (ec : PosCoreI e) :
    PosCoreI S ∧ Covers (stepUp reg a) S ∧ (¬Cut S → S = K) := by
  by_cases j : stageJump reg = S
  · have eq := CodexSignedILastCoreTail.isolated reg j s no iso
    have k := (stageOneI_eq_leastCoreI_iff reg).mp eq
    exact ⟨posCoreI_of_coreI k,fun F => (k F).imp fun _ h =>
      ⟨copy_param h.1 (le_of_not_gt ((cov_step reg a).2 s.lt)),h.2⟩,fun _ => eq⟩
  have js := (stageJump_le_stageOneI reg).lt_of_ne j
  have lt (x) (xs : x < S) (xc : PosCoreI x) : x < stageJump reg :=
    GeminiClosureIPosCoreLastCut.posCoreI_lt_stageJump reg xs xc
  have t := lt e es ec
  have ne : ¬PosCoreI (stageJump reg) := fun c => (lt _ js c).false
  obtain ⟨d,ed,dj,dc,h⟩ := previous ec t.le ne
  have ds := dj.trans js
  have bd := be.trans_le ed
  have m := start reg s iso (ab.trans bd) ds dc
  have n := lower reg s no m ds (fun _ i c => h _ (lt _ i c).le c)
  obtain ⟨U,u⟩ := signedLimit_iff.mp (s.covers reg)
  have bounded := boundedRoot reg s no m ds n (start reg s iso ab (be.trans es) bc) bd u
  have first := holds reg s no iso m ds u bounded
  have eq := n.antisymm ((posNext_spec reg
    (CodexSignedILastSuccStage.counted reg (countable_below reg ds))).2.2.1 _
    (through reg s no iso m ds u bounded))
  have c : PosCoreI S := eq.symm ▸ m.after reg s no ds
  exact ⟨c,first,fun nc => (CodexSignedILastCore.sparse reg c s no
    (marked reg s iso s.lt le_rfl c nc) iso).mpr first⟩

#print axioms marked
#print axioms reflects
#print axioms upwards
#print axioms through
#print axioms boundedRoot
#print axioms two

end LogicUnity.CrossRepo.CodexIClosureSparse


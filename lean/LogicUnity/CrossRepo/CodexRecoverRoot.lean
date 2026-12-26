import LogicUnity.CrossRepo.CodexRecoverDivision

/-!
# A single point with every critical test and no moving preimage

At a root no generated word can hit the input from a smaller point.
The same range information can be reproduced in another rank while
preserving every critical test on every output. Only finitely many
critical levels have to be joined to the projection, even for all words.
-/

namespace LogicUnity.CrossRepo.CodexRecoverRoot

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverTwo CodexRecoverJoin
open CodexRecoverProjection CodexRecoverProfile CodexRecoverDivision DotRecoverFullOreActual
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitRoots
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'

def Primitive (z : Self ho) (x : O) : Prop :=
  ∀ a, x ∈ Set.range (atPoint z a) → atPoint z a x = x

def Bands (z : Self ho) (z' : Self ho') (x : O) (y : O') : Prop :=
  ∀ a b, atPoint z a x < cp z b ↔ atPoint z' a y < cp z' b

def samples (z : Self ho) (x : O) : Set O := {t | t ≤ x ∧ t ∈ Set.range (cp z)}

local instance : Nonempty Code := ⟨.gen⟩

theorem root_primitive (z : Self ho) {x : O} (r : Root (actual z) x) : Primitive z x :=
  fun _ => (root_eq_range_at_fixed (actual z) Code.comp (point_comp z) r _).mp

theorem not_hit (z : Self ho) (a : Code) : cp z a ∉ Set.range (atPoint z a) := by
  rintro ⟨x,h⟩
  have l := (point_mono z a).lt_iff_lt.mp (h.trans_lt ((Alg).crit_lt (word z a)))
  exact l.ne (((Alg).crit_fix (word z a) x l).symm.trans h)

theorem samples_finite (z : Self ho) (x : O) : (samples z x).Finite := by
  obtain ⟨n,hn⟩ := chart_cofinal z x
  refine ((Set.finite_Iio n).image (gamma Alg z)).subset ?_
  rintro _ ⟨h,a,rfl⟩
  have e : cp z a = gamma Alg z (RealizeQiComparison.index (levelled z) a) :=
    RealizeQiUniversality.critical (levelled z) z (universeLaws ho) a
  exact ⟨_,(RealizeAbstractTables.strict Alg z).lt_iff_lt.mp
    (e.symm.trans_lt (h.trans_lt hn)),e.symm⟩

theorem join_fixed (z : Self ho) (a : Code) (x y : O) :
    join z x y < cp z a ↔ x < cp z a ∧ y < cp z a := by
  unfold cp
  rw [← RoadRecover.fixed_iff,← RoadRecover.fixed_iff,← RoadRecover.fixed_iff]
  exact (show atPoint z a (join z x y) = join z x y ↔ _ by
    rw [join_act,join_inj])

theorem join_range (z : Self ho) (a : Code) (x y : O) :
    join z x y ∈ Set.range (atPoint z a) ↔
      x ∈ Set.range (atPoint z a) ∧ y ∈ Set.range (atPoint z a) := by
  rw [range_iff,range_iff,range_iff,join_act,join_act,join_inj]

theorem proj_bands (z : Self ho) (z' : Self ho') (x : O) : Bands z z' x (proj z z' x) := by
  intro a b
  rw [← proj_act,← not_le,← not_le,proj_crit]

theorem proj_eq (z : Self ho) (z' : Self ho') (x : O) (a b : Code) :
    atPoint z' a (proj z z' x) = atPoint z' b (proj z z' x) ↔
      atPoint z a (proj z z x) = atPoint z b (proj z z x) := by
  constructor
  · intro e
    have h := congrArg (proj z' z) e
    rwa [proj_act,proj_act,proj_comp] at h
  · intro e
    have h := congrArg (proj z z') e
    rwa [proj_act,proj_act,proj_comp] at h

theorem sample_join (z : Self ho) (z' : Self ho') (x : O) (S : Set O) (fin : S.Finite)
    (below : ∀ t ∈ S, t ≤ x) (fixed : ∀ t ∈ S, proj z z t = t) :
    ∃ y, Bands z z' x y ∧ ∀ a b,
      atPoint z' a y = atPoint z' b y ↔
        atPoint z a (proj z z x) = atPoint z b (proj z z x) ∧
        ∀ t ∈ S, atPoint z a t = atPoint z b t := by
  induction S,fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨_,proj_bands z z' x,fun a b => by simp [proj_eq z z']⟩
  | @insert t S _ _ ih =>
    have sub : S ⊆ insert t S := Set.subset_insert _ _
    obtain ⟨y,hy,eq⟩ := ih (fun _ h => below _ (sub h)) (fun _ h => fixed _ (sub h))
    refine ⟨join z' y (proj z z' t),fun a b => ?_,fun a b => ?_⟩
    · rw [join_act,join_fixed,← hy,← proj_bands z z' t]
      exact (and_iff_left_of_imp (fun l =>
        lt_of_le_of_lt ((point_mono z a).monotone (below t (Set.mem_insert _ _))) l)).symm
    · rw [join_act,join_act,join_inj,eq,proj_eq z z',fixed t (Set.mem_insert _ _),
        Set.forall_mem_insert]
      exact ⟨fun p => ⟨p.1.1,p.2,p.1.2⟩,fun p => ⟨⟨p.1,p.2.2⟩,p.2.1⟩⟩

/-- One witness simultaneously handles every word and every critical
threshold. Its equality profile is the intersection of the profiles
of the projection and the critical points no higher than x. -/
theorem universal (z : Self ho) (z' : Self ho') (x : O) :
    ∃ y, Bands z z' x y ∧ Primitive z' y ∧ ∀ a b,
      atPoint z' a y = atPoint z' b y ↔
        atPoint z a (proj z z x) = atPoint z b (proj z z x) ∧
        ∀ c, cp z c ≤ x → atPoint z a (cp z c) = atPoint z b (cp z c) := by
  obtain ⟨y,hy,e⟩ := sample_join z z' x _ (samples_finite z x) (fun _ h => h.1)
    (by rintro _ ⟨_,c,rfl⟩; exact proj_cp z z c)
  refine ⟨y,hy,fun a ha => ?_,fun a b => ?_⟩
  · have q := (e a (.app a a)).mp ((range_iff z' a y).mp ha)
    apply (RoadRecover.fixed_iff _ _).mpr
    have l : x < cp z a := lt_of_not_ge fun h =>
      not_hit z a ((range_iff z a _).mpr (q.2 (cp z a) ⟨h,a,rfl⟩))
    have t := (hy .gen (.app .gen a)).mp (by
      rw [cp_app]
      exact point_mono z .gen l)
    rw [cp_app] at t
    exact (point_mono z' .gen).lt_iff_lt.mp t
  · rw [e]
    apply and_congr_right
    intro _
    constructor
    · exact fun h c l => h _ ⟨l,c,rfl⟩
    · rintro h _ ⟨l,c,rfl⟩
      exact h c l

#print axioms sample_join
#print axioms universal

variable {z : Self ho} {z' : Self ho'} {x : Set.Iio o} {y : Set.Iio o'}

theorem Bands.fixed (h : Bands z z' x y) (a : Code) :
    atPoint z a x = x ↔ atPoint z' a y = y := by
  rw [RoadRecover.fixed_iff,RoadRecover.fixed_iff]
  have t := h .gen (.app .gen a)
  rwa [cp_app,cp_app,(point_mono z .gen).lt_iff_lt,(point_mono z' .gen).lt_iff_lt] at t

theorem Bands.split (h : Bands z z' x y) (a b : Code)
    (p : Split z (atPoint z a x) (atPoint z b x)) :
    atPoint z' a y < atPoint z' b y := by
  obtain ⟨u,v,l,k⟩ := p
  rw [← point_comp] at l k
  have s := (h _ _).mp l
  have t := (not_congr (h (.comp u b) v)).mp k.not_gt
  rw [point_comp] at s t
  exact (point_mono z' u).lt_iff_lt.mp (s.trans_le (not_lt.mp t))

theorem Bands.live (h : Bands z z' x y) (a : Code) (n : ℕ) :
    atPoint z a x < gamma Alg z n ↔ atPoint z' a y < gamma (universeAlgebra ho') z' n := by
  rw [← CodexRecoverRules.guard_fix,← CodexRecoverRules.guard_fix,
    RoadRecover.fixed_iff,RoadRecover.fixed_iff]
  exact h _ _

theorem Primitive.hit (p : Primitive z x) (a b : Code) (t : O) :
    atPoint z a x = atPoint z (.app a b) t ↔
      atPoint z b x = x ∧ atPoint z a x = t := by
  constructor
  · intro e
    have l : x ∈ Set.range (atPoint z b) :=
      (DotRecoverFullRangeIntersection.reflect_ordinal_range (word z a) (word z b) x).mp ⟨t,e.symm⟩
    have f := p _ l
    refine ⟨f,(point_mono z (.app a b)).injective ?_⟩
    rw [braid,f,e]
  · rintro ⟨f,rfl⟩
    rw [braid,f]

theorem Primitive.miss (p : Primitive z x) (a b : Code) (t : O) :
    atPoint z a t = atPoint z (.app a b) x ↔
      atPoint z a x = x ∧ t = atPoint z b x := by
  constructor
  · intro e
    have l : t ∈ Set.range (atPoint z b) :=
      (DotRecoverFullRangeIntersection.reflect_ordinal_range (word z a) (word z b) t).mp ⟨x,e.symm⟩
    obtain ⟨s,rfl⟩ := l
    have d : atPoint z a s = x := (point_mono z (.app a b)).injective ((braid z a b s).trans e)
    have f := p a ⟨s,d⟩
    exact ⟨f,congrArg _ ((point_mono z a).injective (d.trans f.symm))⟩
  · rintro ⟨f,rfl⟩
    exact (braid z a b x).symm.trans (congrArg _ f)

theorem Primitive.direct (p : Primitive z x) (a b : Code) :
    atPoint z a x = atPoint z (.app a b) x ↔
      atPoint z b x = x ∧ atPoint z a x = x := p.hit a b x

#print axioms root_primitive
#print axioms Primitive.hit
#print axioms Primitive.miss

end LogicUnity.CrossRepo.CodexRecoverRoot

import LogicUnity.CrossRepo.CodexRecoverTower

/-!
# Two chains without any critical-point restriction

For completely arbitrary mixed words a,b, all observations on any two
points transfer simultaneously for the family of a^k and a^k ∘ b.
At an input fixed by a the projection is faithful on both chains.
-/

namespace LogicUnity.CrossRepo.CodexRecoverBoth

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverJoin
open CodexRecoverProjection CodexRecoverProfile CodexRecoverDivision CodexRecoverRoot
open CodexRecoverSample CodexRecoverPower GeminiRecoverKappaShiftCoinc
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Cmp'" => universeComp ho'
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'

open CodexRecoverLift CodexRecoverFamily CodexRecoverChains CodexRecoverTags CodexRecoverTower

variable {T : Set Index} {a b : Code} {W : Set Code}

theorem proj_chain (z : Self ho) (z' : Self ho') (a : Code) (m n : ℕ) (x : O) :
    (atPoint z a)^[m] x = (atPoint z a)^[n] x ↔
      (atPoint z' a)^[m] (proj z z' x) = (atPoint z' a)^[n] (proj z z' x) := by
  constructor
  · rw [← project_iter,← project_iter]
    exact congrArg _
  · rcases lt_or_ge x (cp z a) with l|l
    · have e : atPoint z a x = x := (Alg).crit_fix _ _ l
      exact fun _ => (iterate_fixed e _).trans (iterate_fixed e _).symm
    · intro e
      cases (chain_strict z' ((proj_crit z z' a x).mpr l)).injective e
      rfl

theorem low_lt (z : Self ho) {x : O} (l : x < cp z a) (h : x < atPoint z b x) (m n : ℕ) :
    (atPoint z a)^[m] x < (atPoint z a)^[n] (atPoint z b x) := by
  have e : atPoint z a x = x := (Alg).crit_fix _ _ l
  rw [iterate_fixed e]
  exact h.trans_le ((point_mono z a).iterate n).le_apply

theorem low_keeps (z : Self ho) (z' : Self ho') {x : O}
    (l : x < cp z a) (h : x < atPoint z b x) (g : ∀ i ∈ T, i.2 ∈ termini b) :
    Keeps z z' a a T x (proj z z' x) := by
  have l' : proj z z' x < cp z' a := lt_of_not_ge fun p => l.not_ge ((proj_crit z z' a x).mp p)
  have h' : proj z z' x < atPoint z' b (proj z z' x) :=
    lt_of_le_of_ne (point_mono z' b).le_apply
      (fun e => h.ne' (((proj_bands z z' x).fixed b).mpr e.symm))
  have cases (i) (hi : i ∈ T) : i.2 = none ∨ i.2 = some b := g i hi
  constructor
  · intro i hi j hj
    unfold run
    rcases cases i hi with e|e <;> rcases cases j hj with f|f <;> rw [e,f]
    · exact proj_chain z z' _ _ _ _
    · exact iff_of_false (low_lt z l h _ _).ne (low_lt z' l' h' _ _).ne
    · exact iff_of_false (low_lt z l h _ _).ne' (low_lt z' l' h' _ _).ne'
    · rw [some_act,some_act,← proj_act]
      exact proj_chain z z' _ _ _ _
  · intro i _ u v _
    rw [← project_run,← not_le,← not_le,proj_test]
    exact id

theorem avoid_above (z : Self ho) (z' : Self ho') {x : O}
    (no : ¬ ∃ k, atPoint z b x = (atPoint z a)^[k] x) :
    ∃ y : O', cp z' a ≤ y ∧ ¬ ∃ k, atPoint z' b y = (atPoint z' a)^[k] y := by
  obtain ⟨y,h⟩ := avoid_all z z' no
  refine ⟨join z' (cp z' a) y,(join_left z' y).le_apply,?_⟩
  rintro ⟨k,e⟩
  rw [join_act,iter_join,join_inj] at e
  exact h ⟨k,e.2⟩

theorem transfers_lower (z : Self ho) (z' : Self ho') (a b : Code) :
    Transfers z z' a (chains a b) := by
  apply transfers_extend
  intro x T g
  rw [Set.image_id]
  by_cases hit : ∃ k, atPoint z b x = (atPoint z a)^[k] x
  · obtain ⟨k,hk⟩ := hit
    refine ⟨_,one_chain z z' a x ?_⟩
    intro i hi
    unfold run
    have p : i.2 = none ∨ i.2 = some b := g i hi
    rcases p with e|e
    · rw [e]
      exact ⟨_,rfl⟩
    · rw [e,some_act,hk,← iterate_add_apply]
      exact ⟨_,rfl⟩
  rcases lt_or_ge x (cp z a) with l|l
  · have m : x < atPoint z b x :=
      lt_of_le_of_ne (point_mono z b).le_apply (fun e => hit ⟨0,e.symm⟩)
    exact ⟨_,low_keeps z z' l m g⟩
  obtain ⟨y,l',no⟩ := avoid_above z z' hit
  refine ⟨y,?_,?_⟩
  · intro i hi j hj
    exact ⟨fun e => congrArg (fun i => run z' a i y) (chains_inj z l hit g hi hj e),
      fun e => congrArg (fun i => run z a i x) (chains_inj z' l' no g hi hj e)⟩
  · intro i _ _ _ p k
    exact (k.not_ge (p.trans (l.trans (run_le z a i x)))).elim

theorem bounded_lower (z : Self ho) (l : cp z b ≤ cp z a) :
    Bounded z a (chains a b) := by
  refine ⟨⟨(0,none),Set.mem_insert _ _,rfl⟩,?_⟩
  rintro w ⟨⟨k,u⟩,hu,e⟩
  change u ∈ termini b at hu
  change post a k u = some w at e
  cases k with
  | zero =>
    change u = some w at e
    subst u
    have p : w = b := by simpa [termini] using hu
    exact p ▸ l
  | succ k =>
    by_contra! p
    have h : output z (post a (k+1) u) (cp z a) = cp z a := by
      rw [e,some_act]
      exact (Alg).crit_fix _ _ p
    rw [post_eq,iterate_succ_apply'] at h
    exact not_hit z a ⟨_,h⟩

theorem signed_chains (z : Self ho) (z' : Self ho') (h : Covers z (chains a b) W)
    (P : Pattern (Fin 2)) : Observes Cmp z W P ↔ Observes Cmp' z' W P := by
  rcases le_total (cp z a) (cp z b) with l|l
  · exact signed z z' l 0 h P
  have l' : cp z' b ≤ cp z' a := le_of_not_gt fun p => l.not_gt ((cp_less z z' _ _).mpr p)
  exact ⟨signed_incl z z' (point_of_bounded z z' (bounded_lower z l)
    (transfers_lower z z' a b) h),
    signed_incl z' z (point_of_bounded z' z (bounded_lower z' l')
      (transfers_lower z' z a b) (covers_other z z' h))⟩

#print axioms avoid_above
#print axioms transfers_lower
#print axioms signed_chains

end LogicUnity.CrossRepo.CodexRecoverBoth

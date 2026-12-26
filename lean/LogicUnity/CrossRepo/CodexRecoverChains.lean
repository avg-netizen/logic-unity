import LogicUnity.CrossRepo.CodexRecoverFamily

/-!
# Two chains, with arbitrary powers in each

For mixed words a,b with crit a ≤ crit b, the
equality and loop profiles of the two chains a^k x and a^k b(x) always
transfer. When they overlap the projection is exact. If disjoint, all
relevant critical bounds have already been crossed. Pairing shows that
coverage by a single chain everywhere forces global equality to one power.
-/

namespace LogicUnity.CrossRepo.CodexRecoverChains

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

open CodexRecoverLift CodexRecoverFamily

variable {T : Set Index} {a b d : Code}

theorem chain_strict (z : Self ho) {x : O} (l : cp z a ≤ x) :
    StrictMono (fun k => (atPoint z a)^[k] x) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [iterate_succ_apply]
  exact (point_mono z a).iterate k (GeminiRecoverCompCoinc.act_gt_self_of_crit_le _ l)

theorem project_iter (z : Self ho) (z' : Self ho') (a : Code) (k : ℕ) (x : O) :
    proj z z' ((atPoint z a)^[k] x) = (atPoint z' a)^[k] (proj z z' x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',iterate_succ_apply',proj_act,ih]

theorem project_run (z : Self ho) (z' : Self ho') (a : Code) (i : Index) (x : O) :
    proj z z' (run z a i x) = run z' a i (proj z z' x) := by
  unfold run
  rw [project_iter]
  cases i.2 with
  | none => rfl
  | some b => rw [some_act,some_act,proj_act]

theorem one_chain (z : Self ho) (z' : Self ho') (d : Code) (x : O)
    (h : ∀ i ∈ T, ∃ m, run z a i x = (atPoint z a)^[m] x) :
    Keeps z z' a d T x (proj z z' x) := by
  constructor
  · intro i hi j hj
    rw [← project_run,← project_run]
    refine ⟨congrArg _,?_⟩
    obtain ⟨m,p⟩ := h i hi
    obtain ⟨n,q⟩ := h j hj
    rw [p,q,project_iter,project_iter]
    rcases lt_or_ge x (cp z a) with l|l
    · have e : atPoint z a x = x := (Alg).crit_fix _ _ l
      exact fun _ => (iterate_fixed e _).trans (iterate_fixed e _).symm
    · intro e
      cases (chain_strict z' ((proj_crit z z' a x).mpr l)).injective e
      rfl
  · intro i _ u v _
    rw [← project_run,← not_le,← not_le,proj_test]
    exact id

theorem disjoint (z : Self ho) (a : Code) {x y : O} (l : x ≤ y)
    (no : ¬ ∃ k, y = (atPoint z a)^[k] x) (m n : ℕ) :
    (atPoint z a)^[m] x ≠ (atPoint z a)^[n] y := by
  have lt : x < y := lt_of_le_of_ne l fun e => no ⟨0,e.symm⟩
  intro e
  rcases le_total m n with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [iterate_add_apply,((point_mono z a).iterate m).injective.eq_iff] at e
    exact lt.not_ge (((point_mono z a).iterate k).le_apply.trans_eq e.symm)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [iterate_add_apply,((point_mono z a).iterate n).injective.eq_iff] at e
    exact no ⟨k,e.symm⟩

theorem iter_join (z : Self ho) (a : Code) (m : ℕ) (x y : O) :
    (atPoint z a)^[m] (join z x y) =
      join z ((atPoint z a)^[m] x) ((atPoint z a)^[m] y) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iterate_succ_apply',ih,join_act]

/-- Every local fit to some power, with exponent allowed to depend on
the point, is a fit to one and the same power as a map. -/
theorem uniform_power (z : Self ho) (a b : Code)
    (h : ∀ x : O, ∃ k, atPoint z b x = (atPoint z a)^[k] x) :
    ∃ k, ∀ x : O, atPoint z b x = (atPoint z a)^[k] x := by
  obtain ⟨k,hk⟩ := h (cp z a)
  refine ⟨k,fun x => ?_⟩
  obtain ⟨m,hm⟩ := h (join z (cp z a) x)
  rw [join_act,iter_join,join_inj] at hm
  have p : m = k := (chain_strict z (a := a) le_rfl).injective (hm.1.symm.trans hk)
  exact p ▸ hm.2

theorem avoid_all (z : Self ho) (z' : Self ho') {x : O}
    (no : ¬ ∃ k, atPoint z b x = (atPoint z a)^[k] x) :
    ∃ y : O', ¬ ∃ k, atPoint z' b y = (atPoint z' a)^[k] y := by
  by_contra h
  obtain ⟨k,hk⟩ := uniform_power z' a b (not_exists_not.mp h)
  let i : Index := (0,some b)
  let j : Index := (k,none)
  have e : word z' (encode a i) = word z' (encode a j) := by
    apply (faithful z' _ _).mp
    intro y
    change atPoint z' (encode a i) y = atPoint z' (encode a j) y
    rw [encode_eq,encode_eq]
    exact congrArg (atPoint z' .gen) (hk y)
  have q : atPoint z (encode a i) x = atPoint z (encode a j) x :=
    congrArg (fun w => (Alg).act w x) ((word_eq_iff z z' _ _).mpr e)
  rw [encode_eq,encode_eq,(point_mono z .gen).injective.eq_iff] at q
  exact no ⟨k,q⟩

def termini (b : Code) : Set (Option Code) := {none,some b}
def chains (a b : Code) : Set (Option Code) := extend a id (termini b)

theorem valid_chains (z : Self ho) (h : cp z a ≤ cp z b) : Valid z a b (chains a b) := by
  apply valid_extend
  refine ⟨Set.mem_insert _ _,h,?_⟩
  intro w hw
  have e : w = b := by simpa [termini] using hw
  subst w
  exact ⟨h,le_rfl⟩

theorem chains_inj (z : Self ho) {x : O} (move : cp z a ≤ x)
    (hit : ¬ ∃ k, atPoint z b x = (atPoint z a)^[k] x)
    (g : ∀ i ∈ T, i.2 ∈ termini b) :
    Set.InjOn (fun i => run z a i x) T := by
  have cases (i) (hi : i ∈ T) : i.2 = none ∨ i.2 = some b := g i hi
  have le : x ≤ atPoint z b x := (point_mono z b).le_apply
  intro i hi j hj
  change run z a i x = run z a j x → i = j
  unfold run
  rcases cases i hi with e|e <;> rcases cases j hj with f|f <;> rw [e,f]
  · exact fun t => Prod.ext ((chain_strict z move).injective t) (e.trans f.symm)
  · exact fun t => (disjoint z a le hit _ _ t).elim
  · exact fun t => (disjoint z a le hit _ _ t.symm).elim
  · exact fun t => Prod.ext ((chain_strict z (move.trans le)).injective t) (e.trans f.symm)


theorem chains_keep (z : Self ho) (z' : Self ho') (h : cp z a ≤ cp z b)
    (x : O) (g : ∀ i ∈ T, i.2 ∈ termini b) :
    ∃ y, Keeps z z' a b T x y := by
  have cases (i) (hi : i ∈ T) : i.2 = none ∨ i.2 = some b := g i hi
  by_cases hit : ∃ k, atPoint z b x = (atPoint z a)^[k] x
  · obtain ⟨k,hk⟩ := hit
    refine ⟨_,one_chain z z' b x ?_⟩
    intro i hi
    unfold run
    rcases cases i hi with e|e
    · rw [e]
      exact ⟨_,rfl⟩
    · rw [e,some_act,hk,← iterate_add_apply]
      exact ⟨_,rfl⟩
  · obtain ⟨y,no⟩ := avoid_all z z' hit
    have high : cp z b ≤ x := le_of_not_gt fun l => hit ⟨0,(Alg).crit_fix _ _ l⟩
    have h' : cp z' a ≤ cp z' b := le_of_not_gt fun l => h.not_gt ((cp_less z z' b a).mpr l)
    have high' : cp z' b ≤ y := le_of_not_gt fun l => no ⟨0,(universeAlgebra ho').crit_fix _ _ l⟩
    refine ⟨y,?_,?_⟩
    · intro i hi j hj
      exact ⟨fun e => congrArg (fun i => run z' a i y) (chains_inj z (h.trans high) hit g hi hj e),
        fun e => congrArg (fun i => run z a i x) (chains_inj z' (h'.trans high') no g hi hj e)⟩
    · intro i _ _ _ l k
      exact (k.not_ge (l.trans (high.trans (run_le z a i x)))).elim

theorem transfers_chains (z : Self ho) (z' : Self ho') (h : cp z a ≤ cp z b) :
    Transfers z z' b (chains a b) := by
  apply transfers_extend
  intro x T g
  rw [Set.image_id]
  exact chains_keep z z' h x g

#print axioms one_chain
#print axioms uniform_power
#print axioms avoid_all
#print axioms valid_chains
#print axioms transfers_chains

end LogicUnity.CrossRepo.CodexRecoverChains

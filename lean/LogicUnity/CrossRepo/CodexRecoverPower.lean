import LogicUnity.CrossRepo.CodexRecoverSample

/-!
# Adding arbitrary powers in front of a common application

For a moving a and words u of critical point at least that of a, the
entire family a^k ∘ (a·u), together with the powers a^k themselves,
admits equality-profile descent. Outside the range of a, distinct
exponents cannot meet. One smaller sample handles the remaining tests.
-/

namespace LogicUnity.CrossRepo.CodexRecoverPower

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverJoin
open CodexRecoverProjection CodexRecoverProfile CodexRecoverDivision CodexRecoverRoot
open CodexRecoverSample
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'

abbrev Index := ℕ × Option Code
def lift (a : Code) (i : Index) : Index := (i.1,push a i.2)

def post (a : Code) : ℕ → Option Code → Option Code
  | 0,b => b
  | k+1,b => some (match post a k b with
    | none => a
    | some w => .comp a w)

def encode (a : Code) (i : Index) : Code := wrap (post a i.1 i.2)

noncomputable def run (z : Self ho) (a : Code) (i : Index) (x : O) : O :=
  (atPoint z a)^[i.1] (output z i.2 x)

def Allowed (z : Self ho) (a : Code) (i : Index) : Prop :=
  ∀ b, i.2 = some b → cp z a ≤ cp z b

def Preserves (z : Self ho) (z' : Self ho') (a : Code) (T : Set Index) (x : O) (y : O') : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, run z a i x = run z a j x ↔ run z' a i y = run z' a j y

variable {T : Set Index} {a : Code}

theorem post_eq (z : Self ho) (a : Code) (k : ℕ) (b : Option Code) (x : O) :
    output z (post a k b) x = (atPoint z a)^[k] (output z b x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [post,iterate_succ_apply',← ih]
    cases post a k b with
    | none => rfl
    | some w => exact point_comp z _ _ _

theorem encode_eq (z : Self ho) (a : Code) (i : Index) (x : O) :
    atPoint z (encode a i) x = atPoint z .gen (run z a i x) := by
  unfold encode run
  rw [wrap_act]
  exact congrArg (atPoint z .gen) (post_eq z a _ _ _)

theorem preserves_of_copies (z : Self ho) (z' : Self ho') {x : O}
    (h : Copies z z' false x) (a : Code) (fin : T.Finite) :
    ∃ y, Preserves z z' a T x y := by
  obtain ⟨y,hy⟩ := h _ (fin.image (encode a))
  refine ⟨y,fun i hi j hj => ?_⟩
  have p := (hy _ (Set.mem_image_of_mem _ hi) _ (Set.mem_image_of_mem _ hj)).1
  rwa [encode_eq,encode_eq,encode_eq,encode_eq,
    (point_mono z .gen).injective.eq_iff,(point_mono z' .gen).injective.eq_iff] at p

theorem run_inside (z : Self ho) (a : Code) (i : Index) (t : O) :
    run z a (lift a i) (atPoint z a t) = atPoint z a (run z a i t) := by
  change (atPoint z a)^[i.1] (output z (push a i.2) (atPoint z a t)) =
    atPoint z a ((atPoint z a)^[i.1] (output z i.2 t))
  rw [push_act,← iterate_succ_apply,iterate_succ_apply']

theorem output_outside (z : Self ho) {x : O} (h : x ∉ Set.range (atPoint z a)) (b : Option Code) :
    output z (push a b) x ∉ Set.range (atPoint z a) := by
  cases b with
  | none => exact h
  | some b =>
    rintro ⟨t,p⟩
    obtain ⟨s,hs⟩ := (DotRecoverFullRangeIntersection.reflect_ordinal_range
      (word z a) (word z b) t).mp ⟨x,p.symm⟩
    change atPoint z b s = t at hs
    exact h ⟨s,(point_mono z (.app a b)).injective
      ((CodexRecoverProfile.braid z _ _ _).trans ((congrArg _ hs).trans p))⟩

theorem distinct_steps {α : Type*} {f : α → α} (inj : Injective f) {x y : α}
    (hx : x ∉ Set.range f) (hy : y ∉ Set.range f) (m n : ℕ) :
    f^[m] x = f^[n] y ↔ m = n ∧ x = y := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      rw [iterate_zero_apply,iterate_succ_apply']
      exact iff_of_false (fun e => hx ⟨_,e.symm⟩) (by simp)
  | succ m ih =>
    cases n with
    | zero =>
      rw [iterate_zero_apply,iterate_succ_apply']
      exact iff_of_false (fun e => hy ⟨_,e⟩) (by simp)
    | succ n =>
      rw [iterate_succ_apply',iterate_succ_apply',inj.eq_iff,ih,Nat.succ.injEq]

theorem run_outside (z : Self ho) {x : O} (h : x ∉ Set.range (atPoint z a)) (i j : Index) :
    run z a (lift a i) x = run z a (lift a j) x ↔
    i.1 = j.1 ∧ output z (push a i.2) x = output z (push a j.2) x :=
  distinct_steps (point_mono z a).injective (output_outside z h _) (output_outside z h _) _ _

#print axioms run_inside
#print axioms run_outside

/-- Pair the reflected image with the critical point, so it is
outside the range. All the lifted letters fix the extra coordinate. -/
noncomputable def outside (z : Self ho) (a : Code) (s : O) : O :=
  join z (cp z a) (atPoint z a s)

theorem outside_range (z : Self ho) (a : Code) (s : O) :
    outside z a s ∉ Set.range (atPoint z a) :=
  fun h => not_hit z a ((join_range z _ _ _).mp h).1

theorem outside_eval (z : Self ho) (a : Code) (s : O) (i : Index) (hi : Allowed z a i) :
    output z (push a i.2) (outside z a s) = outside z a (output z i.2 s) := by
  cases e : i.2 with
  | none => rfl
  | some b =>
    have l : cp z a < cp z (.app a b) := by
      rw [cp_app]
      exact ((Alg).crit_lt (word z a)).trans_le ((point_mono z a).monotone (hi b e))
    have hf : atPoint z (.app a b) (cp z a) = cp z a := (RoadRecover.fixed_iff _ _).mpr l
    unfold outside
    rw [push_some,join_act,hf,CodexRecoverProfile.braid,some_act]

theorem outside_inj (z : Self ho) (a : Code) : Injective (outside z a) :=
  (join_right z _).injective.comp (point_mono z a).injective

def base (i : Index) : Index := (0,i.2)

theorem lift_outside (z : Self ho) (z' : Self ho') {x t : O}
    (h : x ∉ Set.range (atPoint z a)) (sample : Sample z a x t)
    (allowed : ∀ i ∈ T, Allowed z a i) {s : O'} (copy : Preserves z z' a (base '' T) t s) :
    Preserves z z' a (lift a '' T) x (outside z' a s) := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  have pass (k) (hk : k ∈ T) : Allowed z' a k :=
    fun b e => le_of_not_gt fun l =>
      (allowed _ hk b e).not_gt ((cp_less z z' b a).mpr l)
  rw [run_outside z h,run_outside z' (outside_range _ _ _),sample.eq,
    outside_eval z' a s i (pass _ hi),outside_eval z' a s j (pass _ hj),
    (outside_inj z' a).eq_iff]
  exact and_congr_right fun _ => copy _ (Set.mem_image_of_mem _ hi) _ (Set.mem_image_of_mem _ hj)

theorem lift_inside (z : Self ho) (z' : Self ho') {t : O} {s : O'}
    (copy : Preserves z z' a T t s) :
    Preserves z z' a (lift a '' T) (atPoint z a t) (atPoint z' a s) := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  rw [run_inside,run_inside,run_inside,run_inside,
    (point_mono z a).injective.eq_iff,(point_mono z' a).injective.eq_iff]
  exact copy _ hi _ hj

/-- At any possible first failure, these families can all be copied.
The bottom words (i.2) are arbitrary, and can be different for every i. -/
theorem first_power (z : Self ho) (z' : Self ho') {x : O}
    (move : x < atPoint z a x) (less : ∀ t < x, Copies z z' false t)
    (fin : T.Finite) (allowed : ∀ i ∈ T, Allowed z a i) :
    ∃ y, Preserves z z' a (lift a '' T) x y := by
  by_cases h : x ∈ Set.range (atPoint z a)
  · obtain ⟨t,ht⟩ := h
    have lt := (point_mono z a).lt_iff_lt.mp (ht.trans_lt move)
    obtain ⟨s,hs⟩ := preserves_of_copies z z' (less t lt) a fin
    exact ⟨_,ht ▸ lift_inside z z' hs⟩
  · obtain ⟨t,l,p⟩ := sample_below z a move
    obtain ⟨s,hs⟩ := preserves_of_copies z z' (less t l) a (fin.image base)
    exact ⟨_,lift_outside z z' h p allowed hs⟩

#print axioms lift_outside
#print axioms lift_inside
#print axioms first_power

end LogicUnity.CrossRepo.CodexRecoverPower

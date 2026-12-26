import LogicUnity.CrossRepo.CodexRecoverLift

/-!
# Closure of equality and loop transfer under adding powers

For a family C, form all a^k ∘ (a·w) with w in C, including identity
when available. The transfer property persists if no word of C has smaller
critical point than a. The argument can be iterated.
-/

namespace LogicUnity.CrossRepo.CodexRecoverFamily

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

open CodexRecoverLift

variable {a b d : Code} {C : Set (Option Code)}

def Valid (z : Self ho) (a d : Code) (C : Set (Option Code)) :=
  none ∈ C ∧ cp z a ≤ cp z d ∧ ∀ b, some b ∈ C → cp z a ≤ cp z b ∧ cp z b ≤ cp z d

def Fits (z : Self ho) (z' : Self ho') (d : Code)
    (C : Set (Option Code)) (x : O) (y : O') :=
  (∀ u ∈ C, ∀ v ∈ C, output z u x = output z v x ↔ output z' u y = output z' v y) ∧
  (∀ w ∈ C, ∀ u v, val z u v ≤ cp z d →
    output z w x < val z u v → output z' w y < val z' u v)

def Transfers (z : Self ho) (z' : Self ho') (d : Code) (C : Set (Option Code)) :=
  ∀ x : O, ∃ y, Fits z z' d C x y

def name (a : Code) (i : Index) := post a i.1 i.2

def extend (a : Code) (f : Index → Index) (C : Set (Option Code)) :=
  (name a ∘ f) '' {i : Index | i.2 ∈ C}

def attach (a : Code) (C : Set (Option Code)) := extend a (lift a) C

theorem name_eq (z : Self ho) (a : Code) (i : Index) (x : O) :
    output z (name a i) x = run z a i x := post_eq z a _ _ _

theorem valid_le (z : Self ho) (h : Valid z a d C) {i : Index} (hi : i.2 ∈ C) :
    Allowed z a i := by
  intro b e
  rw [e] at hi
  exact (h.2.2 b hi).1

theorem post_cp (z : Self ho) (k : ℕ) {u : Option Code}
    (all : ∀ w, u = some w → cp z a ≤ cp z w)
    (e : post a (k+1) u = some b) : cp z b = cp z a := by
  have p (x : O) : atPoint z b x = (atPoint z a)^[k+1] (output z u x) := by
    rw [← some_act,← e,post_eq]
  apply le_antisymm
  · by_contra! l
    have fixed : atPoint z b (cp z a) = cp z a := (Alg).crit_fix _ _ l
    rw [p,iterate_succ_apply'] at fixed
    exact not_hit z a ⟨_,fixed⟩
  · by_contra! l
    have fixed : output z u (cp z b) = cp z b := by
      cases h : u with
      | none => rfl
      | some w => exact (Alg).crit_fix (word z w) _ (l.trans_le (all w h))
    have f : atPoint z a (cp z b) = cp z b := (Alg).crit_fix _ _ l
    have r := p (cp z b)
    rw [fixed,iterate_fixed f] at r
    exact ((Alg).crit_lt (word z b)).ne' r

theorem valid_extend (z : Self ho) (h : Valid z a d C) :
    Valid z a d (extend a id C) := by
  refine ⟨⟨(0,none),h.1,rfl⟩,h.2.1,?_⟩
  rintro b ⟨⟨k,u⟩,hu,e⟩
  change u ∈ C at hu
  change post a k u = some b at e
  cases k with
  | zero =>
    change u = some b at e
    exact h.2.2 _ (e ▸ hu)
  | succ k =>
    rw [post_cp z k (valid_le z h (i := (0,u)) hu) e]
    exact ⟨le_rfl,h.2.1⟩

theorem valid_push (z : Self ho) (h : Valid z a d C) :
    Valid z a (.app a d) (push a '' C) := by
  refine ⟨⟨none,h.1,rfl⟩,?_,?_⟩
  · rw [cp_app]
    exact h.2.1.trans (point_mono z a).le_apply
  rintro b ⟨_|u,hu,e⟩
  · contradiction
  change some (Code.app a u) = some b at e
  cases Option.some.inj e
  rw [cp_app,cp_app]
  exact ⟨(h.2.2 _ hu).1.trans (point_mono z a).le_apply,(point_mono z a).monotone (h.2.2 _ hu).2⟩

theorem valid_attach (z : Self ho) (h : Valid z a d C) :
    Valid z a (.app a d) (attach a C) := by
  have v := valid_extend z (valid_push z h)
  refine ⟨⟨(0,none),h.1,rfl⟩,v.2.1,?_⟩
  rintro b ⟨i,hi,e⟩
  exact v.2.2 b ⟨lift a i,Set.mem_image_of_mem _ hi,e⟩

theorem transfers_extend (z : Self ho) (z' : Self ho') {f : Index → Index}
    (h : ∀ x : O, ∀ T : Set Index, (∀ i ∈ T, i.2 ∈ C) →
      ∃ y, Keeps z z' a d (f '' T) x y) :
    Transfers z z' d (extend a f C) := by
  intro x
  obtain ⟨y,p,q⟩ := h x {i | i.2 ∈ C} (fun _ hi => hi)
  refine ⟨y,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    rw [Function.comp_apply,Function.comp_apply,name_eq,name_eq,name_eq,name_eq]
    exact p _ (Set.mem_image_of_mem _ hi) _ (Set.mem_image_of_mem _ hj)
  · rintro _ ⟨i,hi,rfl⟩
    rw [Function.comp_apply,name_eq,name_eq]
    exact q _ (Set.mem_image_of_mem _ hi)

theorem transfers_base (z : Self ho) (z' : Self ho') (h : Transfers z z' d C)
    (x : O) {T : Set Index} (g : ∀ i ∈ T, i.2 ∈ C) :
    ∃ y, Keeps z z' a d (base '' T) x y := by
  obtain ⟨y,p,q⟩ := h x
  refine ⟨y,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact p i.2 (g _ hi) j.2 (g _ hj)
  · rintro _ ⟨i,hi,rfl⟩
    exact q i.2 (g _ hi)

def Closed (a : Code) (C : Set (Option Code)) := ∀ k, ∀ u ∈ C, post a k u ∈ C

theorem post_add (a : Code) (u : Option Code) (k l : ℕ) :
    post a (k+l) u = post a k (post a l u) := by
  induction k with
  | zero => simp [post]
  | succ k ih => rw [Nat.succ_add,post,post,ih]

theorem closed_extend (a : Code) (C : Set (Option Code)) :
    Closed a (extend a id C) := by
  rintro k _ ⟨i,hi,rfl⟩
  exact ⟨(k+i.1,i.2),hi,post_add _ _ _ _⟩

theorem closed_attach (a : Code) (C : Set (Option Code)) :
    Closed a (attach a C) := by
  rintro k _ ⟨i,hi,rfl⟩
  exact ⟨(k+i.1,i.2),hi,post_add _ _ _ _⟩

theorem transfers_run (z : Self ho) (z' : Self ho') (h : Transfers z z' d C)
    (c : Closed a C) (x : O) {T : Set Index} (g : ∀ i ∈ T, i.2 ∈ C) :
    ∃ y, Keeps z z' a d T x y := by
  obtain ⟨y,p,q⟩ := h x
  refine ⟨y,?_,?_⟩
  · intro i hi j hj
    have e := p (name a i) (c _ _ (g i hi)) (name a j) (c _ _ (g j hj))
    rwa [name_eq,name_eq,name_eq,name_eq] at e
  · intro i hi u v l
    have e := q (name a i) (c _ _ (g i hi)) u v l
    rwa [name_eq,name_eq] at e

theorem transfers_attach (z : Self ho) (z' : Self ho') (h : Transfers z z' d C)
    (v : Valid z a d C) (c : Closed a C) :
    Transfers z z' (.app a d) (attach a C) := by
  apply transfers_extend
  intro x T g
  by_cases hx : x ∈ Set.range (atPoint z a)
  · obtain ⟨t,rfl⟩ := hx
    obtain ⟨s,hs⟩ := transfers_run z z' h c t g
    exact ⟨_,inside_keep z z' hs⟩
  · have m : x < atPoint z a x :=
      lt_of_le_of_ne (point_mono z a).le_apply (fun e => hx ⟨_,e.symm⟩)
    obtain ⟨t,_,sample,read⟩ := read_sample z a m
    obtain ⟨s,hs⟩ := transfers_base z z' (a := a) h t g
    exact ⟨_,outside_keep z z' hx sample read (fun _ hi => valid_le z v (g _ hi)) hs⟩

#print axioms valid_attach
#print axioms closed_attach
#print axioms transfers_attach

end LogicUnity.CrossRepo.CodexRecoverFamily

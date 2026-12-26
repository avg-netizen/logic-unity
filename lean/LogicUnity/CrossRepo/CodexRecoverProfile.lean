import LogicUnity.CrossRepo.CodexRecoverWeak
import LogicUnity.CrossRepo.DotRecoverFullOrbitRoots

/-!
# One-point profiles for the two remaining RECOVER questions

Two-point signed inclusion is exactly finite one-variable equality
profile inclusion. A common left multiple lets one read every equality
from a single pair of points. Full signed inclusion additionally requires
the directions of the comparisons.
-/

namespace LogicUnity.CrossRepo.CodexRecoverProfile

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverTwo CodexRecoverJoin
open CodexRecoverProjection CodexRecoverRules DotRecoverFullOreActual
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitRoots
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
local notation "Cmp'" => universeComp ho'
local notation "O'" => Set.Iio o'
variable {W : Set Code} {ord : Bool}

/-- Equality is always recorded. The flag adds strict order. -/
def Match (z : Self ho) (z' : Self ho') (ord : Bool) (W : Set Code) (x : O) (y : O') : Prop :=
  ∀ a ∈ W, ∀ b ∈ W,
    (atPoint z a x = atPoint z b x ↔ atPoint z' a y = atPoint z' b y) ∧
    (ord = true → (atPoint z a x < atPoint z b x ↔ atPoint z' a y < atPoint z' b y))

def Copies (z : Self ho) (z' : Self ho') (ord : Bool) (x : O) : Prop :=
  ∀ W : Set Code, W.Finite → ∃ y, Match z z' ord W x y

def Full (z : Self ho) (z' : Self ho') : Prop :=
  ∀ (J : Type) [Finite J] (W : Set Code), W.Finite → ∀ P : Pattern J,
    Observes Cmp z W P → Observes Cmp' z' W P

theorem point_mono (z : Self ho) (a : Code) : StrictMono (atPoint z a) := (actual z).strict a

theorem braid (z : Self ho) (a b : Code) (x : O) :
    atPoint z (.app a b) (atPoint z a x) = atPoint z a (atPoint z b x) :=
  (actual z).braid _ _ _

/-- Common left multiple of any finite family, with the same factors
in the two models. -/
theorem multiple (z : Self ho) (z' : Self ho') (hW : W.Finite) :
    ∃ d : Code, ∃ c : Code → Code, ∀ a ∈ W,
      (∀ x : O, atPoint z d x = atPoint z (c a) (atPoint z a x)) ∧
      (∀ y : O', atPoint z' d y = atPoint z' (c a) (atPoint z' a y)) := by
  induction W, hW using Set.Finite.induction_on with
  | empty => exact ⟨.gen,id,by simp⟩
  | @insert w W nw _ ih =>
    obtain ⟨d,c,h⟩ := ih
    let f (a : Code) := if a = w then d else Code.comp (.app d w) (c a)
    refine ⟨.comp d w,f,?_⟩
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|ha
    · simp only [f,if_true,point_comp,and_self,implies_true]
    · have ne : a ≠ w := fun e => nw (e ▸ ha)
      have eq : f a = .comp (.app d w) (c a) := if_neg ne
      rw [eq]
      constructor
      · intro x
        rw [point_comp,point_comp,← (h _ ha).1,braid]
      · intro y
        rw [point_comp,point_comp,← (h _ ha).2,braid]

theorem copies_of_two (z : Self ho) (z' : Self ho') (incl : Two z z') (x : O) :
    Copies z z' false x := by
  intro W hW
  obtain ⟨d,c,h⟩ := multiple z z' hW
  let f (p : Code × Code) := Code.comp (c p.1) p.2
  let V := insert d (f '' (W ×ˢ W))
  have hV : V.Finite := ((hW.prod hW).image f).insert _
  let p : Fin 2 → O := ![x,atPoint z d x]
  obtain ⟨y,hy⟩ := incl V hV (exactPattern z p) ⟨p,fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  have edge (w : Code) (hw : w ∈ V) :
      atPoint z' w (y 0) = y 1 ↔ atPoint z w x = atPoint z d x := hy.2 _ hw 0 1
  have ed : atPoint z' d (y 0) = y 1 := (edge _ (Set.mem_insert _ _)).mpr rfl
  refine ⟨y 0,fun a ha b hb => ⟨?_,by simp⟩⟩
  have e := edge (f (a,b)) (Set.mem_insert_of_mem _
    (Set.mem_image_of_mem f (show (a,b) ∈ W ×ˢ W from ⟨ha,hb⟩)))
  change atPoint z' (.comp (c a) b) (y 0) = y 1 ↔ atPoint z (.comp (c a) b) x = _ at e
  rw [← ed,(h a ha).2,(h a ha).1,point_comp,point_comp,
    (point_mono z' (c a)).injective.eq_iff,(point_mono z (c a)).injective.eq_iff] at e
  exact eq_comm.trans (e.symm.trans eq_comm)

/-- Exactly the equality profiles of mixed words at one free point.
There is no order data or distinguished cap in this criterion. -/
theorem two_iff_copies (z : Self ho) (z' : Self ho') :
    Two z z' ↔ ∀ x, Copies z z' false x := by
  refine ⟨copies_of_two z z',fun h => (two_iff_rules z z').mpr ?_⟩
  intro E hE a b rule x hx
  obtain ⟨y,hy⟩ := h x _ ((hE.insert b).insert a)
  apply (hy b (by simp) a (by simp)).1.mpr
  exact rule y fun e he => (hy e (by simp [he]) a (by simp)).1.mp (hx e he)

#print axioms multiple
#print axioms two_iff_copies

def wrap : Option Code → Code
  | none => .gen
  | some a => .comp .gen a

theorem wrap_act (z : Self ho) (a : Option Code) (x : O) :
    atPoint z (wrap a) x = atPoint z .gen ((actualCore z).act a x) := by
  cases a with
  | none => rfl
  | some a => exact point_comp z _ _ _

theorem full_iff_copies (z : Self ho) (z' : Self ho') :
    Full z z' ↔ ∀ x, Copies z z' true x := by
  unfold Full
  rw [recover_iff]
  constructor
  · intro h x W hW
    let f (p : Code × Code) := (some p.1,some p.2)
    let L := ((hW.prod hW).image f).toFinset.toList
    obtain ⟨y,hy⟩ := h x L
    have lt a (ha : a ∈ W) b (hb : b ∈ W) :
        atPoint z a x < atPoint z b x ↔ atPoint z' a y < atPoint z' b y := by
      have hp : f (a,b) ∈ L := by
        simp only [L,Finset.mem_toList,Set.Finite.mem_toFinset]
        exact Set.mem_image_of_mem f (show (a,b) ∈ W ×ˢ W from ⟨ha,hb⟩)
      exact (hy _ hp).2
    refine ⟨y,fun a ha b hb => ⟨?_,fun _ => lt _ ha _ hb⟩⟩
    rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,lt a ha b hb,lt b hb a ha]
    simp
  · intro h x L
    let V := L.map Prod.fst ++ L.map Prod.snd
    obtain ⟨y,hy⟩ := h x _ ((List.finite_toSet V).image wrap)
    have cmp a (ha : a ∈ V) b (hb : b ∈ V) :
        (actualCore z).act a x < (actualCore z).act b x ↔
          (actualCore z').act a y < (actualCore z').act b y := by
      have p := (hy _ (Set.mem_image_of_mem wrap ha) _ (Set.mem_image_of_mem wrap hb)).2 rfl
      rwa [wrap_act,wrap_act,wrap_act,wrap_act,
        (point_mono z .gen).lt_iff_lt,(point_mono z' .gen).lt_iff_lt] at p
    refine ⟨y,fun p hp => ?_⟩
    have l : p.1 ∈ V := List.mem_append_left _ (List.mem_map_of_mem hp)
    have r : p.2 ∈ V := List.mem_append_right _ (List.mem_map_of_mem hp)
    exact ⟨not_lt.symm.trans ((not_congr (cmp _ r _ l)).trans not_lt),cmp _ l _ r⟩

#print axioms full_iff_copies


theorem range_iff (z : Self ho) (b : Code) (x : O) :
    x ∈ Set.range (atPoint z b) ↔ atPoint z b x = atPoint z (.app b b) x :=
  (actual z).range_eq _ _

/-- Every finite profile at x pulls back to one finite profile at r if
the two points share a future image. Two extra labels test the range. -/
theorem copies_of_connected (z : Self ho) (z' : Self ho') {r x : O}
    (conn : Connected (actual z) r x) (hr : Copies z z' ord r) : Copies z z' ord x := by
  obtain ⟨a,b,h⟩ := conn
  change atPoint z a r = atPoint z b x at h
  intro W hW
  let f (w : Code) := Code.comp (.app b w) a
  let l := Code.comp b a
  let m := Code.comp (.app b b) a
  let V := insert l (insert m (f '' W))
  obtain ⟨s,hs⟩ := hr V (((hW.image f).insert m).insert l)
  have mem : atPoint z' a s ∈ Set.range (atPoint z' b) := by
    apply (range_iff z' b _).mpr
    rw [← point_comp,← point_comp]
    apply (hs l (by simp [V]) m (by simp [V])).1.mp
    unfold l m
    rw [point_comp,point_comp]
    exact (range_iff z b _).mp ⟨x,h.symm⟩
  obtain ⟨y,hy⟩ := mem
  have sub w (hw : w ∈ W) : f w ∈ V :=
    .inr (.inr (Set.mem_image_of_mem f hw))
  have src w : atPoint z (f w) r = atPoint z b (atPoint z w x) := by
    unfold f
    rw [point_comp,h,braid]
  have tgt w : atPoint z' (f w) s = atPoint z' b (atPoint z' w y) := by
    unfold f
    rw [point_comp,← hy,braid]
  refine ⟨y,fun c hc d hd => ?_⟩
  have e := hs _ (sub c hc) _ (sub d hd)
  rwa [src,src,tgt,tgt,(point_mono z b).injective.eq_iff,(point_mono z' b).injective.eq_iff,
    (point_mono z b).lt_iff_lt,(point_mono z' b).lt_iff_lt] at e

/-- Every point fixed by its own projection has its entire ordered
profile copied by a single point, independently of the word set. -/
theorem copies_of_proj (z : Self ho) (z' : Self ho') {x : O}
    (fixed : proj z z x = x) : Copies z z' ord x := by
  intro W _
  have ret (a : Code) : proj z' z (atPoint z' a (proj z z' x)) = atPoint z a x := by
    rw [proj_act,proj_comp,fixed]
  have send (a : Code) : proj z z' (atPoint z a x) = atPoint z' a (proj z z' x) := proj_act _ _ _ _
  refine ⟨proj z z' x,fun a _ b _ => ⟨?_,fun _ => ?_⟩⟩
  · exact ⟨fun e => (send a).symm.trans ((congrArg _ e).trans (send b)),
      fun e => (ret a).symm.trans ((congrArg _ e).trans (ret b))⟩
  · constructor
    · exact fun h => lt_of_not_ge fun p =>
        h.not_ge ((ret b).symm.trans_le ((proj_mono z' z p).trans_eq (ret a)))
    · exact fun h => lt_of_not_ge fun p =>
        h.not_ge ((send b).symm.trans_le ((proj_mono z z' p).trans_eq (send a)))

/-- A first missing point, in either problem, is a root outside the
projection. No smaller point has even one common forward image with it. -/
theorem first_failure (z : Self ho) (z' : Self ho')
    (bad : ¬∀ x, Copies z z' ord x) :
    ∃ x, ¬Copies z z' ord x ∧ (∀ y < x, Copies z z' ord y) ∧
      Root (actual z) x ∧ proj z z x < x := by
  let S := {x | ¬Copies z z' ord x}
  have ne : S.Nonempty := not_forall.mp bad
  let x := WellFounded.min wellFounded_lt S ne
  have fail : ¬Copies z z' ord x := WellFounded.min_mem wellFounded_lt S ne
  have ok (y) (hy : y < x) : Copies z z' ord y :=
    Classical.byContradiction fun h => hy.not_ge (WellFounded.min_le wellFounded_lt (s := S) h)
  refine ⟨x,fail,ok,fun y h => le_of_not_gt fun l => ?_,?_⟩
  · exact fail (copies_of_connected z z' h (ok y l))
  · exact lt_of_le_of_ne (proj_le z z fun _ _ h => h) (fun h => fail (copies_of_proj z z' h))

#print axioms copies_of_connected
#print axioms copies_of_proj
#print axioms first_failure

end LogicUnity.CrossRepo.CodexRecoverProfile

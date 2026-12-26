import LogicUnity.CrossRepo.CodexRecoverJoin
import LogicUnity.CrossRepo.CodexRecoverProjection

/-!
# The remaining two-point question is an implication between equations

Let a be a word labelling an upward edge. A word b is forced on the edge
if it agrees with a at every input where the required words agree with a,
and the required loops at x and at a(x) hold. There is no requirement that
a moves x in this test, or that any other missing edge be absent.
-/

namespace LogicUnity.CrossRepo.CodexRecoverKernel

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverTwo CodexRecoverJoin
open CodexRecoverProjection DotRecoverFullOreActual
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
local notation "Cmp'" => universeComp ho'
local notation "O'" => Set.Iio o'

variable {W E L U : Set Code} {P : Pattern (Fin 2)} {a b : Code}

def Agrees (z : Self ho) (E L U : Set Code) (a : Code) (x : O) : Prop :=
  (∀ e ∈ E, atPoint z e x = atPoint z a x) ∧
  (∀ l ∈ L, atPoint z l x = x) ∧
  (∀ u ∈ U, atPoint z u (atPoint z a x) = atPoint z a x)

def Forces (z : Self ho) (E L U : Set Code) (a b : Code) : Prop :=
  ∀ x : O, Agrees z E L U a x → atPoint z b x = atPoint z a x

def Reflects (z : Self ho) (z' : Self ho') (W : Set Code) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, ∀ E ⊆ W, ∀ L ⊆ W, ∀ U ⊆ W,
    Forces z' E L U a b → Forces z E L U a b

theorem reflects_of_signed (z : Self ho) (z' : Self ho')
    (incl : ∀ P : Pattern (Fin 2), Observes Cmp z W P → Observes Cmp' z' W P) :
    Reflects z z' W := by
  intro a ha b hb E hE L hL U hU forced x hx
  let p : Fin 2 → O := ![x,atPoint z a x]
  obtain ⟨y,hy⟩ := incl (exactPattern z p) ⟨p,fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  have edge (w) (hw : w ∈ W) (i j) : atPoint z' w (y i) = y j ↔ atPoint z w (p i) = p j :=
    hy.2 _ hw _ _
  have ey : atPoint z' a (y 0) = y 1 := (edge a ha 0 1).mpr rfl
  apply (edge b hb 0 1).mp
  refine (forced (y 0) ⟨?_,?_,?_⟩).trans ey
  · intro e he
    rw [ey]
    exact (edge _ (hE he) 0 1).mpr (hx.1 _ he)
  · exact fun l hl => (edge _ (hL hl) 0 0).mpr (hx.2.1 _ hl)
  · intro u hu
    rw [ey]
    exact (edge _ (hU hu) 1 1).mpr (hx.2.2 _ hu)

theorem reflected_probe (z : Self ho) (z' : Self ho') (hr : Reflects z z' W)
    {x : Fin 2 → O} (hx : Shows Cmp z W P x) {i j : Fin 2} (lt : x i < x j)
    (ha : a ∈ W) (ea : atPoint z a (x i) = x j)
    {b : W} (nb : atPoint z b.val (x i) ≠ x j) :
    HasProbe z' P (W := W) (.inr (b,i,j)) := by
  let F (k l : Fin 2) := {w ∈ W | P.move w k l}
  have sub (k l) : F k l ⊆ W := fun _ h => h.1
  have bad : ¬ Forces z (F i j) (F i i) (F j j) a b.val := by
    intro f
    apply nb
    refine (f (x i) ⟨?_,?_,?_⟩).trans ea
    · exact fun e he => ((hx.2 e he.1 i j).mpr he.2).trans ea.symm
    · exact fun e he => (hx.2 e he.1 i i).mpr he.2
    · intro e he
      rw [ea]
      exact (hx.2 e he.1 j j).mpr he.2
  have other : ¬ Forces z' (F i j) (F i i) (F j j) a b.val :=
    fun f => bad (hr a ha b.val b.prop _ (sub i j) _ (sub i i) _ (sub j j) f)
  unfold Forces at other
  push Not at other
  obtain ⟨t,ht,ne⟩ := other
  let y (k : Fin 2) := if k = i then t else atPoint z' a t
  have yi : y i = t := if_pos rfl
  have yj : y j = atPoint z' a t := if_neg (fun h => lt.ne (congrArg x h.symm))
  have lr : y i ≤ y j := by
    rw [yi,yj]
    exact ((actual z').strict a).le_apply
  have ij : i ≠ j := fun h => lt.ne (congrArg x h)
  have cases (k : Fin 2) : k = i ∨ k = j := by omega
  refine ⟨y,⟨fun k l h => ?_,fun w hw k l m => ?_⟩,fun _ => ?_⟩
  · have d := ((positive_iff z x).mp hx).1.order k l h
    rcases cases k with hk|hk <;> rcases cases l with hl|hl <;> rw [hk,hl] at d ⊢
    · exact lr
    · exact (lt.not_ge d).elim
  · rcases cases k with hk|hk <;> rcases cases l with hl|hl <;> rw [hk,hl] at m ⊢
    · rw [yi]
      exact ht.2.1 w ⟨hw,m⟩
    · rw [yi,yj]
      exact ht.1 w ⟨hw,m⟩
    · exact (lt.not_ge (((actual z).strict w).le_apply.trans_eq ((hx.2 w hw j i).mpr m))).elim
    · rw [yj]
      exact ht.2.2 w ⟨hw,m⟩
  · rw [yi,yj]
    exact ne

#print axioms reflects_of_signed
#print axioms reflected_probe

/-- Keep every original loop, every missing loop, all order information
and all positive edges. Only extra upward edges could appear. -/
theorem weak_at_edge (z : Self ho) (z' : Self ho')
    {x : Fin 2 → O} (hx : Shows Cmp z W P x) {i j : Fin 2} (lt : x i < x j)
    (ea : atPoint z a (x i) = x j) :
    ∃ y : Fin 2 → O', Positive z' W P y ∧
      (∀ k l, y k < y l ↔ P.lt k l) ∧
      (∀ w ∈ W, ∀ k, atPoint z' w (y k) = y k ↔ P.move w k k) := by
  let p := proj z z' ∘ x
  have eq (w : Code) (k l) (e : atPoint z w (x k) = x l) : atPoint z' w (p k) = p l :=
    (proj_act z z' w (x k)).symm.trans (congrArg (proj z z') e)
  have loop (w : Code) k : atPoint z' w (p k) = p k ↔ atPoint z w (x k) = x k := by
    rw [RoadRecover.fixed_iff,RoadRecover.fixed_iff]
    exact not_le.symm.trans (((proj_crit z z' w (x k)).not).trans not_le)
  refine ⟨p,⟨fun k l h => proj_mono z z' (((positive_iff z x).mp hx).1.order k l h),
    fun w hw k l h => eq w k l ((hx.2 _ hw k l).mpr h)⟩,fun k l => ?_,
    fun w hw k => (loop w k).trans (hx.2 _ hw k k)⟩
  apply Iff.trans _ (hx.1 k l)
  have neq : i ≠ j := fun e => lt.ne (congrArg x e)
  have cases (k : Fin 2) : k = i ∨ k = j := by omega
  have hp : p i < p j := by
    have h : p i ≤ p j := proj_mono z z' lt.le
    exact h.lt_of_ne fun e => lt.ne ((loop a i).mp ((eq _ _ _ ea).trans e.symm) |>.symm.trans ea)
  rcases cases k with hk|hk <;> rcases cases l with hl|hl <;> rw [hk,hl] <;>
    simp [lt,hp,lt.not_gt,hp.not_gt]

theorem signed_of_reflects (z : Self ho) (z' : Self ho') (hW : W.Finite)
    (hr : Reflects z z' W) (obs : Observes Cmp z W P) : Observes Cmp' z' W P := by
  by_cases no : ∀ w ∈ W, ∀ i j : Fin 2, P.lt i j ∨ P.lt j i → ¬ P.move w i j
  · exact (GeminiRecoverMultiPoints.fin_invariant_of_no_edge z z' hW P no).mp obs
  push Not at no
  obtain ⟨a,ha,i,j,order,m⟩ := no
  obtain ⟨x,hx⟩ := obs
  have ea : atPoint z a (x i) = x j := (hx.2 _ ha _ _).mpr m
  have lt := (hx.1 i j).mpr (order.resolve_right (fun b =>
    ((hx.1 j i).mpr b).not_ge (((actual z).strict a).le_apply.trans_eq ea)))
  obtain ⟨y,hy,ord,loop⟩ := weak_at_edge z z' hx lt ea
  apply (observes_iff_probes z' hW).mpr
  rintro (⟨k,l⟩|⟨b,k,l⟩)
  · exact ⟨y,hy,fun p => ((ord _ _).mpr p).ne⟩
  · by_cases kn : k = i ∧ l = j
    · obtain ⟨rfl,rfl⟩ := kn
      by_cases h : P.move b.val k l
      · exact ⟨y,hy,fun n => (n h).elim⟩
      exact reflected_probe z z' hr hx lt ha ea (fun e => h ((hx.2 b.val b.prop _ _).mp e))
    · refine ⟨y,hy,fun neg e => ?_⟩
      by_cases h : k = l
      · subst l
        exact neg ((loop _ b.prop k).mp e)
      have ij : i ≠ j := fun h => lt.ne (congrArg x h)
      have rev : k = j ∧ l = i := by omega
      rw [rev.1,rev.2] at e
      exact ((ord i j).mpr ((hx.1 i j).mp lt)).not_ge
        (((actual z').strict b.val).le_apply.trans_eq e)

/-- For two arbitrary points and a fixed finite word set, inclusion of
signed observations is exactly reflection of the conditional equations.
The premise of each implication is a conjunction of equalities alone. -/
theorem signed_iff_reflects (z : Self ho) (z' : Self ho') (hW : W.Finite) :
    (∀ P : Pattern (Fin 2), Observes Cmp z W P → Observes Cmp' z' W P) ↔
      Reflects z z' W :=
  ⟨reflects_of_signed z z',fun hr _ => signed_of_reflects z z' hW hr⟩

#print axioms weak_at_edge
#print axioms signed_iff_reflects
end LogicUnity.CrossRepo.CodexRecoverKernel

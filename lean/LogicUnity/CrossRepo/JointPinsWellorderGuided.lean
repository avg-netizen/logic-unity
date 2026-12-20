import LogicUnity.CrossRepo.JointPinsWellorderArc

/-!
# A sequence following actual edges of one countable problem
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
local notation "act" => Bounds.actions A z
variable {R : Bounds.Problem} {x : ℕ → Set.Iio o} {i : ℕ}
local notation "Ref" => Bounds.Problem.Refutation
local notation "Win" => Bounds.Problem.Wins
variable {p q : Set.Iio o} {k : Option ℕ} {l : ℕ}
local notation "allows" => Bounds.Problem.Permits

theorem Pending.out (m : R.Solves (Bounds.tail act) x) (h : Pending z R x i p) :
    ∃ k l q, Pending z R x l q ∧ Arc z R i p k l q := by
  have v : Seed z p (fun a => ∃ c, Win R act i a c) :=
    h.2.mono z (fun _ v => Bounds.Problem.wins
      (fun k => ((A).act_strictMono (D k)).monotone) v)
  obtain ⟨⟨l,_|n⟩,w⟩ := Seed.pick z (fun c a => Win R act i a c) v
  · obtain ⟨_,e,_⟩ := w.witness z
    have a : x l < p := (m.1 _ _ e).trans_le h.1
    by_cases t : ∃ y, x l ≤ y ∧ y < p ∧ Generates z p y
    · obtain ⟨y,u,b,f⟩ := t
      have g : Arc z R i p none l y := ⟨w,b,by simp,fun r => (r f).elim⟩
      exact ⟨_,_,_,g.pending z u,g⟩
    have g : Arc z R i p none l (x l) := ⟨w,a,by simp,fun _ y b f =>
      lt_of_not_ge fun u => t ⟨y,u,b,f⟩⟩
    exact ⟨_,_,_,g.pending z le_rfl,g⟩
  obtain ⟨_,e,_⟩ := w.witness z
  have u : x l ≤ (U) (n+1) p := (m.2 n i l e).trans (((A).act_strictMono (D (n+1))).monotone h.1)
  have g : Arc z R i p (some n) l ((U) (n+1) p) := by
    refine ⟨w,le_rfl,?_,fun r => (r (Generates.shift z p n)).elim⟩
    rintro a t
    rw [Option.some.inj t]
  exact ⟨_,_,_,g.pending z u,g⟩

structure Guided (R : Bounds.Problem) (x : ℕ → O)
    (v : ℕ → ℕ) (y : ℕ → O) (c : ℕ → Option ℕ) : Prop where
  solves : R.Solves (Bounds.tail act) x
  openAt : ∀ n, Pending z R x (v n) (y n)
  follows : ∀ n, Arc z R (v n) (y n) (c n) (v (n+1)) (y (n+1))

theorem Pending.run (m : R.Solves (Bounds.tail act) x) (h : Pending z R x i p) :
    ∃ (v : ℕ → ℕ) (y : ℕ → O) (c : ℕ → Option ℕ),
      v 0 = i ∧ y 0 = p ∧ Guided z R x v y c := by
  let T := {t : ℕ × O // Pending z R x t.1 t.2}
  have w (a : T) : ∃ (k : Option ℕ) (b : T),
      Arc z R a.val.1 a.val.2 k b.val.1 b.val.2 := by
    obtain ⟨s,l,q,u,r⟩ := a.prop.out z m
    exact ⟨s,⟨(l,q),u⟩,r⟩
  choose s f u using w
  let g := fun n => Nat.rec (motive:=fun _ => T) ⟨(i,p),h⟩ (fun _ a => f a) n
  exact ⟨fun n => (g n).val.1,fun n => (g n).val.2,s ∘ g,rfl,rfl,m,
    fun n => (g n).prop,fun n => u (g n)⟩

variable {v : ℕ → ℕ} {y : ℕ → Set.Iio o} {c : ℕ → Option ℕ}

theorem Guided.down (h : Guided z R x v y c) : Descends z (R.rank act ∘ v) y :=
  fun n => (h.follows n).rank z

theorem Failure.guided {a : O} (h : Failure z R i a) :
    ∃ (x : ℕ → O) (v : ℕ → ℕ) (y : ℕ → O) (c : ℕ → Option ℕ),
      v 0 = i ∧ y 0 = (j) a ∧ Guided z R x v y c := by
  obtain ⟨x,m,l⟩ := h.1
  have u : Pending z R x i ((j) a) := by
    refine ⟨l,seed_bound z le_rfl ?_⟩
    intro b t
    apply (Bounds.Problem.refutation_iff
      (fun k => ((A).act_strictMono (D k)).monotone) (feasible z m)).mpr
    rintro ⟨_,w,k⟩
    exact h.2 ⟨_,w,k.trans t⟩
  exact ⟨x,u.run z m⟩


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Pending.out
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Pending.run
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Guided.down
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Failure.guided

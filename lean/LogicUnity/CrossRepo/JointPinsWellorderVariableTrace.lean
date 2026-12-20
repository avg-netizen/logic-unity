import LogicUnity.CrossRepo.JointPinsWellorderDilatorCriterion

/-!
# Varying trace labels of fixed support size

Only the arity is chosen at the seed. This works for any predilator,
including ones with traces too large for countable completeness.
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


open RnDilatorIteratedCollapse (Predilator Dilator Trace normalForm_exists_unique compEmb)
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
variable {σ τ : Type} [LinearOrder σ] [LinearOrder τ]
variable {p q : Set.Iio o}

theorem arity_seed (P : Predilator) (p : O) (f : O → P.obj X) :
    ∃ (n : ℕ) (v : O → Fin n ↪o X) (t : O → P.obj (Fin n)),
      Seed z p (fun a => P.map (v a) (t a) = f a) := by
  classical
  let T := fun (n : ℕ) a =>
    ∃ d : (Fin n ↪o X) × P.obj (Fin n), P.map d.1 d.2 = f a
  have m : Seed z p (fun a => ∃ n, T n a) := by
    apply Terms.SeedAll z
    intro a
    obtain ⟨⟨t,e⟩,u,_⟩ := normalForm_exists_unique P (f a)
    exact ⟨_,⟨e,t.val.2⟩,u⟩
  obtain ⟨n,r⟩ := Seed.pick z T m
  obtain ⟨_,v,_⟩ := r.witness z
  let w (a : O) := if h : T n a then h.choose else v
  refine ⟨n,fun a => (w a).1,fun a => (w a).2,r.mono z ?_⟩
  intro a l
  simp only [w,dif_pos l]
  exact l.choose_spec

theorem Preserves.project (h : Preserves z X) (P : Predilator)
    {f : ℕ → O → P.obj X} {x : ℕ → O} (m : Descends z f x) :
    ∃ (Z : Type) (_ : LinearOrder Z) (_ : WellFoundedLT Z) (_ : Countable Z)
      (g : ℕ → O → P.obj Z), Descends z g x := by
  choose t w u s using fun i => arity_seed z P (x i) (f i)
  obtain ⟨Z,jZ,wZ,cZ,v,b⟩ := h.profiles z x (fun i => Fin (t i)) (fun i a => w i a)
  have l (i) : StrictMono (v i) := by
    obtain ⟨a,_,e⟩ := (b i i).witness z
    exact e.first.strict (w i a).strictMono
  let d := fun i => OrderEmbedding.ofStrictMono (v i) (l i)
  refine ⟨Z,jZ,wZ,cZ,fun i a => P.map (d i) (u i a),?_⟩
  intro i
  apply Pair.reverse z
  have k := Terms.pair_and z (b (i+1) i) (Pair.reverse z (m i))
  refine (((k.first z (s (i+1))).last z (s i)).mono z ?_)
  rintro a c ⟨⟨ea,e,q⟩,ec⟩
  exact (e.dilator (r:=d (i+1)) (s:=d i) P _ _).mp
    (ea.trans_lt (q.trans_eq ec.symm))

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.arity_seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Preserves.project

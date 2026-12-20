import LogicUnity.CrossRepo.JointPinsCardinalLayerBasic

/-!
# Reducing the obstruction to the remaining basic probes

At any level, an earlier obstruction yields a family of basic
branches without a pseudointersection. Shattering by branches of
a fixed sign passes back to the actual probe on the ground order.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Traces.Layer

local notation "D" => Set.Iio (s 1)
variable {n : ℕ} {B : Set (Set Ω)} {H : Set Ω}

theorem finite_bound (M : NormalMeasure Ω) (S : Finset (Set Ω)) (H : Set Ω)
    (h : ∀ T ∈ S, ∃ a, ∀ b ∈ H, a < b → b ∈ T) :
    ∃ a, ∀ b ∈ H, a < b → ∀ T ∈ S, b ∈ T := by
  choose d v using fun i : S => h _ i.property
  obtain ⟨a,t⟩ := M.U.nonempty_of_mem (all_countable (M:=M)
    (fun i => Set.Ioi (d i)) (fun _ => M.tail _))
  exact ⟨a,fun b m l T k => v ⟨T,k⟩ b m (lt_trans (t ⟨T,k⟩) l)⟩

theorem early_basic (h : number M n < Order.cof D) :
    ∃ B ⊆ BasicSet M, #B ≤ number M n ∧ ¬ HasPseudo B := by
  obtain ⟨A,t,b,v⟩ := early h
  choose F u w using fun i : A => refined (t i.property)
  let B := ⋃ i, (F i : Set (Set Ω))
  have m := (large M n).le
  refine ⟨B,Set.iUnion_subset (fun i _ p => u i _ p),?_,?_⟩
  · exact (mk_iUnion_le _).trans
      (mul_le_of_le m b (ciSup_le' fun i => (lt_aleph0_of_finite (F i)).le.trans m))
  rintro ⟨H,g,r⟩
  refine v ⟨H,g,fun T p => ?_⟩
  let i : A := ⟨T,p⟩
  obtain ⟨a,y⟩ := finite_bound M (F i) H (fun S q => r S (Set.mem_iUnion.mpr ⟨i,q⟩))
  exact ⟨a,fun b m l => w i _ (y b m l)⟩

def signs (B : Set (Set Ω)) (i : Probe × Bool) :=
  {T ∈ B | Width.Basic i.1 ∧ Branch i.1 (i.2 = true) T}

theorem sign_class (t : B ⊆ BasicSet M) (T : Set Ω) (m : T ∈ B) :
    ∃ i, T ∈ signs B i := by
  classical
  obtain ⟨_,P,p,d,u⟩ := t m
  exact ⟨(P,decide p),m,d,by simpa using u⟩

def flip (e b : Bool) := if e then b else !b

theorem shatters_basic (M : NormalMeasure Ω) {i : Probe × Bool}
    (u : Shatters (signs B i) H) : Shatters (family Ω i.1) H := by
  intro L l m w r
  obtain ⟨S,⟨_,_,v⟩,e⟩ := u L l m (w.map (flip i.2)) (by simp [r])
  obtain ⟨d,t⟩ := M.U.nonempty_of_mem (all_countable (M:=M)
    (fun a : {a // a ∈ L} => Set.Ioi a.val) (fun _ => M.tail _))
  obtain ⟨x,y,q⟩ := v d
  let T := {b | truth i.1 b x y}
  refine ⟨T,⟨x,y,rfl⟩,?_⟩
  have eq : L.map (bit T) = (L.map (bit S)).map (flip i.2) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b p
    have g : b ∈ S ↔ (i.2 = true ↔ b ∈ T) := q b (t ⟨b,p⟩)
    apply Bool.eq_iff_iff.mpr
    rw [Function.comp_apply,bit_eq]
    have y := (bit_eq S b).trans g
    cases a : i.2 <;> cases f : bit S b <;> simp [a,f,flip] at y ⊢ <;> tauto
  rw [eq,e,List.map_map]
  have f : flip i.2 ∘ flip i.2 = id := by
    funext b
    cases j : i.2 <;> simp [flip]
  rw [f,List.map_id]

theorem deep_of_shatters (h : H ∈ M.U) {i : Probe × Bool} (u : Shatters (signs B i) H) :
    Width.Deep i.1 := by
  obtain ⟨_,⟨_,v,_⟩,_⟩ := u [] (by simp) (by simp) [] rfl
  exact Width.deep M v ⟨H,h,shatters_basic M u⟩

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.early_basic
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.shatters_basic
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.deep_of_shatters

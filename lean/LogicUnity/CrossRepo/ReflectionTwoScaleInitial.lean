import LogicUnity.CrossRepo.ReflectionTwoScaleMinimum

/-! Initial placement at zero and exact signed semantics without a
supplied preceding point. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleInitial

open Ordinal Order LeastFiniteCoords TwoScaleAllocator TwoScaleMinimum TwoScaleCore
open TransfiniteWaveInduction (rho)
abbrev O := Ordinal.{0}

def zeroCoord : Coord := ⟨0,0,0⟩

@[simp] theorem zero_val : ordinal zeroCoord=0 := by simp [zeroCoord,ordinal]

def start : List Block → Pack
  | .flat .free::rest =>
    let p := pack zeroCoord rest
    ⟨zeroCoord::p.pts,p.pairs,p.last⟩
  | plan => pack zeroCoord plan

structure InitialValid (p : Pack) : Prop where
  order : ordered p.pts
  marks : ∀ q∈p.pairs, q.1∈p.pts ∧ q.2∈p.pts ∧ Ends (ordinal q.1) (ordinal q.2)
  safe : ∀ u∈p.pts, ordinal u=0 ∨ 0<u.offset ∨ (∃ v, (u,v)∈p.pairs) ∨ ∃ v, (v,u)∈p.pairs

theorem ordinary_initial (plan : List Block) : InitialValid (pack zeroCoord plan) :=
  ⟨(pack_valid _ _).order,(pack_valid _ _).marks,fun u h => Or.inr (pack_safe _ _ u h)⟩

theorem start_valid (plan : List Block) : InitialValid (start plan) := by
  cases plan with
  | nil => exact ordinary_initial []
  | cons a rest =>
    cases a with
    | long body => exact ordinary_initial (.long body::rest)
    | flat a =>
      cases a with
      | pair n => exact ordinary_initial (.flat (.pair n)::rest)
      | free =>
        have tail := ordinary_initial rest
        refine ⟨List.pairwise_cons.mpr ⟨fun u um => ((pack_valid zeroCoord rest).walls u um).1,tail.order⟩,?_,?_⟩
        · intro q marked
          obtain ⟨a,b,ep⟩ := tail.marks q marked
          exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,ep⟩
        · intro u um
          rcases List.mem_cons.mp um with rfl|h
          · exact Or.inl zero_val
          · exact tail.safe u h

noncomputable def actual {B : Pack} (valid : InitialValid B) :
    LeastSignedSupport.Chart B.pts.length where
  points := fun i => ordinal (B.pts.get i)
  inc i j lt := List.pairwise_iff_getElem.mp valid.order i.val j.val i.prop j.prop lt
  cap _ := (ordinal_bound _).le

theorem actual_kept {B : Pack} (valid : InitialValid B) :
    ∀ a c, (a,c)∈req B → Ends ((actual valid).points a) ((actual valid).points c) := by
  intro a c marked
  exact (valid.marks _ marked).2.2

theorem actual_safe {B : Pack} (valid : InitialValid B) :
    ∀ i, (∃ c, (i,c)∈req B) ∨ (∃ a, (a,i)∈req B) ∨
      (actual valid).points i=0 ∨ ¬ rho∣(actual valid).points i := by
  intro i
  let u := B.pts.get i
  have um : u∈B.pts := List.get_mem ..
  rcases valid.safe u um with zero|off|⟨v,h⟩|⟨v,h⟩
  · exact Or.inr (Or.inr (Or.inl zero))
  · exact Or.inr (Or.inr (Or.inr (positive_offset u off)))
  · obtain ⟨j,eq⟩ := List.mem_iff_get.mp (valid.marks _ h).2.1
    exact Or.inl ⟨j,by change (u,B.pts.get j)∈B.pairs; rw [eq]; exact h⟩
  · obtain ⟨j,eq⟩ := List.mem_iff_get.mp (valid.marks _ h).1
    exact Or.inr (Or.inl ⟨j,by change (B.pts.get j,u)∈B.pairs; rw [eq]; exact h⟩)

theorem start_signed (plan : List Block) (xs : List (Fin (start plan).pts.length)) (l : ℕ) :
    Fact (xs.map (fun i => ordinal ((start plan).pts.get i))) l ↔
      LeastSignedSupport.Forced (req (start plan)) xs l := by
  let valid := start_valid plan
  let C := actual valid
  exact ⟨LeastSignedSupport.no_extra_truth C (actual_kept valid) (actual_safe valid),
    LeastSignedSupport.forced_is_true C (actual_kept valid)⟩

inductive AltStart : List Block → List O → O → Prop
  | nil : AltStart [] [] 0
  | free {plan xs a v} : AltPack a plan xs v → AltStart (.flat .free::plan) (a::xs) v
  | ordinary {n plan xs v} : AltPack 0 (.flat (.pair n)::plan) xs v →
      AltStart (.flat (.pair n)::plan) xs v
  | long {body plan xs v} : AltPack 0 (.long body::plan) xs v →
      AltStart (.long body::plan) xs v

theorem start_le {plan : List Block} {xs : List O} {v : O} (alt : AltStart plan xs v) :
    Pointwise (start plan).pts xs ∧ ordinal (start plan).last ≤ v := by
  cases alt with
  | nil => exact ⟨List.Forall₂.nil,by simp [start,pack,empty]⟩
  | free tail =>
    obtain ⟨rest,last⟩ := pack_le (t:=zeroCoord) (by rw [zero_val]; exact zero_le) tail
    exact ⟨List.Forall₂.cons (zero_val.symm ▸ zero_le) rest,last⟩
  | ordinary alt => exact pack_le zero_val.le alt
  | long alt => exact pack_le zero_val.le alt

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleInitial

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleInitial.start_signed
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleInitial.start_le

import LogicUnity.CrossRepo.DotWitnessGeneralRecordLatest
import Mathlib.Order.WellQuasiOrder

/-! The entire Pareto front of feasible reply vectors, at any
finite arity, eventually stabilizes for a fixed signature. This
uses exact transport, not a choice of minimal coordinate. -/
namespace LogicUnity.CrossRepo.DotWitnessGeneralRecord
open Classical
open RealizeCompletion.Raised (move)

def Feasible {n:ℕ} (s:Signature) (req:Fin n→ℕ) (p:ℕ) (v:Fin n→ℕ):Prop :=
  ∃ x,Slice s p x∧Reply req p x=v

def Ever {n:ℕ} (s:Signature) (req:Fin n→ℕ) (v:Fin n→ℕ):Prop :=
  ∃ p,Bounded s p∧Feasible s req p v

theorem Feasible.mono {s:Signature} {n z p:ℕ} {req:Fin n→ℕ} {v:Fin n→ℕ}
    (a:Feasible s req z v) (bd:Bounded s z) (zp:z≤p) (rb:ReqsBelow s req):
    Feasible s req p v := by
  obtain ⟨x,sl,r⟩:=a
  exact ⟨move z p x,sl.transport bd zp,(sl.reply_transport bd zp rb).trans r⟩

theorem ever_minimal_finite {s:Signature} {n:ℕ} {req:Fin n→ℕ}:
    {v:Fin n→ℕ | Minimal (Ever s req) v}.Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain _)

theorem ever_minimal_below {s:Signature} {n:ℕ} {req:Fin n→ℕ} {v:Fin n→ℕ}
    (e:Ever s req v):∃ u≤v,Minimal (Ever s req) u :=
  exists_minimal_le_of_wellFoundedLT _ v e

noncomputable def firstHeight {n:ℕ} (s:Signature) (req:Fin n→ℕ) (v:Fin n→ℕ):ℕ :=
  if h:Ever s req v then Nat.find h else 0

theorem firstHeight_spec {s:Signature} {n:ℕ} {req:Fin n→ℕ} {v:Fin n→ℕ} (h:Ever s req v):
    Bounded s (firstHeight s req v) ∧ Feasible s req (firstHeight s req v) v := by
  simpa [firstHeight,h] using Nat.find_spec h

theorem all_minimal_at_once {s:Signature} {n b:ℕ} {req:Fin n→ℕ} (bd:Bounded s b)
    (rb:ReqsBelow s req):
    ∃ B≥b,∀ p≥B,∀ v:Fin n→ℕ,
      Minimal (Ever s req) v → Feasible s req p v := by
  let F:=ever_minimal_finite (s:=s) (req:=req)
  let A:=F.toFinset
  let B:=max b (A.sup (firstHeight s req))
  refine ⟨B,le_max_left _ _,?_⟩
  intro p Bp v h
  have vA:v∈A:=F.mem_toFinset.mpr h
  have le:firstHeight s req v≤p:=(Finset.le_sup (f:=firstHeight s req) vA).trans
    ((le_max_right _ _).trans Bp)
  have hs:=firstHeight_spec h.1
  exact hs.2.mono hs.1 le rb

theorem eventual_front_eq {s:Signature} {n b:ℕ} {req:Fin n→ℕ} (bd:Bounded s b)
    (rb:ReqsBelow s req):
    ∃ B≥b,∀ p≥B,{v:Fin n→ℕ | Minimal (Feasible s req p) v}=
      {v:Fin n→ℕ | Minimal (Ever s req) v} := by
  obtain ⟨B,bB,all⟩:=all_minimal_at_once bd rb
  refine ⟨B,bB,?_⟩
  intro p Bp
  have bp:=bd.mono (bB.trans Bp)
  ext v
  constructor
  · intro hv
    have h:Ever s req v:=⟨p,bp,hv.1⟩
    obtain ⟨u,uv,min⟩:=ever_minimal_below h
    have vu:=hv.2 (all p Bp u min) uv
    exact (le_antisymm uv vu) ▸ min
  · intro hv
    exact ⟨all p Bp v hv,fun u uf uv=>hv.2 ⟨p,bp,uf⟩ uv⟩

/-- Eventually, a reply of the original first word is minimal
exactly when it belongs to the one fixed finite global front. -/
theorem eventual_first_test {s:Signature} {n b:ℕ} {req:Fin n→ℕ} (bd:Bounded s b)
    (rb:ReqsBelow s req):
    ∃ B≥b,∀ p≥B,∀ x,First s p x→
      (Minimal (Feasible s req p) (Reply req p x)↔
        Minimal (Ever s req) (Reply req p x)) := by
  obtain ⟨B,bB,eq⟩:=eventual_front_eq bd rb
  exact ⟨B,bB,fun p hp x _=>Set.ext_iff.mp (eq p hp) _⟩

#print axioms all_minimal_at_once
#print axioms eventual_front_eq
#print axioms eventual_first_test
end LogicUnity.CrossRepo.DotWitnessGeneralRecord

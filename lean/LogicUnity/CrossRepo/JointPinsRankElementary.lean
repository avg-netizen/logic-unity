import LogicUnity.CrossRepo.JointPinsRankLaws

/-!
# The strong arrows are precisely the nonidentity elementary embeddings

Interpret every ordinary first-order formula of the membership language
inside the test language, including formulas with bound variables.
In particular the algebra constructed above consists of genuine
elementary self-embeddings.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}


theorem var_only (t : membership.Term I) : ∃ i, t = Term.var i := by
  cases t with
  | var i => exact ⟨i,rfl⟩
  | func f _ => exact Empty.elim f

theorem Form.impossible :
    Form (o:=o) (I:=I) (J:=J) (fun _ _ => False) := by
  have h : Form (o:=o) (I:=I) (J:=J)
      (fun _ _ => ∀ z : Space o, z = z) := by
    apply Form.allObj
    exact Form.eq _ _
  exact h.neg.congr fun _ _ => by simp

theorem Form.boundedFormula {n : ℕ} (φ : membership.BoundedFormula I n)
    {K : Type} (r : I → K) (s : Fin n → K) :
    Form (o:=o) (J:=J) (fun v _ => φ.Realize (v ∘ r) (v ∘ s)) := by
  induction φ generalizing K with
  | falsum => exact Form.impossible
  | equal t u =>
    obtain ⟨i,rfl⟩ := var_only t
    obtain ⟨j,rfl⟩ := var_only u
    cases i <;> cases j <;> exact Form.eq _ _
  | rel e t =>
    cases e with
    | member =>
      obtain ⟨i,u⟩ := var_only (t 0)
      obtain ⟨j,w⟩ := var_only (t 1)
      change Form (o:=o) (J:=J) (fun v _ =>
        objMem ((t 0).realize (Sum.elim (v ∘ r) (v ∘ s)))
          ((t 1).realize (Sum.elim (v ∘ r) (v ∘ s))))
      rw [u,w]
      cases i <;> cases j <;> exact Form.member _ _
  | imp _ _ p q => exact Form.imp (p r s) (q r s)
  | @all n ψ p =>
    simp only [BoundedFormula.realize_all]
    apply Form.allObj
    refine (p (Sum.inl ∘ r) (Fin.snoc (Sum.inl ∘ s) (Sum.inr ()))).congr ?_
    intro v _
    have h : v ∘ Fin.snoc (Sum.inl ∘ s) (Sum.inr ()) =
        Fin.snoc ((v ∘ Sum.inl) ∘ s) (v (Sum.inr ())) := by
      funext i
      cases i using Fin.lastCases <;> simp
    rw [h]
    rfl

theorem Form.firstOrder (φ : membership.Formula I) :
    Form (o:=o) (J:=J) (fun v _ => φ.Realize v) := by
  refine (Form.boundedFormula (o:=o) (J:=J) φ id Fin.elim0).congr ?_
  intro x _
  have d : x ∘ (Fin.elim0 : Fin 0 → I) = (default : Fin 0 → Space o) :=
    Subsingleton.elim ..
  rw [d]
  rfl

def Strong.embedding {f : Space o → Space o} (h : Strong f) : RankEmbedding o where
  toFun := f
  map_formula' _ φ x := (h.form (Form.firstOrder φ) x).symm

open Horizon

variable (ho : IsSuccPrelimit o)

def asEmbedding (a : Self ho) : RankEmbedding o := Strong.embedding a.prop

theorem asEmbedding_moves (a : Self ho) : MovesObject (asEmbedding ho a) := by
  obtain ⟨i,t⟩ := a.val.prop.2
  exact ⟨(horizon ho).point i,t⟩

def allEmbeddings : Self ho ≃ {e : RankEmbedding o // MovesObject e} where
  toFun a := ⟨asEmbedding ho a,asEmbedding_moves ho a⟩
  invFun e := generator ho e.val e.prop
  left_inv _ := rfl
  right_inv _ := rfl


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.boundedFormula
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.firstOrder
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.embedding
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.asEmbedding_moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.allEmbeddings

import LogicUnity.CrossRepo.PointerCoverBases

/-!
# Homeomorphic embedding with an additional local base constructor
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000

open RnRespectingForestWQO

/-- The four operations are sum, multiplication by a power of ω, a moving section
and local passage to the large diagonal. The fourth leaf is spare. -/
inductive Four where
  | atom (p : Fin 4)
  | branch (j : Fin 4) (x y z : Four)
  deriving DecidableEq, Repr

namespace Four
variable {s t u a b c x y z : Four} {i : Fin 4}

def tree : Four → GTree 4 (Fin 4)
  | .atom p => .leaf p
  | .branch i x y z => .node i [tree x,tree y,tree z]

inductive Emb : Four → Four → Prop
  | atom (p : Fin 4) : Emb (.atom p) (.atom p)
  | match3 {i : Fin 4} {x y z a b c : Four} : Emb x a → Emb y b → Emb z c → Emb (.branch i x y z) (.branch i a b c)
  | one {i : Fin 4} {s a b c : Four} : Emb s a → Emb s (.branch i a b c)
  | two {i : Fin 4} {s a b c : Four} : Emb s b → Emb s (.branch i a b c)
  | three {i : Fin 4} {s a b c : Four} : Emb s c → Emb s (.branch i a b c)

theorem Emb.refl (s : Four) : Emb s s := by
  induction s with
  | atom p => exact .atom p
  | branch _ _ _ _ h k l => exact .match3 h k l

theorem Emb.trans (h : Emb s t) (k : Emb t u) : Emb s u := by
  induction k generalizing s with
  | atom p => exact h
  | match3 _ _ _ p q r =>
    cases h with
    | match3 e f g => exact .match3 (p e) (q f) (r g)
    | one e => exact .one (p e)
    | two e => exact .two (q e)
    | three e => exact .three (r e)
  | one _ p => exact .one (p h)
  | two _ p => exact .two (p h)
  | three _ p => exact .three (p h)

private theorem triple {A : Type*} {r : A → A → Prop} {a b c d e f : A}
    (h : List.SublistForall₂ r [a,b,c] [d,e,f]) : r a d ∧ r b e ∧ r c f := by
  cases h with
  | cons x u =>
    cases u with
    | cons y v =>
      cases v with
      | cons z _ => exact ⟨x,y,z⟩
      | cons_right p => cases p
    | cons_right v => cases v <;> rename_i r <;> cases r
  | cons_right u =>
    cases u with
    | cons _ v => cases v <;> rename_i r <;> cases r
    | cons_right v => cases v <;> rename_i r <;> cases r

theorem Emb.of_gap (e : GEmb Eq s.tree t.tree) : Emb s t := by
  induction t generalizing s with
  | atom p =>
    cases s <;> cases e
    subst_vars
    exact .atom _
  | branch i x y z p q r =>
    have dive (s : Four) {d} (h : d ∈ [x.tree,y.tree,z.tree]) (k : GEmb Eq s.tree d) :
        Emb s (.branch i x y z) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact .one (p k)
      · exact .two (q k)
      · exact .three (r k)
    cases s with
    | atom a => cases e with | diveLeaf m h => exact dive (.atom a) m h
    | branch j a b c =>
      cases e with
      | diveNode _ m h => exact dive (.branch j a b c) m h
      | matchNode h =>
        have ⟨f,g,k⟩ := triple h
        exact .match3 (p f) (q g) (r k)

theorem wqo : WellQuasiOrdered Emb := by
  intro f
  obtain ⟨i,j,h,t⟩ := gTree_wqo 4 (Finite.wellQuasiOrdered (@Eq (Fin 4))) (fun _ => rfl)
    (fun _ _ _ => Eq.trans) (fun i => (f i).tree)
  exact ⟨i,j,h,Emb.of_gap t⟩

def check : Four → Four → Bool
  | .atom p,.atom q => p == q
  | .branch ..,.atom _ => false
  | s,.branch i a b c =>
    check s a || check s b || check s c ||
      match s with
      | .atom _ => false
      | .branch j x y z => j == i && check x a && check y b && check z c

theorem check_iff : check s t = true ↔ Emb s t := by
  induction t generalizing s with
  | atom a =>
    cases s <;> simp only [check,beq_iff_eq]
    · exact ⟨by rintro rfl;exact .atom _,by intro h;cases h;rfl⟩
    · exact ⟨by simp,by intro h;cases h⟩
  | branch i a b c p q r =>
    cases s with
    | atom v =>
      simp only [check,Bool.or_eq_true,p,q,r,Bool.false_eq_true,or_false]
      constructor
      · rintro ((e|e)|e)
        exacts [.one e,.two e,.three e]
      intro h;cases h <;> tauto
    | branch j x y z =>
      simp only [check,Bool.or_eq_true,p,q,r,Bool.and_eq_true,beq_iff_eq]
      constructor
      · rintro (((e|e)|e)|⟨⟨⟨rfl,e⟩,f⟩,g⟩)
        exacts [.one e,.two e,.three e,.match3 e f g]
      intro h;cases h <;> tauto

end Four

#print axioms Four.Emb.trans
#print axioms Four.wqo
#print axioms Four.check_iff

end
end LogicUnity.CrossRepo.PointerCover.Stack

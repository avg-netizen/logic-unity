import LogicUnity.CrossRepo.PointerCoverActions
import LogicUnity.CrossRepo.RnRespectingForestWQO

/-!
# Binary Kruskal closure for pointer words

The nodes are actual word operations. Leaves can carry an arbitrary
well-quasi-ordered family whose comparison preserves the literal
raw ranks. Homeomorphic embedding forgets neither which operation is
matched nor the order of its operands. The gap condition is only
used as a sufficient subrelation in the WQO proof.
-/

namespace LogicUnity.CrossRepo.PointerCover

open RnRespectingForestWQO RawPointerWords

universe u
variable {Q : Type u} {R : Q → Q → Prop}

/-- Node 0 is juxtaposition, node 1 is attachment. -/
inductive Term (Q : Type u) where
  | atom (q : Q)
  | pair (l : Fin 2) (x y : Term Q)
  deriving DecidableEq

namespace Term

variable {s t u v x y : Term Q} {l m : Fin 2}

def tree : Term Q → GTree 2 Q
  | .atom q => .leaf q
  | .pair l x y => .node l [tree x,tree y]

inductive Emb (R : Q → Q → Prop) : Term Q → Term Q → Prop
  | atom {q r : Q} : R q r → Emb R (.atom q) (.atom r)
  | pair {l : Fin 2} {x y u v : Term Q} : Emb R x u → Emb R y v → Emb R (.pair l x y) (.pair l u v)
  | left {l : Fin 2} {s u v : Term Q} : Emb R s u → Emb R s (.pair l u v)
  | right {l : Fin 2} {s u v : Term Q} : Emb R s v → Emb R s (.pair l u v)

theorem Emb.refl (r : ∀ q, R q q) : ∀ x, Emb R x x
  | .atom _ => .atom (r _)
  | .pair _ x y => .pair (refl r x) (refl r y)

theorem Emb.trans (tr : ∀ a b c, R a b → R b c → R a c)
    (h : Emb R s t) (e : Emb R t u) : Emb R s u := by
  induction e generalizing s with
  | atom k =>
    cases h with
    | atom p => exact .atom (tr _ _ _ p k)
  | pair _ _ ih jh =>
    cases h with
    | pair p q => exact .pair (ih p) (jh q)
    | left p => exact .left (ih p)
    | right q => exact .right (jh q)
  | left _ ih => exact .left (ih h)
  | right _ ih => exact .right (ih h)

private theorem two {A : Type*} {r : A → A → Prop} {a b c d : A}
    (h : List.SublistForall₂ r [a,b] [c,d]) : r a c ∧ r b d := by
  cases h with
  | cons h e =>
    cases e with
    | cons k _ => exact ⟨h,k⟩
    | cons_right p => cases p
  | cons_right h =>
    cases h with
    | cons _ p => cases p
    | cons_right p => cases p

theorem Emb.of_gap (e : GEmb R s.tree t.tree) : Emb R s t := by
  induction t generalizing s with
  | atom r =>
    cases s <;> cases e
    exact .atom (by assumption)
  | pair l x y ih jh =>
    have dive (s : Term Q) {c} (e : c ∈ [x.tree,y.tree]) (k : GEmb R s.tree c) :
        Emb R s (.pair l x y) := by
      rcases List.mem_cons.mp e with rfl|h
      · exact .left (ih k)
      rw [List.mem_singleton] at h
      subst c
      exact .right (jh k)
    cases s with
    | atom r =>
      cases e with
      | diveLeaf m p => exact dive (.atom r) m p
    | pair l' u v =>
      cases e with
      | diveNode _ m p => exact dive (.pair l' u v) m p
      | matchNode q =>
        have ⟨a,b⟩ := two q
        exact .pair (ih a) (jh b)

theorem emb_wqo (w : WellQuasiOrdered R) (r : ∀ q, R q q)
    (tr : ∀ a b c, R a b → R b c → R a c) : WellQuasiOrdered (Emb R) := by
  intro x
  obtain ⟨i,j,l,h⟩ := gTree_wqo 2 w r tr (fun n => (x n).tree)
  exact ⟨i,j,l,Emb.of_gap h⟩

/-- Structural test of homeomorphic embedding. -/
def test (b : Q → Q → Bool) : Term Q → Term Q → Bool
  | .atom a,.atom c => b a c
  | .pair ..,.atom _ => false
  | s,.pair j u v =>
    test b s u || test b s v ||
      match s with
      | .atom _ => false
      | .pair i x y => (i == j && test b x u && test b y v)

theorem test_iff {b : Q → Q → Bool} (ok : ∀ a c, b a c = true ↔ R a c) :
    test b s t = true ↔ Emb R s t := by
  induction t generalizing s with
  | atom c =>
    cases s <;> simp only [test,ok]
    · exact ⟨Emb.atom,by intro h;cases h;assumption⟩
    · exact ⟨by simp,by intro h;cases h⟩
  | pair j u v ih jh =>
    cases s with
    | atom a =>
      simp only [test,Bool.or_eq_true,ih,jh,Bool.false_eq_true,or_false]
      refine ⟨fun h => h.elim Emb.left Emb.right,?_⟩
      intro h
      cases h with
      | left e => exact .inl e
      | right e => exact .inr e
    | pair i x y =>
      simp only [test,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ih,jh]
      constructor
      · rintro ((p|p)|⟨⟨rfl,p⟩,q⟩)
        · exact .left p
        · exact .right p
        · exact .pair p q
      intro h
      cases h with
      | pair p q => exact .inr ⟨⟨rfl,p⟩,q⟩
      | left p => exact .inl (.inl p)
      | right p => exact .inl (.inr p)

instance [DecidableRel R] : DecidableRel (Emb R) :=
  fun s t => decidable_of_iff (test (fun a c => decide (R a c)) s t = true)
    (test_iff (fun _ _ => decide_eq_true_iff))

end Term

end LogicUnity.CrossRepo.PointerCover

#print axioms LogicUnity.CrossRepo.PointerCover.Term.Emb.of_gap
#print axioms LogicUnity.CrossRepo.PointerCover.Term.emb_wqo
#print axioms LogicUnity.CrossRepo.PointerCover.Term.test_iff

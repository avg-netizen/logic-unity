import LogicUnity.CrossRepo.DotJointPinsLeastShift
import Mathlib.SetTheory.Ordinal.Arithmetic
set_option linter.unnecessarySimpa false

/-! Normalize both exclusive answers of the A-R1501 three-row law. Signed
non-occurrence is recovered from the least-start theorem, not assumed preserved
by a positive response. -/
namespace LogicUnity.CrossRepo.DotJointPinsSigned
open DotJointPinsLeastShift Ordinal Order
open scoped Ordinal
abbrev O := Ordinal.{0}

structure Seed (z w a s b t d : O) : Prop where
  zw : z<w
  wa : w<a
  sb : s<b
  td : t<d
  main : Row a b d
  upper : Row z b t
  lower : Row w a s

structure Left (z w a s b t d : O) : Prop extends Seed z w a s b t d where
  positive : Row z a s
  negative : ¬ Row w b t

structure Right (z w a s b t d : O) : Prop extends Seed z w a s b t d where
  negative : ¬ Row z a s
  positive : Row w b t

theorem add_one_le_of_lt' {a b : O} (h : a<b) : a+1≤b := by
  rw [←succ_eq_add_one]; exact succ_le_of_lt h

private theorem next (a : O) : a ⋖ a+1 := by
  refine ⟨lt_add_one _,fun b ab ba => ?_⟩
  exact (not_lt_of_ge (add_one_le_of_lt' ab)) ba

private theorem lt2 (a : O) : a+1<a+2 := by
  simpa [add_assoc, ← Nat.cast_add] using (lt_add_one (a+1))

private theorem lt3 (a : O) : a+2<a+3 := by
  convert lt_add_one (a+2) using 1
  rw [add_assoc]; congr 1

private theorem add2_le {a b : O} (ab : a+1<b) : a+2≤b := by
  convert add_one_le_of_lt' ab using 1
  rw [add_assoc]; congr 1; exact one_add_one_eq_two.symm

private theorem add3_le {a b : O} (ab : a+2<b) : a+3≤b := by
  convert add_one_le_of_lt' ab using 1
  rw [add_assoc]; congr 1

private theorem roof_down {a b t : O} (h : Row a b t) : Row a b (b+1) :=
  h.clip (lt_add_one _) (add_one_le_of_lt' h.right)

private theorem minimal {P : O→Prop} (h : ∃ x,P x) :
    ∃ y,P y ∧ ∀ x,P x→y≤x := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy,m⟩ := wellFounded_lt.has_min {x | P x} ⟨x,hx⟩
  exact ⟨y,hy,fun x hx => not_lt.mp (m x hx)⟩

private theorem no_wide_of_min {x a b t : O} {P : Finset O}
    (first : Row x a (a+1)) (need : ∀ p∈P,p<x)
    (min : ∀ u, (∀ p∈P,p<u) → Row u a (a+1) → x≤u) (w : b+1<t) :
    ¬ Row x b t := by
  intro row
  obtain ⟨v,pr,l,r⟩ := earlier_narrow_start (P:=P) (next a) first row (lt_add_one b) w need
  exact (not_lt_of_ge (min v pr r)) l

/-- Right's two signed tests reduce to the earliest two roof widths at the
same lower pin. Left and Right both require their negative assertion to
survive; neither is an unsigned clip. -/
theorem first_at_lower {z a b t d : O} (main : Row a b d) (zt : Row z b t)
    (za : z<a) (td : t<d) : Row z a (a+1) := by
  classical
  let F : Finset O := {z,b,t}
  have hz : z∈F := by simp [F]
  have hb : b∈F := by simp [F]
  have ht : t∈F := by simp [F]
  obtain ⟨f,r⟩ := main.respond (S:=F) (by
    intro p hp
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    exacts [za.trans (main.left.trans main.right),main.right,td])
  have q := zt.image r hz hb ht
  have fb : f b=a := by simpa using r.pin 0 (by decide) (by simpa using hb)
  rw [r.fix z hz (by simpa using za),fb] at q
  simpa using roof_down q

structure RightCore (a b : O) : Prop where
  gap : a+2<b
  lower2 : ∃ w, Row w a (a+2)
  main2 : Row a b (b+2)

structure LeftCore (z a b : O) : Prop where
  za : z<a
  gap : a+1<b
  lower1 : ∃ w, z<w ∧ Row w a (a+1)
  upper2 : Row z b (b+2)
  main3 : Row a b (b+3)

theorem Left.core {z w a s b t d : O} (h : Left z w a s b t d) : LeftCore z a b := by
  have t2 : b+1<t := by
    by_contra! l
    have eq := le_antisymm l (add_one_le_of_lt' h.upper.right)
    have r := (roof_down h.lower).next_trans (next a) (next b) (roof_down h.main)
    exact h.negative (eq ▸ r)
  exact ⟨h.zw.trans h.wa,(add_one_le_of_lt' h.lower.right).trans_lt h.sb,
    ⟨w,h.zw,roof_down h.lower⟩,h.upper.clip ((lt_add_one b).trans (lt2 b)) (add2_le t2),
    h.main.clip ((lt_add_one b).trans ((lt2 b).trans (lt3 b))) (add3_le ((add2_le t2).trans_lt h.td))⟩

theorem Right.core {z w a s b t d : O} (h : Right z w a s b t d) : RightCore a b := by
  have r := first_at_lower h.main h.upper (h.zw.trans h.wa) h.td
  have s2 : a+1<s := by
    by_contra! l
    exact h.negative (r.clip h.lower.right l)
  exact ⟨(add2_le s2).trans_lt h.sb,⟨w,h.lower.clip ((lt_add_one a).trans (lt2 a)) (add2_le s2)⟩,
    h.main.clip ((lt_add_one b).trans (lt2 b)) (add2_le ((add_one_le_of_lt' h.upper.right).trans_lt h.td))⟩

/-- For fixed z,a,b the left answer has a least remaining start and roofs.
Every competing full left copy with the same three pins dominates them. -/
theorem LeftCore.least (h : LeftCore z a b) :
    ∃ w, Left z w a (a+1) b (b+2) (b+3) ∧
      ∀ {w' s t d}, Left z w' a s b t d → w≤w' ∧ a+1≤s ∧ b+2≤t ∧ b+3≤d := by
  obtain ⟨w,⟨zw,l⟩,min⟩ := minimal h.lower1
  have neg := no_wide_of_min (P:={z}) l (by simpa using zw)
    (fun u hu ru => min u ⟨hu _ (Finset.mem_singleton_self _),ru⟩) (lt2 b)
  have pos := first_at_lower h.main3 h.upper2 h.za (lt3 b)
  refine ⟨w,⟨⟨zw,l.left,h.gap,lt3 b,h.main3,h.upper2,l⟩,pos,neg⟩,?_⟩
  intro w' s t d r
  have t2 : b+1<t := by
    by_contra! l
    have eq := le_antisymm l (add_one_le_of_lt' r.upper.right)
    exact r.negative (eq ▸ (Row.next_trans (next a) (next b) (roof_down r.lower) (roof_down r.main)))
  exact ⟨min _ ⟨r.zw,roof_down r.lower⟩,add_one_le_of_lt' r.lower.right,
    add2_le t2,add3_le ((add2_le t2).trans_lt r.td)⟩

/-- For fixed a,b the right answer has a least pair of starts and least roofs.
The smaller start is the first one-roof start; the larger the first two-roof start. -/
theorem RightCore.least (h : RightCore a b) :
    ∃ z w, Right z w a (a+2) b (b+1) (b+2) ∧
      ∀ {z' w' s b' t d}, Right z' w' a s b' t d →
        z≤z' ∧ w≤w' ∧ a+2≤s ∧ b'+1≤t ∧ b'+2≤d := by
  obtain ⟨w,l,minW⟩ := minimal h.lower2
  obtain ⟨z,r,minZ⟩ := minimal (P := fun z => Row z a (a+1)) ⟨w,roof_down l⟩
  have neg : ¬ Row z a (a+2) :=
    no_wide_of_min (P:=∅) r (by simp) (fun u _ e => minZ u e) (lt2 a)
  have zw : z<w := lt_of_le_of_ne (minZ _ (roof_down l)) (fun eq => neg (eq.symm ▸ l))
  have row1 := roof_down h.main2
  have rz := Row.next_trans (next a) (next b) r row1
  have rw := Row.next_trans (next a) (next b) (roof_down l) row1
  refine ⟨z,w,⟨⟨zw,l.left,h.gap,lt2 b,h.main2,rz,l⟩,neg,rw⟩,?_⟩
  intro z' w' s b' t d p
  have lower := first_at_lower p.main p.upper (p.zw.trans p.wa) p.td
  have ss : a+1<s := by
    by_contra! l
    exact p.negative (lower.clip p.lower.right l)
  exact ⟨minZ _ lower,minW _ (p.lower.clip ((lt_add_one a).trans (lt2 a)) (add2_le ss)),
    add2_le ss,add_one_le_of_lt' p.upper.right,add2_le ((add_one_le_of_lt' p.upper.right).trans_lt p.td)⟩

#print axioms Left.core
#print axioms LeftCore.least
#print axioms Right.core
#print axioms RightCore.least
end LogicUnity.CrossRepo.DotJointPinsSigned


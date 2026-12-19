import LogicUnity.CrossRepo.RealizeDirectCuts

/-!
# The congruence chain of a direct limit

Every upper set of critical levels occurs as the labels identified with
the unit. This gives an order isomorphism, for arbitrary congruences of
application. They all respect composition as well.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

namespace Series
variable (C : Series)


def Congruent (r : Setoid C.Space) :=
  ∀ ⦃a b c d⦄, r a b → r c d → r (C.applyAt a c) (C.applyAt b d)

abbrev Cong := {r : Setoid C.Space // C.Congruent r}
abbrev Upper := {s : Set C.Levels // IsUpperSet s}

def collapsed (r : C.Cong) : C.Upper := by
  refine ⟨{k | r.val (C.label k) C.unit},?_⟩
  intro k l h e
  have g := r.property e (r.val.refl (C.label l))
  rw [(C.compare_labels k l).mpr h,unit_left] at g
  exact r.val.symm g

def relate (s : Set C.Levels) (p q : C.Space) :=
  p = q ∨ ∃ k ∈ s, C.cut k p = C.cut k q

theorem relate_trans {s : Set C.Levels} {p q u : C.Space}
    (a : C.relate s p q) (b : C.relate s q u) : C.relate s p u := by
  rcases a with rfl|⟨k,h,e⟩
  · exact b
  rcases b with rfl|⟨l,g,d⟩
  · exact .inr ⟨_,h,e⟩
  rcases le_total k l with f|f
  · exact .inr ⟨_,h,e.trans (earlier_cut f d)⟩
  · exact .inr ⟨_,g,(earlier_cut f e).trans d⟩

theorem relate_op {s : Set C.Levels} {op : C.Space → C.Space → C.Space}
    (h : ∀ k p q, C.cut k (op p q) = op (C.cut k p) (C.cut k q))
    {a b c d} (x : C.relate s a b) (y : C.relate s c d) :
    C.relate s (op a c) (op b d) := by
  apply C.relate_trans (q:=op b c)
  · rcases x with rfl|⟨k,l,e⟩
    · exact .inl rfl
    exact .inr ⟨_,l,by rw [h,h,e]⟩
  · rcases y with rfl|⟨k,l,e⟩
    · exact .inl rfl
    exact .inr ⟨_,l,by rw [h,h,e]⟩

def relation (s : C.Upper) : C.Cong := by
  refine ⟨⟨C.relate s.val,?_,?_,?_⟩,fun _ _ _ _ x y => C.relate_op C.cut_app x y⟩
  · exact fun _ => .inl rfl
  · rintro a b (rfl|⟨k,h,e⟩)
    · exact .inl rfl
    exact .inr ⟨_,h,e.symm⟩
  · exact C.relate_trans

theorem relation_collapsed (r : C.Cong) : C.relation (C.collapsed r) = r := by
  have l : Lawful (Quotient.mk r.val) :=
    fun _ _ _ _ a b => Quotient.sound (r.property (Quotient.exact a) (Quotient.exact b))
  apply Subtype.ext
  apply Setoid.ext
  intro a b
  change (a = b ∨ ∃ k, r.val (C.label k) C.unit ∧ C.cut k a = C.cut k b) ↔ r.val a b
  simpa only [Quotient.eq] using (l.fiber (p:=a) (q:=b)).symm

theorem collapsed_relation (s : C.Upper) : C.collapsed (C.relation s) = s := by
  apply Subtype.ext
  apply Set.ext
  intro k
  change C.relate s.val (C.label k) C.unit ↔ k ∈ s.val
  constructor
  · rintro (a|⟨l,b,e⟩)
    · exact (C.distinct _ a).elim
    rw [cut_unit] at e
    exact s.property ((C.compare_labels l k).mp e) b
  · exact fun h => .inr ⟨k,h,((C.compare_labels k k).mpr le_rfl).trans (C.cut_unit k).symm⟩

theorem relation_mono : Monotone C.relation := by
  intro s t h p q e
  rcases e with rfl|⟨k,a,b⟩
  · exact .inl rfl
  exact .inr ⟨k,h a,b⟩

def classification : C.Cong ≃o C.Upper where
  toFun := C.collapsed
  invFun := C.relation
  left_inv := C.relation_collapsed
  right_inv := C.collapsed_relation
  map_rel_iff' := by
    intro r t
    refine ⟨fun e => ?_,fun e _ a => e a⟩
    change C.collapsed r ≤ C.collapsed t at e
    simpa only [relation_collapsed] using C.relation_mono e

theorem respects_product (r : C.Cong) {a b c d} (x : r.val a b) (y : r.val c d) :
    r.val (C.product a c) (C.product b d) := by
  rw [←C.relation_collapsed r] at x y ⊢
  exact C.relate_op C.cut_product x y

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.classification
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.respects_product

import LogicUnity.CrossRepo.RealizeLaverLists

/-!
# Adding composition while retaining all original elements and points

The carrier is the nonempty lists modulo the adjacent moves. We prove
all four Laver laws and the action, critical-point and order axioms.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLists
open LogicUnity.TrackA AppRibbonCopy

variable {α : Type*} [LinearOrder α]

def First (f : α → α) (κ : α) : Prop := (∀ δ < κ, f δ = δ) ∧ κ < f κ

theorem First.unique {f : α → α} {κ μ : α} (h : First f κ) (g : First f μ) : κ = μ := by
  rcases lt_trichotomy κ μ with l|e|l
  · exact (h.2.ne (g.1 _ l).symm).elim
  · exact e
  · exact (g.2.ne (h.1 _ l).symm).elim

variable [WellFoundedLT α]

theorem First.compose {f g : α → α} {κ μ : α} (h : First f κ) (k : First g μ)
    (mf : StrictMono f) (mg : StrictMono g) : First (f ∘ g) (min κ μ) := by
  constructor
  · intro d l
    rw [Function.comp_apply,k.1 _ (lt_min_iff.mp l).2,h.1 _ (lt_min_iff.mp l).1]
  · rw [Function.comp_apply]
    rcases le_total κ μ with l|l
    · rw [min_eq_left l]
      exact h.2.trans_le (mf.monotone mg.le_apply)
    · rw [min_eq_right l]
      exact k.2.trans_le mf.le_apply

variable (E : EmbeddingAlgebra α)

theorem atom_first (x : E.A) : First (run E [x]) (E.crit x) := ⟨E.crit_fix x,E.crit_lt x⟩

theorem first_exists (ys : List E.A) (ne : ys ≠ []) :
    ∃ κ, First (run E ys) κ ∧ ∀ xs, First (run E (prod E xs ys)) (run E xs κ) := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    by_cases n : ys = []
    · subst ys
      refine ⟨_,atom_first E y,fun xs => ?_⟩
      rw [← push_crit]
      exact atom_first E _
    obtain ⟨κ,h,p⟩ := ih n
    refine ⟨_,(atom_first E y).compose h (run_mono E _) (run_mono E _),fun xs => ?_⟩
    rw [(run_mono E xs).monotone.map_min,← push_crit]
    exact (atom_first E _).compose (p xs) (run_mono E _) (run_mono E _)

abbrev Seq := { xs : List E.A // xs ≠ [] }

def link : Setoid (Seq E) where
  r xs ys := Eqv E xs.val ys.val
  iseqv := ⟨fun _ => .refl _,fun e => e.symm,fun e f => e.trans f⟩

def Extension := Quotient (link E)

def wrap (xs : List E.A) (h : xs ≠ []) : Extension E := Quotient.mk (link E) ⟨xs,h⟩

def single (a : E.A) : Extension E := wrap E [a] (by simp)

theorem single_inj : Function.Injective (single E) := by
  intro a b e
  have t : Eqv E [a] [b] := @Quotient.exact _ (link E) ⟨[a],by simp⟩ ⟨[b],by simp⟩ e
  exact (List.cons.inj (t.short le_rfl)).1

def applySeq (xs ys : Seq E) : Seq E :=
  ⟨prod E xs.val ys.val,by simp [prod,ys.prop]⟩

def concat (xs ys : Seq E) : Seq E :=
  ⟨xs.val ++ ys.val,by simp [xs.prop]⟩

def dot (a b : Extension E) : Extension E :=
  Quotient.map₂ (sa:=link E) (sb:=link E) (sc:=link E) (applySeq E) (fun _ _ h _ _ k => Eqv.product h k) a b

def comp (a b : Extension E) : Extension E :=
  Quotient.map₂ (sa:=link E) (sb:=link E) (sc:=link E) (concat E) (fun _ _ h _ _ k => Eqv.append h k) a b

def act (a : Extension E) (δ : α) : α :=
  @Quotient.lift _ _ (link E) (fun xs : Seq E => run E xs.val δ)
    (fun _ _ h => congrFun (Eqv.action h) δ) a

theorem has_first (a : Extension E) :
    ∃ κ, First (act E a) κ ∧ ∀ b, First (act E (dot E b a)) (act E b κ) := by
  refine Quotient.inductionOn a ?_
  intro ys
  obtain ⟨κ,h,p⟩ := first_exists E ys.val ys.prop
  refine ⟨κ,h,fun b => ?_⟩
  exact Quotient.inductionOn b (fun xs => p xs.val)

noncomputable def crit (a : Extension E) := (has_first E a).choose

theorem first (a : Extension E) : First (act E a) (crit E a) := (has_first E a).choose_spec.1

theorem act_mono (a : Extension E) : StrictMono (act E a) :=
  Quotient.inductionOn a (fun xs => run_mono E xs.val)

theorem act_comp (a b : Extension E) (δ : α) :
    act E (comp E a b) δ = act E a (act E b δ) :=
  Quotient.inductionOn₂ a b (fun xs ys => run_append E xs.val ys.val _)

theorem crit_comp (a b : Extension E) :
    crit E (comp E a b) = min (crit E a) (crit E b) := by
  apply (first E _).unique
  rw [show act E (comp E a b) = act E a ∘ act E b from funext (act_comp E a b)]
  exact (first E a).compose (first E b) (act_mono E a) (act_mono E b)

theorem equal {xs ys : Seq E} (h : xs.val = ys.val) :
    Quotient.mk (link E) xs = Quotient.mk (link E) ys := congrArg _ (Subtype.ext h)

theorem dot_ld (a b c : Extension E) : dot E a (dot E b c) = dot E (dot E a b) (dot E a c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro xs ys zs
  exact equal E (xs:=applySeq E xs (applySeq E ys zs))
    (ys:=applySeq E (applySeq E xs ys) (applySeq E xs zs)) (ld E _ _ _)

noncomputable def envelope : EmbeddingAlgebra α where
  A := Extension E
  app := dot E
  act := act E
  crit := crit E
  ld := dot_ld E
  act_strictMono := act_mono E
  crit_lt := fun a => (first E a).2
  crit_fix := fun a => (first E a).1
  crit_app := fun a b => (first E _).unique ((has_first E b).choose_spec.2 a)
  act_app := fun a b δ => Quotient.inductionOn₂ a b (fun xs ys => run_prod E xs.val ys.val δ)

def composition : ComposeLaws (envelope E) where
  comp := comp E
  act_comp := act_comp E
  crit_comp := crit_comp E

theorem single_dot (a b : E.A) :
    (envelope E).app (single E a) (single E b) = single E (E.app a b) := rfl

theorem single_act (a : E.A) (δ : α) : (envelope E).act (single E a) δ = E.act a δ := rfl

theorem single_crit (a : E.A) : (envelope E).crit (single E a) = E.crit a :=
  (first E (single E a)).unique (atom_first E a)

structure Laver (C : ComposeLaws E) : Prop where
  assoc : ∀ a b c, C.comp (C.comp a b) c = C.comp a (C.comp b c)
  left : ∀ a b c, E.app (C.comp a b) c = E.app a (E.app b c)
  right : ∀ a b c, E.app a (C.comp b c) = C.comp (E.app a b) (E.app a c)
  braid : ∀ a b, C.comp a b = C.comp (E.app a b) a

theorem laver : Laver (envelope E) (composition E) where
  assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c ?_
    intro xs ys zs
    exact equal E (xs:=concat E (concat E xs ys) zs) (ys:=concat E xs (concat E ys zs))
      (List.append_assoc _ _ _)
  left := by
    intro a b c
    refine Quotient.inductionOn₃ a b c ?_
    intro xs ys zs
    exact equal E (xs:=applySeq E (concat E xs ys) zs) (ys:=applySeq E xs (applySeq E ys zs))
      (assoc_left E _ _ _)
  right := by
    intro a b c
    refine Quotient.inductionOn₃ a b c ?_
    intro xs ys zs
    exact equal E (xs:=applySeq E xs (concat E ys zs))
      (ys:=concat E (applySeq E xs ys) (applySeq E xs zs)) List.map_append
  braid := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro xs ys
    exact @Quotient.sound _ (link E) (concat E xs ys) (concat E (applySeq E xs ys) xs)
      (square E _ _)

end LogicUnity.CrossRepo.RealizeLaverLists

#print axioms LogicUnity.CrossRepo.RealizeLaverLists.single_inj
#print axioms LogicUnity.CrossRepo.RealizeLaverLists.envelope
#print axioms LogicUnity.CrossRepo.RealizeLaverLists.single_crit
#print axioms LogicUnity.CrossRepo.RealizeLaverLists.laver

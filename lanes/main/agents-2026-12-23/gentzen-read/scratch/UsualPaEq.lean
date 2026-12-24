import UsualPa
/-! Test of the reference `UsualPa`: equality is a congruence for + and ·, derived from 13–21 only. Hence no axiom of equality is missing. -/
namespace UsualPa
open FirstOrder FirstOrder.Language

/-- A term with a place for x, and a term without. -/
abbrev Tm1 := LA.Term (ℕ ⊕ Fin 1)
def lift (t : LA.Term ℕ) : Tm1 := t.relabel Sum.inl
def X : Tm1 := .var (.inr 0)
/-- u in the place. -/
def sb (u : LA.Term ℕ) (t : Tm1) : LA.Term ℕ := t.subst (Sum.elim Term.var fun _ => u)
@[simp] theorem sb_lift (u t : LA.Term ℕ) : sb u (lift t) = t := by
  induction t with
  | var => rfl
  | func f ts ih => simp only [sb, lift, Term.relabel, Term.subst] at ih ⊢; congr 1; funext i; exact ih i
@[simp] theorem sb_X (u : LA.Term ℕ) : sb u X = u := rfl
@[simp] theorem sb_S (u : LA.Term ℕ) (t : Tm1) : sb u (S t) = S (sb u t) := by
  simp only [sb, S, Functions.apply₁, Term.subst]; congr 1; funext i; fin_cases i; rfl
@[simp] theorem sb_plus (u : LA.Term ℕ) (s t : Tm1) : sb u (plus s t) = plus (sb u s) (sb u t) := by
  simp only [sb, plus, Functions.apply₂, Term.subst]; congr 1; funext i; fin_cases i <;> rfl
@[simp] theorem sb_times (u : LA.Term ℕ) (s t : Tm1) : sb u (times s t) = times (sb u s) (sb u t) := by
  simp only [sb, times, Functions.apply₂, Term.subst]; congr 1; funext i; fin_cases i <;> rfl
@[simp] theorem sb_O (u : LA.Term ℕ) : sb u O = O := by
  simp only [sb, O, Constants.term, Term.subst]; congr 1; funext i; exact i.elim0

theorem inst_eq (s t : Tm1) (u : LA.Term ℕ) : inst (s.bdEqual t) u = (sb u s).equal (sb u t) := by
  have h (t : Tm1) : (t.relabel (Sum.inl : _ → (ℕ ⊕ Fin 1) ⊕ Fin 0)).subst (Sum.elim (Term.relabel Sum.inl ∘ Sum.elim Term.var fun _ => u) (Term.var ∘ Sum.inr)) = (sb u t).relabel (Sum.inl : _ → ℕ ⊕ Fin 0) := by
    induction t with
    | var i => rfl
    | func f ts ih => simp only [sb, Term.relabel, Term.subst] at ih ⊢; congr 1; funext i; exact ih i
  exact congrArg₂ BoundedFormula.equal (h s) (h t)
theorem next_eq (s t : Tm1) (u : LA.Term ℕ) : inst (next (s.bdEqual t)) u = inst (s.bdEqual t) (S u) := by
  rw [inst_eq]
  have h (t : Tm1) : (((((t.relabel (Sum.inl : _ → (ℕ ⊕ Fin 1) ⊕ Fin 0)).subst (Sum.elim (Term.relabel Sum.inl ∘ Sum.elim (fun a => Term.var (Sum.inl a)) fun i => S (Term.var (Sum.inr i))) (Term.var ∘ Sum.inr))).relabel
      (BoundedFormula.relabelAux id 0) : Tm1).relabel (Sum.inl : _ → (ℕ ⊕ Fin 1) ⊕ Fin 0)).subst (Sum.elim (Term.relabel Sum.inl ∘ Sum.elim Term.var fun _ => u) (Term.var ∘ Sum.inr))) = (sb (S u) t).relabel (Sum.inl : _ → ℕ ⊕ Fin 0) := by
    induction t with
    | var i =>
      rcases i with a | i
      · rfl
      · simp only [sb, S, Functions.apply₁, Term.relabel, Term.subst, Sum.elim_inl, Sum.elim_inr, Function.comp]
        congr 1; funext j; fin_cases j; fin_cases i; rfl
    | func f ts ih => simp only [sb, Term.relabel, Term.subst] at ih ⊢; congr 1; funext i; exact ih i
  exact congrArg₂ BoundedFormula.equal (h s) (h t)
theorem inst_imp (φ ψ : Form1) (u : LA.Term ℕ) : inst (φ.imp ψ) u = (inst φ u).imp (inst ψ u) := rfl
theorem next_imp (φ ψ : Form1) : next (φ.imp ψ) = (next φ).imp (next ψ) := rfl

namespace PA
/-- **Induction as a rule**, the variable chosen new. -/
theorem ind {φ : Form1} (n : ∀ u, inst (next φ) u = inst φ (S u)) (z : PA (inst φ O)) (s : ∀ a, PA ((inst φ (x a)).imp (inst φ (S (x a))))) (t : LA.Term ℕ) : PA (inst φ t) := by
  obtain ⟨a, h⟩ := Infinite.exists_notMem_finset (φ.imp (next φ)).freeVarFinset
  exact k2 (k2 (gen (φ := φ.imp (next φ)) a h (by rw [inst_imp, n]; exact s a)) (k2 z (k13 φ))) (k10 φ t)

variable {A B C : Form} {p q r s t u v : LA.Term ℕ}
/-- Equations under an assumption A. -/
theorem idd : PA (A.imp A) := k2 (k1a A (A.imp A)) (k2 (k1a A A) (k1b A (A.imp A) A))
theorem mpA (h : PA (A.imp B)) (k : PA (A.imp (B.imp C))) : PA (A.imp C) := k2 k (k2 h (k1b _ _ _))
theorem syA (h : PA (A.imp (s.equal t))) : PA (A.imp (t.equal s)) := comp h (symm s t)
theorem trA (h : PA (A.imp (r.equal s))) (k : PA (A.imp (s.equal t))) : PA (A.imp (r.equal t)) := mpA k (comp (syA h) (k16 s r t))
theorem scA (h : PA (A.imp (s.equal t))) : PA (A.imp ((S s).equal (S t))) := comp h (k17 s t)
theorem trS (h : PA (s.equal t)) : PA ((S s).equal (S t)) := k2 h (k17 s t)
theorem sy (h : PA (s.equal t)) : PA (t.equal s) := k2 h (symm s t)

/-- Induction for an equation, and for an equation under an assumption without x. -/
theorem indE (f g : Tm1) (z : PA ((sb O f).equal (sb O g))) (s : ∀ a, PA (((sb (x a) f).equal (sb (x a) g)).imp ((sb (S (x a)) f).equal (sb (S (x a)) g)))) (t) : PA ((sb t f).equal (sb t g)) := by
  have := ind (φ := f.bdEqual g) (next_eq f g) (by rwa [inst_eq]) (fun a => by rw [inst_eq, inst_eq]; exact s a) t
  rwa [inst_eq] at this
theorem indA (p q : LA.Term ℕ) (f g : Tm1) (z : PA ((p.equal q).imp ((sb O f).equal (sb O g))))
    (s : ∀ a, PA (((p.equal q).imp ((sb (x a) f).equal (sb (x a) g))).imp ((p.equal q).imp ((sb (S (x a)) f).equal (sb (S (x a)) g))))) (t) : PA ((p.equal q).imp ((sb t f).equal (sb t g))) := by
  have e (u) : inst (((lift p).bdEqual (lift q)).imp (f.bdEqual g)) u = (p.equal q).imp ((sb u f).equal (sb u g)) := by rw [inst_imp, inst_eq, inst_eq, sb_lift, sb_lift]
  have := ind (φ := ((lift p).bdEqual (lift q)).imp (f.bdEqual g)) (fun u => by rw [next_imp, inst_imp, inst_imp, next_eq, next_eq]) (by rw [e]; exact z) (fun a => by rw [e, e]; exact s a) t
  rwa [e] at this
/-- From A → B follows (E → A) → (E → B). -/
theorem under {E : Form} (h : PA (A.imp B)) : PA ((E.imp A).imp (E.imp B)) := mpA (K (K h)) (k1b E A B)
/-- The same with two assumptions. -/
theorem mp2 {H : Form} (h : PA (H.imp (A.imp B))) (k : PA (H.imp (A.imp (B.imp C)))) : PA (H.imp (A.imp C)) := mpA k (comp h (k1b A B C))
theorem tr2 {H : Form} (h : PA (H.imp (A.imp (r.equal s)))) (k : PA (H.imp (A.imp (s.equal t)))) : PA (H.imp (A.imp (r.equal t))) :=
  mp2 k (mp2 (mp2 h (K (K (symm r s)))) (K (K (k16 s r t))))

theorem addL (p q t : LA.Term ℕ) : PA ((p.equal q).imp ((plus p t).equal (plus q t))) := by
  have := indA p q (plus (lift p) X) (plus (lift q) X) (by simpa using trA (K (k18 p)) (trA idd (K (sy (k18 q)))))
    (fun a => by simpa using under (trA (K (k19 p (x a))) (trA (k17 _ _) (K (sy (k19 q (x a))))))) t
  simpa using this
theorem zero_add' (t : LA.Term ℕ) : PA ((plus O t).equal t) := by
  simpa using indE (plus O X) X (by simpa using k18 O) (fun a => by simpa using trA (K (k19 O (x a))) (k17 _ _)) t
theorem succ_add (p t : LA.Term ℕ) : PA ((plus (S p) t).equal (S (plus p t))) := by
  simpa using indE (plus (S (lift p)) X) (S (plus (lift p) X)) (by simpa using tr (k18 (S p)) (trS (sy (k18 p))))
    (fun a => by simpa using trA (K (k19 (S p) (x a))) (trA (k17 _ _) (K (trS (sy (k19 p (x a))))))) t
theorem add_comm (p t : LA.Term ℕ) : PA ((plus p t).equal (plus t p)) := by
  simpa using indE (plus (lift p) X) (plus X (lift p)) (by simpa using tr (k18 p) (sy (zero_add' p)))
    (fun a => by simpa using trA (K (k19 p (x a))) (trA (k17 _ _) (K (sy (succ_add (x a) p))))) t
theorem addR (p q t : LA.Term ℕ) : PA ((p.equal q).imp ((plus t p).equal (plus t q))) := trA (K (add_comm t p)) (trA (addL p q t) (K (add_comm q t)))
/-- **Equals may be added.** -/
theorem add_congr (h : PA (A.imp (p.equal q))) (k : PA (A.imp (s.equal t))) : PA (A.imp ((plus p s).equal (plus q t))) := trA (comp h (addL p q s)) (comp k (addR s t q))

theorem add_assoc (p q t : LA.Term ℕ) : PA ((plus (plus p q) t).equal (plus p (plus q t))) := by
  simpa using indE (plus (plus (lift p) (lift q)) X) (plus (lift p) (plus (lift q) X)) (by simpa using tr (k18 (plus p q)) (k2 (sy (k18 q)) (addR _ _ p)))
    (fun a => by simpa using trA (K (k19 (plus p q) (x a))) (trA (k17 _ _) (K (tr (sy (k19 p (plus q (x a)))) (k2 (sy (k19 q (x a))) (addR _ _ p)))))) t
theorem right_comm (p q t : LA.Term ℕ) : PA ((plus (plus p q) t).equal (plus (plus p t) q)) := tr (add_assoc p q t) (tr (k2 (add_comm q t) (addR _ _ p)) (sy (add_assoc p t q)))
theorem mulL (p q t : LA.Term ℕ) : PA ((p.equal q).imp ((times p t).equal (times q t))) := by
  have := indA p q (times (lift p) X) (times (lift q) X) (by simpa using K (tr (k20 p) (sy (k20 q))))
    (fun a => by
      simp only [sb_times, sb_lift, sb_X]
      exact mpA (K (tr2 (K (K (k21 p (x a)))) (tr2 (K (addL _ _ p)) (tr2 (comp (addR p q (times q (x a))) (k1a _ _)) (K (K (sy (k21 q (x a))))))))) (k1b _ _ _)) t
  simpa using this
theorem zero_mul (t : LA.Term ℕ) : PA ((times O t).equal O) := by
  simpa using indE (times O X) O (by simpa using k20 O) (fun a => by simpa using trA (K (tr (k21 O (x a)) (k18 _))) idd) t
theorem succ_mul (p t : LA.Term ℕ) : PA ((times (S p) t).equal (plus (times p t) t)) := by
  simpa using indE (times (S (lift p)) X) (plus (times (lift p) X) X) (by simpa using tr (k20 (S p)) (sy (tr (k18 _) (k20 p))))
    (fun a => by simpa using trA (K (k21 (S p) (x a))) (trA (addL _ _ (S p)) (K (tr (k19 _ p) (tr (trS (tr (right_comm _ _ _) (k2 (sy (k21 p (x a))) (addL _ _ (x a))))) (sy (k19 _ (x a)))))))) t
theorem mul_comm (p t : LA.Term ℕ) : PA ((times p t).equal (times t p)) := by
  simpa using indE (times (lift p) X) (times X (lift p)) (by simpa using tr (k20 p) (sy (zero_mul p)))
    (fun a => by simpa using trA (K (k21 p (x a))) (trA (addL _ _ p) (K (sy (succ_mul (x a) p))))) t
/-- **Equals may be multiplied.** -/
theorem mul_congr (h : PA (A.imp (p.equal q))) (k : PA (A.imp (s.equal t))) : PA (A.imp ((times p s).equal (times q t))) :=
  trA (comp h (mulL p q s)) (trA (K (mul_comm q s)) (trA (comp k (mulL s t q)) (K (mul_comm t q))))
end PA
end UsualPa
#print axioms UsualPa.PA.add_congr
#print axioms UsualPa.PA.mul_congr

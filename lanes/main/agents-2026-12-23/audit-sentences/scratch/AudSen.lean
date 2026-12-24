import LogicUnity.CrossRepo.RoadWeakBaseDrvRca

/-! Second reader of `formal-sentence` and `completeness`: tests. Not part of the library. -/

namespace AudSen
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
set_option autoImplicit false

/-! ### 1. Substitution does not capture -/

/-- (∃y ¬ y = x)(x := x′) for a free variable x′ is ∃y ¬ y = x′, not ∃y ¬ y = y. -/
example : (Fml.ex ∼(v0 ≐ v1) : Fml Tm 2 0).at v0 = (Fml.ex ∼(v0 ≐ v1) : Fml Tm 1 0) := rfl
/-- The same for sets: (∀X (x ∈ X ↔ x ∈ Y))(Y := Z). -/
example : (Fml.allS (v0 ε X0 ⟺ v0 ε X1) : Fml Tm 1 2).atS X0 = (Fml.allS (v0 ε X0 ⟺ v0 ε X1) : Fml Tm 1 1) := rfl
/-- φ(x + 1) under a quantifier. -/
example : (Fml.ex (v0 ≐ v1) : Fml Tm 1 0).next = Fml.ex (v0 ≐ .add v1 .one) := rfl
/-- A closure with one number and one set parameter: ∀Y ∀p ∃X ∀a (a ∈ X ↔ (a ∈ Y ∧ a < p)). -/
example : compAx (m := 1) (k := 1) (v0 ε X0 ⋏ v0 ≺ v1) = .allS (.all (.exS (.all (v0 ε X0 ⟺ v0 ε X1 ⋏ v0 ≺ v1)))) := rfl

/-- `Bdd` does not contain formulas with a quantifier without a bound. -/
example : ¬ Bdd (.all (v0 ≐ .zero) : Fml Tm 0 0) := fun h => by cases h

/-! ### 2. A derivation that is written down: RCA₀ proves ∀x, x + 1 ≠ x. Only rules of `Drv` are used. -/

section
variable {n k : ℕ} {Γ : List (Fml Tm n k)} {φ ψ : Fml Tm n k}
theorem cut (a : Drv Γ φ) (b : Drv (φ :: Γ) ψ) : Drv Γ ψ :=
  .raa (φ := ψ) (ψ := φ) (a.weak (List.subset_cons_self _ _))
    (.notI (b.weak (List.cons_subset_cons _ (List.subset_cons_self _ _))) (.ax (.tail _ (.head _))))
theorem mp (a : Drv Γ (φ ⟹ ψ)) (b : Drv Γ φ) : Drv Γ ψ :=
  .raa (.andI (b.weak (List.subset_cons_self _ _)) (.ax (.head _))) (a.weak (List.subset_cons_self _ _))
theorem impI (a : Drv (φ :: Γ) ψ) : Drv Γ (φ ⟹ ψ) :=
  .notI (cut (.andL (.ax (.head _))) (a.weak (List.cons_subset_cons _ (List.subset_cons_self _ _)))) (.andR (.ax (.head _)))
theorem exI {φ : Fml Tm (n+1) k} (t : Tm n) (a : Drv Γ (φ.at t)) : Drv Γ φ.ex :=
  .notI (φ := .all ∼φ) (a.weak (List.subset_cons_self _ _)) (.allE t (.ax (.head _)))
end

/-- x + 1 ≠ x, with a variable y that does not occur. -/
def th {n : ℕ} : Fml Tm (n+2) 0 := ∼(.add v1 .one ≐ v1)
def ne {n : ℕ} : Fml Tm (n+1) 0 := ∼(.add v0 .one ≐ v0)
/-- ∃y (x + 1 ≠ x) gives x + 1 ≠ x. -/
theorem drop {Γ : List (Fml Tm 1 0)} (a : Drv Γ (th (n := 0)).ex) : Drv Γ (ne (n := 0)) :=
  .notI (φ := .add v0 .one ≐ v0) (ψ := .all ∼th)
    (.allI (.notI (φ := th) (ψ := .add v1 .one ≐ v1) (.ax (.tail _ (.head _))) (.ax (.head _))))
    (a.weak (List.subset_cons_self _ _))

def A1 : Sentence := .all ∼(.add v0 .one ≐ .zero)
def A2 : Sentence := .all (.all (.add v1 .one ≐ .add v0 .one ⟹ v1 ≐ v0))
def I0 : Sentence := indAx (m := 0) (k := 0) th.ex

theorem deriv : Drv [I0, A1, A2] (.all ne) := by
  have base : Drv [I0, A1, A2] ((th (n := 0)).ex.at .zero) :=
    exI (φ := ∼(.add .zero .one ≐ .zero)) .zero (.allE (φ := ∼(.add v0 .one ≐ .zero)) .zero (.ax (.tail _ (.head _))))
  have stp : Drv [I0, A1, A2] ((th (n := 0)).ex ⟹ (th (n := 0)).ex.next).all := by
    refine .allI (impI (exI (φ := ∼(.add (.add v1 .one) .one ≐ .add v1 .one)) .zero ?_))
    refine .notI (φ := .add (.add v0 .one) .one ≐ .add v0 .one) (ψ := .add v0 .one ≐ v0) ?_ ?_
    · refine mp (φ := .add (.add v0 .one) .one ≐ .add v0 .one) ?_ (.ax (.head _))
      exact .allE (φ := .add (.add v1 .one) .one ≐ .add v0 .one ⟹ .add v1 .one ≐ v0) v0
        (.allE (φ := .all (.add v1 .one ≐ .add v0 .one ⟹ v1 ≐ v0)) (.add v0 .one) (.ax (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    · exact drop (.ax (.tail _ (.head _)))
  have all : Drv [I0, A1, A2] (th (n := 0)).ex.all := mp (.ax (.head _)) (.andI base stp)
  refine cut all (.allI (drop ?_))
  exact .allE (φ := (th (n := 1)).ex) v0 (.ax (.head _))

/-- **RCA₀ proves ∀x, x + 1 ≠ x**, without the completeness theorem. -/
theorem prv_ne : Prv RCA (.all ne) := by
  refine ⟨_, ?_, deriv⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨.inl (.inr ⟨0, 0, th, .not (.eq _ _), rfl⟩), .inl (.inl (.inl rfl)), .inl (.inl (.inr (.inl rfl)))⟩

/-! ### 3. The set of the even numbers, Simpson's example after I.2.4 -/

def evenS : Sentence := .exS (.all (v0 ε X0 ⟺ .ex (.add v0 v0 ≐ v1)))
theorem prv_even : Prv RCA evenS := by
  refine rca_prv.{0} fun 𝔐 _ => ?_
  have s : {x : 𝔐.N | ∃ y, y < x + 1 ∧ y + y = x} ∈ 𝔐.sets := set0 (by bdd)
  refine sat_exS.mpr ⟨⟨_, s⟩, fun x => sat_iff.mpr (.trans ?_ sat_ex.symm)⟩
  refine ⟨fun ⟨y, _, e⟩ => ⟨y, e⟩, fun ⟨y, e⟩ => ⟨y, ?_, e⟩⟩
  have e : y + y = x := e
  exact (RCA0.lt_succ_le _ _).mpr (e ▸ le_self_add)

/-! ### 4. Not derivable -/

/-- A sentence that is false in ℕ is not derivable. -/
theorem not_prv {φ : Sentence} (h : ¬ Tru standard φ) : ¬ Prv RCA φ := fun p => h (p.sound standard (rca_iff.mpr inferInstance))
/-- Not derivable: "every number is a successor". -/
theorem not_succ : ¬ Prv RCA (.all (.ex (.add v0 .one ≐ v1))) := not_prv fun h => by
  obtain ⟨y, e⟩ := sat_ex.mp (h (0 : ℕ))
  exact Nat.succ_ne_zero y e
theorem not_fls : ¬ Prv RCA fls := not_prv fun h => h rfl
/-- The condition on the new variable: from x = 0 one cannot derive ∀x x = 0. -/
theorem eigen : ¬ Drv [(v0 ≐ .zero : Fml Tm 1 0)] (.all (v0 ≐ .zero)) := fun d => by
  have := d.sound (𝔐 := standard) (fun _ => (0 : ℕ)) nil (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rfl) (1 : ℕ)
  exact Nat.one_ne_zero this

/-- "There is a set" is not derivable from no axioms, but from RCA. -/
def setS : Sentence := .exS (.all (v0 ≐ v0))
theorem set_empty : ¬ Prv ∅ setS := fun p => by
  let A : Str.{0} := { N := ℕ, S := Empty, E := fun _ X => X.elim }
  have h : ¬ ∀ X : Empty, ¬ SatS A (.all (v0 ≐ v0)) nil (cns X nil) := p.soundS A fun ψ h => absurd h (Set.notMem_empty ψ)
  exact h fun X => X.elim
theorem set_rca : Prv RCA setS := by
  refine rca_prv.{0} fun 𝔐 _ => sat_exS.mpr ⟨⟨{x : 𝔐.N | x = x}, set0 (by bdd)⟩, fun _ => rfl⟩

/-! ### 5. What `levelSent` does not contain: the closed tuples are exactly the copies of data -/

section
variable {n k : ℕ}
/-- The entries of c below m are closed (`Closed`). -/
def fClosed (m c : XTm n) : Fml XTm n k :=
  .bex m (.fst (xent (up c) v0) ≐ 0) ⋏ .bex m (fOne (xent (up c) v0)) ⋏
  .ball m (.ball (.fst (xent (up c) v0)) (.fst (xent (up2 c) v1) ≐ v0 + 1 ⟹
    .bex (up2 m) (.fst (xent (up3 c) v0) ≐ v1 ⋏ .ball v1 (xent (xent (up4 c) v1) v0 ≐ xent (xent (up4 c) v3) v0)) ⋏
    .bex (up2 m) (.fst (xent (up3 c) v0) ≐ 1 ⋏ xent (xent (up3 c) v0) 0 ≐ xent (xent (up3 c) v2) v1))) ⋏
  .ball m (.fst (xent (up c) v0) ≐ 1 ⟹ .ball (.fst (.snd (xent (xent (up c) v0) 0))) (.fst (.snd (xent (xent (up2 c) v1) 0)) ≐ v0 + 1 ⟹
    .bex (up2 m) (.fst (xent (up3 c) v0) ≐ 1 ⋏ .fst (xent (xent (up3 c) v0) 0) ≐ .fst (xent (xent (up3 c) v2) 0) ⋏ .fst (.snd (xent (xent (up3 c) v0) 0)) ≐ v1 ⋏
      .ball v1 (xent (.snd (xent (xent (up4 c) v1) 0)) v0 ≐ xent (.snd (xent (xent (up4 c) v3) 0)) v0)) ⋏
    .bex (up2 m) (fMrk (xent (.snd (xent (xent (up3 c) v2) 0)) v1) (xent (up3 c) v0))))
/-- "For all D', L with L a linear order on D' and each increasing tuple y of names over (D', L): the entries of y are closed iff y is a copy of a datum." -/
def closedX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (fTup (fNmD (vCl X1) (vCl X0)) (fNmL (vCl X0)) (.fst v0) v0 ⟹
  (fClosed (.fst v0) v0 ⟺ .ex (fAxD v0 ⋏ fCopD (vCl X1) (vCl X0) v0 v1)))))

variable {𝔐 : Model.{0}} [RCA0 𝔐] {V : Fin k → 𝔐.sets}
theorem sat_closed (m c : XTm n) (v : Fin n → 𝔐.N) : Sat (fClosed m c) v V ↔ Closed (ev m v) (ev c v) := by
  simp only [fClosed, sat_and, sat_ball, sat_bex, sat_imp, sat_eq, sat_one, sat_mrk, ev_fst, ev_snd, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, ev_zero, ev_one, ev_add]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
end

/-- **RCA₀ proves the representation theorem for closed sets of names**, as a sentence of its own. -/
theorem closed_prv : Prv RCA (tr closedX) := by
  refine rca_prv_tr.{0} fun 𝔐 _ => ?_
  simp only [closedX, sat_allS, sat_all, sat_ex, sat_and, sat_iff, sat_imp, sat_lin, sat_axD, sat_closed, sat_copD (is_v _) (is_v _), sat_tup (is_nmD (is_v _) (is_v _)) (is_nmL (is_v _)), ev_fst, ev_up, ev_v0, v1_eq, X0_val, X1_val]
  exact fun D' L l y T => rep_names l T

/-- The level with the representation theorem as an eighth part. -/
theorem level_closed : Prv RCA (levelSent ⋏ tr closedX) := .map₂ .andI level_prv closed_prv

#print axioms prv_ne
#print axioms prv_even
#print axioms not_succ
#print axioms eigen
#print axioms set_empty
#print axioms set_rca
#print axioms closed_prv
#print axioms level_closed
#print axioms level_prv
#print axioms prv_iff
end AudSen

import LogicUnity.CrossRepo.RoadWeakBaseGtzStdTru
/-! Second reader's checks for `GtzStd*`. -/
namespace AudStd
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gtz.Std RCA0
open FirstOrder FirstOrder.Language LogicUnity.CrossRepo
open LogicUnity.CrossRepo.UsualPa (LA Form Form1 PA)
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]

/-- **`PA ⊥` is false** (the numbers are a model). So `pa_bot_pat` has a false hypothesis: as a statement it says nothing beyond that. -/
theorem no_bot : ¬ PA (⊥ : Form) := fun h => h.sound UsualPa.nat_model (fun _ => 0)

/-- ∀x∀y x = y goes to ∀∀ (1 = 0) in PAT's count of the bound variables, from inside. -/
def two : Form := BoundedFormula.all (BoundedFormula.all (n := 1) (Term.bdEqual (.var (.inr 0)) (.var (.inr 1))))
theorem two_co : (co two : 𝔐.N) = Al (Al (Eq' (bv 1) (bv 0))) := by
  have e : (co two : 𝔐.N) = Al (Al (Eq' (bv (L 1)) (bv (L 0)))) := rfl
  rw [e]; simp [L]
/-- Here the second bound variable is under the first quantifier only in one place: ∀x (∀y y = x → x = a), a the free variable 5. -/
def mix : Form := BoundedFormula.all ((BoundedFormula.all (n := 1) (Term.bdEqual (.var (.inr 1)) (.var (.inr 0)))).imp (Term.bdEqual (.var (.inr 0)) (.var (.inl 5))))
theorem mix_co : (co mix : 𝔐.N) = Al (Or' (Ex' (Ne' (bv 0) (bv 1))) (Eq' (bv 0) (fv 5))) := by
  have e : (co mix : 𝔐.N) = Al (Or' (ng (Al (Eq' (bv (L 0)) (bv (L 1))))) (Eq' (bv (L 0)) (fv (L 5)))) := rfl
  rw [e]; simp [L]

/-- **Induction with a parameter**: A(x) is a + x = x + a, a the free variable 0. -/
def par : Form1 := (UsualPa.plus (.var (.inl 0)) (.var (.inr 0))).bdEqual (UsualPa.plus (.var (.inr 0)) (.var (.inl 0)))
theorem par_free : 0 ∈ par.freeVarFinset := by decide
theorem par_op : (op par : 𝔐.N) = Eq' (Ad (fv 0) (bv 0)) (Ad (bv 0) (fv 0)) := by
  have e : (op par : 𝔐.N) = Eq' (Ad (fv (L 0)) (bv (L 0))) (Ad (bv (L 0)) (fv (L 0))) := rfl
  rw [e]; simp [L]
theorem par_ind : ∃ d : 𝔐.N, Der d ∧ ∀ X, Mem X (need d) → X = Std.co ((UsualPa.inst par UsualPa.O).imp ((par.imp (UsualPa.next par)).all.imp par.all)) := pa_pat (.k13 par)

/-- 0 + x = x, from the induction of the usual system to a derivation of PAT. -/
theorem zero_add : ∃ d : 𝔐.N, Der d ∧ ∀ X, Mem X (need d) → X = Al (Eq' (Ad (cst 0) (bv 0)) (bv 0)) := by
  obtain ⟨d, h, m⟩ := pa_pat (𝔐 := 𝔐) UsualPa.PA.zero_add
  refine ⟨d, h, fun X x => (m X x).trans ?_⟩
  have e : (co (UsualPa.PA.lz.all : Form) : 𝔐.N) = Al (Eq' (Ad (cst 0) (bv (L 0))) (bv (L 0))) := rfl
  rw [e]; simp [L]
/-- The end sequent there is not empty on ℕ, so it is exactly this one formula. -/
theorem exact {φ : Form} {d : standard.N} (h : Der d) (m : ∀ X, Mem X (need d) → X = Std.co φ) : ∀ X, Mem X (need d) ↔ X = Std.co φ := fun X => ⟨m X, fun e => by
  obtain ⟨Y, k, -⟩ := der_true h fun _ => 0; rw [e, ← m Y k]; exact k⟩
end AudStd
#print axioms AudStd.no_bot
#print axioms AudStd.two_co
#print axioms AudStd.mix_co
#print axioms AudStd.par_ind
#print axioms AudStd.zero_add
#print axioms AudStd.exact
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Std.pa_pat
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Std.co_true

import LogicUnity.CrossRepo.RoadCrossRootMainBenchClaxDef

/-! Check for the audit: the list `Ax` is decided by running through the places only; the instance below does not use `CP`, `minY` or a search for a copy. -/

namespace LogicUnity.CrossRepo.MainMeasClax
variable {n : ℕ} (R : Fs n) (z o : Fin n)
/-- The 32 clauses as one conjunction. -/
def AxsC : Prop :=
  z.1 = 0 ∧ o.1 = 1 ∧ (∀ p, R.O p ↔ p = o) ∧ R.I o ∧ ¬ R.I z ∧ R.C z ∧ R.C o ∧
  (∀ p, p ≠ z → ∃ a b, R.N a b p) ∧ (∀ p a b c d, R.N a b p → R.N c d p → a = c ∧ b = d) ∧ (∀ p a b, R.N a b p → a < p ∧ b ≤ p) ∧
  (∀ p, R.C p → p = z ∨ R.I p) ∧ (∀ p, R.I p → (¬ R.C p ↔ ∃ x m, R.P x m p)) ∧ (∀ p x m y k, R.P x m p → R.P y k p → x = y ∧ m = k) ∧
  (∀ p x m, R.P x m p → x < p ∧ m ≤ p) ∧ (∀ p q a b c d, R.N a b p → R.N c d q → a < c → (p < q ↔ p ≤ c)) ∧
  (∀ p q a b d, R.N a b p → R.N a d q → (p < q ↔ b < d)) ∧ (∀ p q x m y k, R.P x m p → R.P y k q → x < y → (p < q ↔ p ≤ y)) ∧
  (∀ p q x m k, R.P x m p → R.P x k q → (p < q ↔ m < k)) ∧ (∀ p q x m, R.P x m p → R.C q → q ≠ z → (p < q ↔ x < q)) ∧
  (∀ a c, R.S a z c ↔ c = a) ∧ (∀ b c, R.I b → (R.S z b c ↔ c = b)) ∧ (∀ a b c a' e, R.I b → R.N a' e a → e < b → (R.S a b c ↔ R.S a' b c)) ∧
  (∀ a b c a' e, R.I b → R.N a' e a → b ≤ e → (R.S a b c ↔ R.N a b c)) ∧ (∀ a b c b' f, R.N b' f b → b' ≠ z → (R.S a b c ↔ ∃ c', R.N c' f c ∧ R.S a b' c')) ∧
  (∀ x m y, R.T x m y → R.M m) ∧ (∀ m y, R.M m → (R.T z m y ↔ y = z)) ∧ (∀ x m y a b, R.M m → R.N a b x → a ≠ z → (R.T x m y ↔ R.T a m y)) ∧
  (∀ x m y, R.M m → R.I x → R.C x → (R.T x m y ↔ R.P x m y)) ∧ (∀ x m y x' k, R.M m → R.P x' k x → k < m → (R.T x m y ↔ R.T x' m y)) ∧
  (∀ x m y x' k, R.M m → R.P x' k x → m ≤ k → (R.T x m y ↔ R.P x m y)) ∧ (∀ m, R.M m → R.P o m m) ∧
  (∀ a b, R.X a b → (a = o ∨ R.M a) ∧ R.M b ∧ a < b ∧ ∀ c, R.M c → a < c → ¬ c < b)

theorem axs_c : Axs R z o ↔ AxsC R z o := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
end LogicUnity.CrossRepo.MainMeasClax

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasClax

section
variable (D : Dat)
instance (a b c) : Decidable ((fsD D).S a b c) := inferInstanceAs (Decidable (Tr D _))
instance (a) : Decidable ((fsD D).C a) := inferInstanceAs (Decidable (Tr D _))
instance (a) : Decidable ((fsD D).O a) := inferInstanceAs (Decidable (Tr D _))
instance (a) : Decidable ((fsD D).I a) := inferInstanceAs (Decidable (Tr D _))
instance (a b c) : Decidable ((fsD D).T a b c) := inferInstanceAs (Decidable (Tr D _))
instance (a) : Decidable ((fsD D).M a) := inferInstanceAs (Decidable (Tr D _))
instance (a b) : Decidable ((fsD D).X a b) := inferInstanceAs (Decidable (Tr D _))
instance (a b c) : Decidable ((fsD D).N a b c) := by unfold Fs.N; infer_instance
instance (a b c) : Decidable ((fsD D).P a b c) := by unfold Fs.P; infer_instance
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
instance axsDec (z o) : Decidable (AxsC (fsD D) z o) := by unfold AxsC; infer_instance
end

def FmtC (D : Dat) : Prop := Canon D ∧ (∀ a b c : Fin D.1, Tr D (0, a, b, c) ↔ a < b) ∧ (∀ a b c : Fin D.1, Tr D (2, a, b, c) ↔ Tr D (2, a, a, a)) ∧
  (∀ a b c : Fin D.1, Tr D (3, a, b, c) ↔ Tr D (3, a, a, a)) ∧ (∀ a b c : Fin D.1, Tr D (4, a, b, c) ↔ Tr D (4, a, a, a)) ∧
  (∀ a b c : Fin D.1, Tr D (6, a, b, c) ↔ Tr D (6, a, a, a)) ∧ ∀ a b c : Fin D.1, Tr D (7, a, b, c) ↔ Tr D (7, a, b, a)
instance fmtDec (D : Dat) : Decidable (FmtC D) := by unfold FmtC; infer_instance
theorem fmt_c (D : Dat) : Fmt D ↔ FmtC D := ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-- The list, checked on the places. -/
def AxP (D : Dat) : Prop := FmtC D ∧ ∃ z o, AxsC (fsD D) z o
instance axpDec (D : Dat) : Decidable (AxP D) := by unfold AxP; infer_instance
theorem axp_iff (D : Dat) : AxP D ↔ Ax D := and_congr (fmt_c D).symm (exists_congr fun z => exists_congr fun o => (axs_c _ z o).symm)

/-- All patterns that differ from D in the sign of one fact. -/
def flips (D : Dat) : List Dat := (List.range D.2.length).map fun i => (D.1, D.2.mapIdx fun j f => if i = j then (f.1, !f.2) else f)
end LogicUnity.CrossRepo.MainBench

open LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasPat
/-- Names: 1, ω (a mark), ω^ω (a mark), a seed κ, κ+1, κ·ω. -/
def gens : List (List (LogicUnity.CrossRepo.MainMeasCalc.Nm ℕ)) :=
  [[(none, [])], [(none, [0])], [(none, [1])], [(some 0, [])], [(some 0, []), (none, [])], [(some 0, [0])]]
#eval gens.map fun L => let D := typN (hs [L]); (D.1, decide (AxP D))
#eval (gens.take 4).map fun L => let D := typN (hs [L]); (D.1, (flips D).length, ((flips D).filter fun E => decide (AxP E)).length)
#print axioms LogicUnity.CrossRepo.MainBench.axp_iff
#print axioms LogicUnity.CrossRepo.MainMeasClax.axs_iff
#print axioms LogicUnity.CrossRepo.MainBench.ax_iff
#print axioms LogicUnity.CrossRepo.MainBench.ax_rep
#print axioms LogicUnity.CrossRepo.MainBench.axl_passes
#print axioms LogicUnity.CrossRepo.MainBench.wkl_passes
#print axioms LogicUnity.CrossRepo.MainBench.wkl_occurs

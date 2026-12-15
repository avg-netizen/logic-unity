import LogicUnity.CrossRepo.RnEpsilonLowerBound
/-!
# No positive/exact gap for the fork-plus-tail pattern Q

Q = appendTail P 1, where P is the 3-point fork 0 <₁ 1, 0 <₁ 2 (no 1 <₁ 2).
In pure R₁, the pointwise least positive cover of Q is (ω², ω²+1, ω²+2, ω²+3),
and it is also an exact signed realization: every omitted forward edge is false,
because the verified endpoint calculator gives endpoint(ω²) = ω²+2.

This refutes the claimed counterexample in the Gemini memo
`2026-12-14-rn-positive-vs-exact-separation.md`, which used endpoint(ω²) = ω²+ω+1
and concluded a +ω gap between the least positive-cover top (ω²+3) and the least
exact-realization top. Below ε₀ pure R₂ rows agree with pure R₁ (RnInitialReduct),
so the same holds there. The general question whether positive covers and exact
realizations can separate is not settled here.
-/

namespace LogicUnity.CrossRepo.RnPositiveExactNoGap

open R1Calculator ONote Ordinal

def w2 : ONote := .oadd (ONote.ofNat 2) 1 0
instance : ONote.NF w2 := by unfold w2; infer_instance
def N (k : ℕ) : NONote := ⟨w2 + ONote.ofNat k, ONote.add_nf _ _⟩
theorem N_repr (k : ℕ) : (N k).repr = (ω:Ordinal) ^ 2 + k := by
  show (w2 + ONote.ofNat k).repr = _
  rw [ONote.repr_add]; simp [w2, ONote.repr]; norm_cast

theorem endpoint_repr (a : NONote) :
    (endpointNF a).repr = a.repr + (principalSum (lastExponent a.1)).repr := by
  haveI : NF a.1 := a.2
  haveI : NF (lastExponent a.1) := lastExponent_nf a.2
  haveI : NF (principalSum (lastExponent a.1)) := principalSum_nf (lastExponent_nf a.2)
  show (endpoint a.1).repr = _
  rw [endpoint, ONote.repr_add]; rfl

theorem endpoint_N0 : (endpointNF (N 0)).repr = (ω:Ordinal) ^ 2 + 2 := by
  have h : endpoint (w2 + ONote.ofNat 0) = w2 + ONote.ofNat 2 := by decide
  have : endpointNF (N 0) = N 2 := Subtype.ext h
  rw [this, N_repr]; norm_cast

theorem endpoint_N_fix (k : ℕ) (hk : k = 1 ∨ k = 2) : (endpointNF (N k)).repr = (N k).repr := by
  rcases hk with rfl | rfl
  · have h : endpoint (w2 + ONote.ofNat 1) = w2 + ONote.ofNat 1 := by decide
    exact congrArg NONote.repr (Subtype.ext h : endpointNF (N 1) = N 1)
  · have h : endpoint (w2 + ONote.ofNat 2) = w2 + ONote.ofNat 2 := by decide
    exact congrArg NONote.repr (Subtype.ext h : endpointNF (N 2) = N 2)

/-- Pure R₁ out of ω²: exactly up to ω²+2. -/
theorem R1_w2_iff (β : Ordinal) :
    PureR1.R1 ((ω:Ordinal) ^ 2) β ↔ (ω:Ordinal) ^ 2 ≤ β ∧ β ≤ (ω:Ordinal) ^ 2 + 2 := by
  have := PureR1.endpoint_semantic (N 0) β
  rw [endpoint_N0, N_repr] at this; simpa using this

/-- ω²+1 and ω²+2 reach only themselves. -/
theorem R1_succ_iff (k : ℕ) (hk : k = 1 ∨ k = 2) (β : Ordinal) :
    PureR1.R1 ((ω:Ordinal) ^ 2 + k) β ↔ β = (ω:Ordinal) ^ 2 + k := by
  have := PureR1.endpoint_semantic (N k) β
  rw [endpoint_N_fix k hk, N_repr] at this
  rw [this]; exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- A pure-R₁ edge of length at least 2 starts at or above ω². -/
theorem w2_le_of_R1 {x y : Ordinal} (h : PureR1.R1 x y) (hy : x + 2 ≤ y) :
    (ω:Ordinal) ^ 2 ≤ x := by
  by_contra hx
  push Not at hx
  have hx' : x < (N 0).repr := by rw [N_repr]; simpa using hx
  obtain ⟨a, rfl⟩ := exists_nonote_repr_of_lt (N 0) hx'
  have hend := ((PureR1.endpoint_semantic a y).1 h).2
  rw [endpoint_repr] at hend
  have h2 : (2 : Ordinal) ≤ (principalSum (lastExponent a.1)).repr :=
    (add_le_add_iff_left a.repr).1 (hy.trans hend)
  have hps : principalSum (ONote.ofNat 2) = ONote.ofNat 2 := by decide
  have hle : (ONote.ofNat 2).repr ≤ (lastExponent a.1).repr := by
    rw [← principalSum_le_iff (ONote.nf_ofNat 2) (lastExponent_nf a.2), hps]
    simpa using h2
  have hle' : (2 : Ordinal) ≤ (lastExponent a.1).repr := by simpa using hle
  have hdvd0 : (ω:Ordinal) ^ (2:Ordinal) ∣ a.repr :=
    (opow_dvd_opow ω hle').trans (lastExponent_opow_dvd a.2)
  have hdvd : (ω:Ordinal) ^ 2 ∣ a.repr := by
    rw [show (2:Ordinal) = ((2:ℕ):Ordinal) by norm_cast, Ordinal.opow_natCast] at hdvd0
    exact hdvd0
  have hne : a.repr ≠ 0 := by
    intro h0
    have hz : a.1 = 0 := by
      haveI : NF a.1 := a.2
      exact (ONote.repr_inj (a := a.1) (b := 0)).1 (by simpa [NONote.repr] using h0)
    have : (lastExponent a.1).repr = 0 := by rw [hz]; rfl
    rw [this] at hle'; exact absurd hle' (by norm_num)
  exact hx.not_ge (Ordinal.le_of_dvd hne hdvd)

/-- Positive covers of Q = appendTail (fork 0<₁1, 0<₁2) 1, in pure R₁. -/
def PosCov (f : Fin 4 → Ordinal) : Prop :=
  StrictMono f ∧ PureR1.R1 (f 0) (f 1) ∧ PureR1.R1 (f 0) (f 2)

/-- Exact signed realizations: additionally every omitted forward edge is false. -/
def Exact (f : Fin 4 → Ordinal) : Prop :=
  PosCov f ∧ ¬ PureR1.R1 (f 1) (f 2) ∧ ¬ PureR1.R1 (f 0) (f 3) ∧
    ¬ PureR1.R1 (f 1) (f 3) ∧ ¬ PureR1.R1 (f 2) (f 3)

noncomputable def μ (i : Fin 4) : Ordinal := (ω:Ordinal) ^ 2 + (i : ℕ)

theorem μ_strictMono : StrictMono μ := fun i j h => by
  unfold μ; exact (add_lt_add_iff_left _).2 (by exact_mod_cast h)

/-- Every positive cover lies pointwise above μ. -/
theorem μ_le {f : Fin 4 → Ordinal} (hf : PosCov f) (i : Fin 4) : μ i ≤ f i := by
  obtain ⟨hm, -, h02⟩ := hf
  have s01 : f 0 + 1 ≤ f 1 := Order.add_one_le_of_lt (hm (by decide))
  have s12 : f 1 + 1 ≤ f 2 := Order.add_one_le_of_lt (hm (by decide))
  have s23 : f 2 + 1 ≤ f 3 := Order.add_one_le_of_lt (hm (by decide))
  have h2 : f 0 + 2 ≤ f 2 := by
    calc f 0 + 2 = f 0 + 1 + 1 := by rw [add_assoc]; norm_num
      _ ≤ f 1 + 1 := by gcongr
      _ ≤ f 2 := s12
  have h0 : (ω:Ordinal) ^ 2 ≤ f 0 := w2_le_of_R1 h02 h2
  have h1 : (ω:Ordinal) ^ 2 + 1 ≤ f 1 := (by gcongr : (ω:Ordinal) ^ 2 + 1 ≤ f 0 + 1).trans s01
  have h2' : (ω:Ordinal) ^ 2 + 2 ≤ f 2 := by
    calc (ω:Ordinal) ^ 2 + 2 = (ω:Ordinal) ^ 2 + 1 + 1 := by rw [add_assoc]; norm_num
      _ ≤ f 1 + 1 := by gcongr
      _ ≤ f 2 := s12
  have h3 : (ω:Ordinal) ^ 2 + 3 ≤ f 3 := by
    calc (ω:Ordinal) ^ 2 + 3 = (ω:Ordinal) ^ 2 + 2 + 1 := by rw [add_assoc]; norm_num
      _ ≤ f 2 + 1 := by gcongr
      _ ≤ f 3 := s23
  fin_cases i
  · simpa [μ] using h0
  · simpa [μ] using h1
  · simpa [μ] using h2'
  · simpa [μ] using h3

/-- μ is an exact signed realization of Q. -/
theorem μ_exact : Exact μ := by
  have m0 : μ 0 = (ω:Ordinal) ^ 2 := by simp [μ]
  have m1 : μ 1 = (ω:Ordinal) ^ 2 + 1 := by simp [μ]
  have m2 : μ 2 = (ω:Ordinal) ^ 2 + 2 := by simp [μ]
  have m3 : μ 3 = (ω:Ordinal) ^ 2 + 3 := by simp [μ]
  have e1 : ∀ β, PureR1.R1 ((ω:Ordinal) ^ 2 + 1) β ↔ β = (ω:Ordinal) ^ 2 + 1 := by
    simpa using R1_succ_iff 1 (Or.inl rfl)
  have e2 : ∀ β, PureR1.R1 ((ω:Ordinal) ^ 2 + 2) β ↔ β = (ω:Ordinal) ^ 2 + 2 := by
    simpa using R1_succ_iff 2 (Or.inr rfl)
  have n12 : (ω:Ordinal) ^ 2 + 2 ≠ (ω:Ordinal) ^ 2 + 1 := by
    intro h; have := (add_left_cancel h); norm_num at this
  have n13 : (ω:Ordinal) ^ 2 + 3 ≠ (ω:Ordinal) ^ 2 + 1 := by
    intro h; have := (add_left_cancel h); norm_num at this
  have n23 : (ω:Ordinal) ^ 2 + 3 ≠ (ω:Ordinal) ^ 2 + 2 := by
    intro h; have := (add_left_cancel h); norm_num at this
  refine ⟨⟨μ_strictMono, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> rw [m0, m1, m2, m3] at * <;>
    simp only [R1_w2_iff, e1, e2]
  · exact ⟨le_self_add, by gcongr; norm_num⟩
  · exact ⟨le_self_add, le_rfl⟩
  · exact n12
  · intro h; have := (add_le_add_iff_left _).1 h.2; norm_num at this
  · exact n13
  · exact n23

/-- **No positive/exact gap for Q.** μ is simultaneously the pointwise least positive
cover and the pointwise least exact realization; in particular both least tops are ω²+3.
(Refutes the 2026-12-14 Gemini memo's claimed +ω gap, which used endpoint(ω²) = ω²+ω+1;
the verified calculator gives endpoint(ω²) = ω²+2.) -/
theorem no_gap :
    IsLeast {f | PosCov f} μ ∧ IsLeast {f | Exact f} μ ∧ μ 3 = (ω:Ordinal) ^ 2 + 3 :=
  ⟨⟨μ_exact.1, fun _ hf i => μ_le hf i⟩, ⟨μ_exact, fun _ hf i => μ_le hf.1 i⟩, by simp [μ]⟩

end LogicUnity.CrossRepo.RnPositiveExactNoGap

#print axioms LogicUnity.CrossRepo.RnPositiveExactNoGap.no_gap

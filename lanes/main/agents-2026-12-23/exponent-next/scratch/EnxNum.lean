import EnxDef

/-!
# Exponents ω·a + b

The exponents of least copies are ω·a + b, written as pairs (a, b).
* `leP`: the comparison of sums Σ ω^(ω·a+b), given by lists of pairs; `leP_iff`, `leP_primrec`. `exists_sm`: each ordinal below ω^(ω·ω) is such a sum.
* `EmbN`: **the embeddings**: ω^ε ↦ ω^(h ε), 0 ↦ 0, h 0 = 0, h (ε+1) = h ε + 1, limits to limits. `exists_replaceN`: replacing the exponents in this way is an embedding of ω^(ω·ω).
-/

namespace LogicUnity.CrossRepo.MainBenchEnx
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos put ltG ltG_iff ltG_primrec Right Down sm_put down_put sm_lt)

set_option autoImplicit false

universe u v

variable {α β : Ordinal.{u}}

/-! ### Pairs -/

/-- The exponent ω·a + b. -/
noncomputable def ov (p : ℕ × ℕ) : Ordinal.{u} := ω * p.1 + p.2

/-- The order of pairs, first by a. -/
def nlp (p q : ℕ × ℕ) : Bool := decide (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))

theorem right_nlp {ξ : ℕ → Ordinal.{u}} (h : ∀ a, ξ a + ω ≤ ξ (a+1)) : Right nlp (fun p : ℕ × ℕ => ξ p.1 + p.2) fun _ => True := by
  have mo : Monotone ξ := monotone_nat_of_le_succ fun a => le_self_add.trans (h a)
  have up {p q : ℕ × ℕ} (k : p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) : ξ p.1 + p.2 < ξ q.1 + q.2 := by
    rcases k with k | ⟨k, l⟩
    · exact ((add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)).trans_le ((h _).trans ((mo k).trans le_self_add))
    · rw [k]; exact (add_lt_add_iff_left _).mpr (by exact_mod_cast l)
  intro p q _ _
  simp only [nlp, decide_eq_true_eq]
  refine ⟨up, fun k => ?_⟩
  by_contra c
  have : (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) ∨ q = p := by
    rcases p with ⟨a, b⟩; rcases q with ⟨a', b'⟩; simp only [Prod.mk.injEq] at c ⊢; omega
  rcases this with l | rfl
  exacts [lt_asymm k (up l), lt_irrefl _ k]

theorem right_ov : Right nlp ov.{u} fun _ => True := right_nlp (ξ := fun a => ω * a) fun a => by rw [Nat.cast_succ, mul_add, mul_one]

theorem ov_lt (p : ℕ × ℕ) : ov.{u} p < ω * ω := by
  have : ov.{u} p < ω * ((p.1 + 1 : ℕ) : Ordinal.{u}) := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]; exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)
  exact this.trans (mul_lt_mul_of_pos_left (natCast_lt_omega0 _) omega0_pos)

theorem ov_surj {c : Ordinal.{u}} (h : c < ω * ω) : ∃ p, ov p = c := by
  obtain ⟨a, ha⟩ := lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt omega0_pos.ne').mp h)
  obtain ⟨b, hb⟩ := lt_omega0.mp (Ordinal.mod_lt c omega0_pos.ne')
  exact ⟨(a, b), by rw [ov, ← ha, ← hb]; exact Ordinal.div_add_mod c ω⟩

theorem ov_inj {p q : ℕ × ℕ} (h : ov.{u} p = ov q) : p = q := by
  have a := (right_ov.{u} p q trivial trivial).not.mpr h.not_lt
  have b := (right_ov.{u} q p trivial trivial).not.mpr h.not_gt
  rcases p with ⟨a, b⟩; rcases q with ⟨a', b'⟩
  simp only [nlp, decide_eq_true_eq, Prod.mk.injEq] at *; omega

/-! ### Sums -/

/-- Terms before a larger one are dropped. -/
def lnp (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.foldr (put nlp) []

/-- The comparison of the sums. -/
def leP (l l' : List (ℕ × ℕ)) : Bool := !ltG nlp (lnp l') (lnp l)

theorem lnp_spec {φ : ℕ × ℕ → Ordinal.{u}} (R : Right nlp φ fun _ => True) (l : List (ℕ × ℕ)) : sm φ (lnp l) = sm φ l ∧ Down nlp (lnp l) := by
  induction l with
  | nil => exact ⟨rfl, List.Pairwise.nil⟩
  | cons a l ih =>
    have e : lnp (a :: l) = put nlp a (lnp l) := rfl
    rw [e, sm_put R trivial fun _ _ => trivial, ih.1]
    exact ⟨rfl, down_put R trivial (fun _ _ => trivial) ih.2⟩

theorem leP_iff {φ : ℕ × ℕ → Ordinal.{u}} (R : Right nlp φ fun _ => True) (l l' : List (ℕ × ℕ)) : leP l l' = true ↔ sm φ l ≤ sm φ l' := by
  have := ltG_iff R (fun _ _ => trivial) (fun _ _ => trivial) (lnp_spec R l').2 (lnp_spec R l).2
  rw [(lnp_spec R l').1, (lnp_spec R l).1] at this
  rw [leP, ← not_lt, ← this]; simp

theorem smp_app {A : Type v} (φ : A → Ordinal.{u}) : ∀ l l' : List A, sm φ (l ++ l') = sm φ l + sm φ l'
  | [], _ => (zero_add _).symm
  | a :: l, l' => by rw [List.cons_append, sm, sm, smp_app φ l l', add_assoc]

/-- The names stay below this ordinal. -/
noncomputable def Wn : Ordinal.{u} := ω ^ ((ω : Ordinal.{u}) * ω)

theorem smp_low (l : List (ℕ × ℕ)) : sm ov.{u} l < Wn := sm_lt right_ov fun a _ => ov_lt a

/-- **Each ordinal below ω^(ω·ω) is a sum of powers with exponents ω·a + b.** -/
theorem exists_sm (z : Ordinal.{u}) : z < Wn → ∃ l, sm ov l = z := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro h
    by_cases z0 : z = 0
    · exact ⟨[], z0.symm⟩
    · have k := opow_log_le_self ω z0
      obtain ⟨p, hp⟩ := ov_surj ((lt_opow_iff_log_lt one_lt_omega0 z0).mp h)
      have e : ω ^ log ω z + (z - ω ^ log ω z) = z := Ordinal.add_sub_cancel_of_le k
      have l : z - ω ^ log ω z < z := by
        refine lt_of_le_of_ne (Ordinal.sub_le_self _ _) fun q => ?_
        rw [q] at e
        have := (absorb_iff (pw_pos (log ω z)).ne').mp e.le
        rw [log_opow one_lt_omega0] at this
        exact absurd ((opow_le_iff_le_log one_lt_omega0 z0).mp this) (not_le.mpr (lt_add_of_pos_right _ one_pos))
      obtain ⟨L, hL⟩ := ih _ l (l.trans h)
      exact ⟨p :: L, by rw [sm, hp, hL, e]⟩

theorem nlp_primrec : Primrec₂ nlp := by
  have a : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have b : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have c : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 := Primrec.fst.comp Primrec.snd
  have d : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec₂.mk (((Primrec.nat_lt.comp a c).or ((Primrec.eq.comp a c).and (Primrec.nat_lt.comp b d))).decide)

/-! ### Exponent 0 or a successor -/

theorem not_mk {ε : Ordinal.{u}} : ¬ Mk ε ↔ Order.IsSuccLimit ε := by
  rcases zero_or_succ_or_isSuccLimit ε with rfl | ⟨δ, rfl⟩ | h
  · exact iff_of_false (fun h => h (.inl rfl)) fun h => h.ne_bot rfl
  · exact iff_of_false (fun h => h (.inr ⟨δ, Order.succ_eq_add_one δ⟩)) fun h => h.isSuccPrelimit.succ_ne _ rfl
  · refine iff_of_true ?_ h
    rintro (rfl | ⟨δ, rfl⟩)
    exacts [h.ne_bot rfl, h.isSuccPrelimit.succ_ne δ (Order.succ_eq_add_one δ)]

/-- From c to a limit above it: at least ω. -/
theorem lim_step {c l : Ordinal.{u}} (h : c < l) (k : ¬ Mk l) : c + ω ≤ l := by
  have e : c + (l - c) = l := Ordinal.add_sub_cancel_of_le h.le
  rw [← e]
  refine (add_le_add_iff_left c).mpr ?_
  by_contra q
  obtain ⟨n, hn⟩ := lt_omega0.mp (not_le.mp q)
  rw [hn] at e
  cases n with
  | zero => rw [Nat.cast_zero, add_zero] at e; exact h.ne e
  | succ n => exact k (.inr ⟨c + n, by rw [← e, Nat.cast_succ, add_assoc]⟩)

theorem lim_add (c : Ordinal.{u}) : ¬ Mk (c + ω) := not_mk.mpr (isSuccLimit_add _ isSuccLimit_omega0)

/-! ### The embeddings -/

/-- **The embeddings**: 0 stays, each step by ω^ε goes to a step by ω^(h ε), h is increasing, h 0 = 0, h (ε+1) = h ε + 1, and limits go to limits. -/
def EmbN (g : Iio α → Iio β) : Prop := ∃ h : Ordinal.{u} → Ordinal.{u}, StrictMonoOn h {ε | ω ^ ε < α} ∧
  (∀ (x : Iio α) (ε : Ordinal.{u}) (H : (x : Ordinal.{u}) + ω ^ ε < α), (g ⟨x + ω ^ ε, H⟩ : Ordinal.{u}) = g x + ω ^ h ε) ∧
  (∀ o : Iio α, (o : Ordinal.{u}) = 0 → (g o : Ordinal.{u}) = 0) ∧ (1 < α → h 0 = 0) ∧ (∀ ε : Ordinal.{u}, ω ^ (ε + 1) < α → h (ε + 1) = h ε + 1) ∧
  ∀ ε : Ordinal.{u}, ω ^ ε < α → Mk (h ε) → Mk ε

theorem EmbN.scales {g : Iio α → Iio β} (h : EmbN g) : Scales g := by
  obtain ⟨h, h1, h2, -⟩ := h; exact ⟨h, h1, h2⟩

/-- **Replacing exponents**: ω·a + b by ξ a + b, with ξ 0 = 0, ξ (a+1) a limit at least ξ a + ω. -/
theorem exists_replaceN {ξ : ℕ → Ordinal.{u}} (x0 : ξ 0 = 0) (h : ∀ a, ξ a + ω ≤ ξ (a+1)) (hl : ∀ a, ¬ Mk (ξ (a+1))) :
    ∃ (γ : Ordinal.{u}) (g : Iio Wn.{u} → Iio γ), EmbN g ∧ ∀ l : List (ℕ × ℕ), (g ⟨sm ov l, smp_low l⟩ : Ordinal.{u}) = sm (fun p : ℕ × ℕ => ξ p.1 + p.2) l := by
  let φ : ℕ × ℕ → Ordinal.{u} := fun p => ξ p.1 + p.2
  have R : Right nlp φ fun _ => True := right_nlp h
  choose L hL using fun z : Iio Wn.{u} => exists_sm z.1 z.2
  obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := Set.range fun z : Iio Wn.{u} => sm φ (L z))
  have b (z) : sm φ (L z) < Order.succ B := Order.lt_succ_of_le (hB ⟨z, rfl⟩)
  have same {l l' : List (ℕ × ℕ)} (h : sm ov.{u} l = sm ov l') : sm φ l = sm φ l' :=
    le_antisymm ((leP_iff R _ _).mp ((leP_iff right_ov.{u} _ _).mpr h.le)) ((leP_iff R _ _).mp ((leP_iff right_ov.{u} _ _).mpr h.ge))
  have val (l : List (ℕ × ℕ)) : sm φ (L ⟨_, smp_low l⟩) = sm φ l := same (hL ⟨_, smp_low l⟩)
  classical
  let hh (ε : Ordinal.{u}) : Ordinal.{u} := if q : ∃ p, ov p = ε then φ q.choose else 0
  have hv (p : ℕ × ℕ) : hh (ov p) = φ p := by
    have q : ∃ p', ov.{u} p' = ov p := ⟨p, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos q, ov_inj q.choose_spec]
  have num {ε : Ordinal.{u}} (h : ω ^ ε < Wn) : ∃ p, ov p = ε := ov_surj ((opow_lt_opow_iff_right one_lt_omega0).mp h)
  refine ⟨Order.succ B, fun z => ⟨sm φ (L z), b z⟩, ⟨hh, ?_, ?_, ?_, ?_, ?_, ?_⟩, val⟩
  · intro ε hε δ hδ l
    obtain ⟨p, rfl⟩ := num hε; obtain ⟨q, rfl⟩ := num hδ
    rw [hv, hv]; exact (R _ _ trivial trivial).mp ((right_ov _ _ trivial trivial).mpr l)
  · intro x ε k
    obtain ⟨p, rfl⟩ := num (step_small k)
    have e : (x : Ordinal.{u}) + ω ^ ov.{u} p = sm ov (L x ++ [p]) := by rw [smp_app, hL]; simp [sm]
    change sm φ (L _) = sm φ (L x) + ω ^ hh _
    rw [hv, same ((hL _).trans e), smp_app]; simp [sm]
  · intro o ho
    change sm φ (L o) = 0
    have : sm φ (L o) = sm φ [] := same ((hL o).trans ho)
    rw [this]; rfl
  · intro _
    have : (0 : Ordinal.{u}) = ov (0, 0) := by simp [ov]
    rw [this, hv]; simp [φ, x0, ov]
  · intro ε k
    obtain ⟨⟨a, b⟩, rfl⟩ := num (lt_of_le_of_lt ((opow_le_opow_iff_right one_lt_omega0).mpr le_self_add) k)
    have : ov.{u} (a, b) + 1 = ov (a, b+1) := by simp [ov, add_assoc]
    rw [this, hv, hv]; simp [φ, add_assoc]
  · intro ε k m
    obtain ⟨⟨a, b⟩, rfl⟩ := num k
    rw [hv] at m
    rcases b with _ | b
    · rcases a with _ | a
      · exact .inl (by simp [ov])
      · exact absurd (by simpa [φ] using m) (hl a)
    · exact .inr ⟨ov (a, b), by simp [ov, add_assoc]⟩

#print axioms exists_replaceN
#print axioms exists_sm

end LogicUnity.CrossRepo.MainBenchEnx

import LogicUnity.CrossRepo.RoadCrossRootMainBenchRpcTyp

/-!
# A second closure

Without the cuts the closed sets are not the only good class. `Fam α` consists of the finite closed sets with 0 and of the sets {0, w, w·2, w·4} for the powers w = ω^e.

* `two_inter`: kept by intersections. `two_hull`: so every finite set has a least set of the family around it. `two_emb`: kept by embeddings. `two_det`: all its members are determined.
* `two_smaller`: {0, 1, 2, 4} is in the family. **So the hull of {0, 4} there is smaller than the closed hull, which contains 3.** The closure `Cl` is neither the only one nor the least one with these properties.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb Right sm_lt)
open LogicUnity.CrossRepo.MainMeasMov

set_option autoImplicit false
universe u

variable {α β : Ordinal.{u}}

/-- The points 0, w, w·2, w·4, w = ω^e. -/
def Quad (e : Ordinal.{u}) : Set (Iio α) := {x | (x : Ordinal.{u}) = 0 ∨ (x : Ordinal.{u}) = ω ^ e ∨ (x : Ordinal.{u}) = ω ^ e + ω ^ e ∨ (x : Ordinal.{u}) = ω ^ e + ω ^ e + (ω ^ e + ω ^ e)}

/-- **The second family.** -/
def Fam (α : Ordinal.{u}) (A : Set (Iio α)) : Prop := (A.Finite ∧ (∀ x : Iio α, (x : Ordinal.{u}) = 0 → x ∈ A) ∧ Cl A) ∨ ∃ e : Ordinal.{u}, ω ^ e + ω ^ e + (ω ^ e + ω ^ e) < α ∧ A = Quad e

section
variable (e : Ordinal.{u})

theorem log_pw (r : Ordinal.{u}) (h : r < ω ^ e * ω) : log ω (ω ^ e + r) = e := by
  refine (log_eq_iff one_lt_omega0 (ne_of_gt ((pw_pos e).trans_le le_self_add)) e).mpr ⟨le_self_add, ?_⟩
  rw [opow_add, opow_one]
  have p : IsPrincipal (· + ·) (ω ^ e * ω) := by
    have := isPrincipal_add_omega0_opow (e + 1)
    rwa [opow_add, opow_one] at this
  refine p ?_ h
  calc ω ^ e = ω ^ e * 1 := (mul_one _).symm
    _ < _ := (mul_lt_mul_iff_right₀ (pw_pos e)).mpr one_lt_omega0

theorem few_lt : ω ^ e < ω ^ e * ω ∧ ω ^ e + ω ^ e < ω ^ e * ω ∧ ω ^ e + (ω ^ e + ω ^ e) < ω ^ e * ω := by
  have p : IsPrincipal (· + ·) (ω ^ e * ω) := by
    have := isPrincipal_add_omega0_opow (e + 1)
    rwa [opow_add, opow_one] at this
  have h : ω ^ e < ω ^ e * ω := by
    calc ω ^ e = ω ^ e * 1 := (mul_one _).symm
      _ < _ := (mul_lt_mul_iff_right₀ (pw_pos e)).mpr one_lt_omega0
  exact ⟨h, p h h, p h (p h h)⟩

theorem log1 : log ω (ω ^ e) = e := log_opow one_lt_omega0 e
theorem log2 : log ω (ω ^ e + ω ^ e) = e := log_pw e _ (few_lt e).1
theorem log3 : log ω (ω ^ e + (ω ^ e + ω ^ e)) = e := log_pw e _ (few_lt e).2.1
theorem log4 : log ω (ω ^ e + ω ^ e + (ω ^ e + ω ^ e)) = e := by rw [add_assoc]; exact log_pw e _ (few_lt e).2.2

theorem st0 {y : Ordinal.{u}} (h : log ω y = e) : stp 0 y = ω ^ e := by rw [stp, zero_add, Ordinal.sub_zero, h]
theorem st12 : stp (ω ^ e) (ω ^ e + ω ^ e) = ω ^ e + ω ^ e := stp_pw _ _
theorem st14 : stp (ω ^ e) (ω ^ e + ω ^ e + (ω ^ e + ω ^ e)) = ω ^ e + ω ^ e := by rw [stp, add_assoc, Ordinal.add_sub_cancel, log3]

theorem lt12 : ω ^ e < ω ^ e + ω ^ e := lt_add_pw _ _
theorem lt24 : ω ^ e + ω ^ e < ω ^ e + ω ^ e + (ω ^ e + ω ^ e) := lt_add_of_pos_right _ ((pw_pos e).trans (lt12 e))

end

theorem quad_finite (e : Ordinal.{u}) : (Quad e : Set (Iio α)).Finite := by
  have : (Quad e : Set (Iio α)) = Subtype.val ⁻¹' ({0, ω ^ e, ω ^ e + ω ^ e, ω ^ e + ω ^ e + (ω ^ e + ω ^ e)} : Set Ordinal.{u}) := by ext x; simp [Quad]
  rw [this]; exact Set.Finite.preimage Subtype.val_injective.injOn (Set.toFinite _)

/-- With 0 and w·4 a closed set contains all of the four points. Otherwise the common part is closed. -/
theorem quad_cl {e : Ordinal.{u}} {B : Set (Iio α)} (z : ∀ x : Iio α, (x : Ordinal.{u}) = 0 → x ∈ B) (cB : Cl B) : Quad e ∩ B = Quad e ∨ Cl (Quad e ∩ B) := by
  have B0 (x : Iio α) : (⟨0, Set.mem_Iio.mpr (zero_le.trans_lt (show (x : Ordinal.{u}) < α from x.2))⟩ : Iio α) ∈ B := z _ rfl
  by_cases h : ∃ y ∈ B, (y : Ordinal.{u}) = ω ^ e + ω ^ e + (ω ^ e + ω ^ e)
  · left
    refine inter_eq_left.mpr ?_
    obtain ⟨y, hy, ey⟩ := h
    have p1 : (⟨0, Set.mem_Iio.mpr (zero_le.trans_lt (show (y : Ordinal.{u}) < α from y.2))⟩ : Iio α) < y := Subtype.coe_lt_coe.mp (show (0 : Ordinal.{u}) < y by rw [ey]; exact (pw_pos e).trans ((lt12 e).trans (lt24 e)))
    have m1 := cl_iff.mp cB _ (B0 y) y hy p1
    have e1 : stp 0 (y : Ordinal.{u}) = ω ^ e := st0 e (by rw [ey, log4])
    have p2 : (⟨stp 0 y, (stp_le p1).trans_lt y.2⟩ : Iio α) < y := Subtype.coe_lt_coe.mp (show stp 0 (y : Ordinal.{u}) < y by rw [e1, ey]; exact (lt12 e).trans (lt24 e))
    have m2 := cl_iff.mp cB _ m1 y hy p2
    rintro x (h | h | h | h)
    · exact z x h
    · convert m1; rw [h]; exact e1.symm
    · convert m2; rw [h]; change _ = stp (stp 0 y) y; rw [e1, ey, st14]
    · rwa [show x = y from Subtype.ext (h.trans ey.symm)]
  · right
    refine cl_iff.mpr fun x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ l => ⟨?_, cl_iff.mp cB x hx' y hy' l⟩
    have l' : (x : Ordinal.{u}) < y := l
    have a0 := pw_pos e
    have a1 := lt12 e
    have a2 := lt24 e
    change stp x y = 0 ∨ stp x y = _ ∨ stp x y = _ ∨ stp x y = _
    rcases hy with k | k | k | k
    · rw [k] at l'; exact absurd l' (not_lt.mpr zero_le)
    · rcases hx with q | q | q | q <;> rw [q, k] at l' ⊢
      · right; left; exact st0 e (log1 e)
      · exact absurd l' (lt_irrefl _)
      · exact absurd l' a1.not_gt
      · exact absurd l' (a1.trans a2).not_gt
    · rcases hx with q | q | q | q <;> rw [q, k] at l' ⊢
      · right; left; exact st0 e (log2 e)
      · right; right; left; exact st12 e
      · exact absurd l' (lt_irrefl _)
      · exact absurd l' a2.not_gt
    · exact absurd ⟨y, hy', k⟩ h

/-- **Kept by intersections.** -/
theorem two_inter {A B : Set (Iio α)} (hA : Fam α A) (hB : Fam α B) : Fam α (A ∩ B) := by
  have mix {A B : Set (Iio α)} (hA : A.Finite ∧ (∀ x : Iio α, (x : Ordinal.{u}) = 0 → x ∈ A) ∧ Cl A) {e : Ordinal.{u}} (l : ω ^ e + ω ^ e + (ω ^ e + ω ^ e) < α) (hB : B = Quad e) : Fam α (B ∩ A) := by
    subst hB
    rcases quad_cl (e := e) hA.2.1 hA.2.2 with h | h
    · exact Or.inr ⟨e, l, h⟩
    · exact Or.inl ⟨(quad_finite e).inter_of_left _, fun x hx => ⟨Or.inl hx, hA.2.1 x hx⟩, h⟩
  rcases hA with hA | ⟨e, l, rfl⟩
  · rcases hB with hB | ⟨e, l, hB⟩
    · refine Or.inl ⟨hA.1.inter_of_left _, fun x hx => ⟨hA.2.1 x hx, hB.2.1 x hx⟩, ?_⟩
      rw [← sInter_pair]
      exact cl_inter fun S hS => by rcases hS with rfl | rfl; exacts [hA.2.2, hB.2.2]
    · rw [inter_comm]; exact mix hA l hB
  · rcases hB with hB | ⟨e', l', rfl⟩
    · exact mix hB l rfl
    · rcases eq_or_ne e e' with rfl | ne
      · rw [inter_self]; exact Or.inr ⟨e, l, rfl⟩
      · refine Or.inl ⟨(quad_finite e).inter_of_left _, fun x hx => ⟨Or.inl hx, Or.inl hx⟩, ?_⟩
        have lg {e : Ordinal.{u}} {x : Iio α} (hx : x ∈ Quad e) (q : (x : Ordinal.{u}) ≠ 0) : log ω (x : Ordinal.{u}) = e := by
          rcases hx with h | h | h | h
          · exact absurd h q
          all_goals rw [h]
          exacts [log1 e, log2 e, log4 e]
        have z (x : Iio α) (hx : x ∈ (Quad e ∩ Quad e' : Set (Iio α))) : (x : Ordinal.{u}) = 0 := by
          by_contra q; exact ne ((lg hx.1 q).symm.trans (lg hx.2 q))
        intro x hx y hy l
        have : (x : Ordinal.{u}) < y := l
        rw [z x hx, z y hy] at this; exact absurd this (lt_irrefl _)

/-- **Finite hulls**, in every world: a least member around each finite set. -/
theorem two_hull {F : Set (Iio α)} (hF : F.Finite) : ∃ A, Fam α A ∧ A.Finite ∧ F ⊆ A ∧ ∀ B, Fam α B → F ⊆ B → A ⊆ B := by
  have fin {A : Set (Iio α)} (h : Fam α A) : A.Finite := by
    rcases h with h | ⟨e, -, rfl⟩
    exacts [h.1, quad_finite e]
  obtain ⟨A0, h1, h2, h3, -⟩ := exists_hullE strictMono_id hF
  have ex : ∃ k, ∃ A, Fam α A ∧ F ⊆ A ∧ A.ncard = k := ⟨_, A0, Or.inl ⟨h1, h2.2.1, h2.1⟩, h3, rfl⟩
  classical
  obtain ⟨A, a1, a2, a3⟩ := Nat.find_spec ex
  refine ⟨A, a1, fin a1, a2, fun B b1 b2 => ?_⟩
  have := Nat.find_min' ex ⟨A ∩ B, two_inter a1 b1, subset_inter a2 b2, rfl⟩
  rw [← a3] at this
  exact inter_eq_left.mp (Set.eq_of_subset_of_ncard_le inter_subset_left this (fin a1))

/-- **Kept by embeddings.** -/
theorem two_emb {g : Iio α → Iio β} (hg : Emb0 α β g) {A : Set (Iio α)} (ne : A.Nonempty) (hA : Fam α A) : Fam β (g '' A) := by
  rcases hA with ⟨h1, h2, h3⟩ | ⟨e, l, rfl⟩
  · have E : (rep.{u} id).Emb α β g := ⟨hg.1, hg.2, fun x y h => congrArg (fun z : Iio α => (g z : Ordinal.{u})) (Subtype.ext h), fun y _ => ⟨y, rfl⟩⟩
    have cA : ClS id A := ⟨h3, h2, fun x y h hy => by rwa [show x = y from Subtype.ext h]⟩
    have := (emb_closed strictMono_id E h1 cA).1 ne
    exact Or.inl ⟨h1.image g, this.2.1, this.1⟩
  · obtain ⟨⟨h, -, h2⟩, h0⟩ := hg
    have p1 : 0 + ω ^ e < α := by rw [zero_add]; exact ((lt12 e).trans (lt24 e)).trans l
    have p2 : ω ^ e + ω ^ e < α := (lt24 e).trans l
    have l' := l
    rw [← add_assoc] at l'
    have p3 : ω ^ e + ω ^ e + ω ^ e < α := (lt_add_pw _ e).trans l'
    have p0 : 0 < α := zero_le.trans_lt p1
    have g0 : (g ⟨0, p0⟩ : Ordinal.{u}) = 0 := h0 _ rfl
    have g1 : (g ⟨ω ^ e, by rwa [zero_add] at p1⟩ : Ordinal.{u}) = ω ^ h e := by
      have := h2 ⟨0, p0⟩ e p1
      rw [g0] at this
      refine Eq.trans ?_ (this.trans (zero_add _))
      congr 2; exact Subtype.ext (zero_add _).symm
    have g2 : (g ⟨ω ^ e + ω ^ e, p2⟩ : Ordinal.{u}) = ω ^ h e + ω ^ h e := (h2 ⟨ω ^ e, by rwa [zero_add] at p1⟩ e p2).trans (by rw [g1])
    have g3 : (g ⟨ω ^ e + ω ^ e + ω ^ e, p3⟩ : Ordinal.{u}) = ω ^ h e + ω ^ h e + ω ^ h e := (h2 ⟨ω ^ e + ω ^ e, p2⟩ e p3).trans (by rw [g2])
    have g4 : (g ⟨ω ^ e + ω ^ e + (ω ^ e + ω ^ e), l⟩ : Ordinal.{u}) = ω ^ h e + ω ^ h e + (ω ^ h e + ω ^ h e) := by
      have := h2 ⟨ω ^ e + ω ^ e + ω ^ e, p3⟩ e l'
      rw [g3] at this
      refine Eq.trans ?_ (this.trans (add_assoc _ _ _))
      congr 2; exact Subtype.ext (add_assoc _ _ _).symm
    refine Or.inr ⟨h e, by rw [← g4]; exact (g _).2, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx | hx | hx | hx, rfl⟩
      · left; exact h0 x hx
      · right; left; rw [← g1]; congr 2; exact Subtype.ext hx
      · right; right; left; rw [← g2]; congr 2; exact Subtype.ext hx
      · right; right; right; rw [← g4]; congr 2; exact Subtype.ext hx
    · rintro (hy | hy | hy | hy)
      · exact ⟨_, Or.inl rfl, Subtype.ext (g0.trans hy.symm)⟩
      · exact ⟨_, Or.inr (Or.inl rfl), Subtype.ext (g1.trans hy.symm)⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), Subtype.ext (g2.trans hy.symm)⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), Subtype.ext (g4.trans hy.symm)⟩

/-- **All members are determined**, listed in increasing order. -/
theorem two_det {A : Set (Iio α)} (hA : Fam α A) : ∃ (n : ℕ) (c : Fin n → Iio α), StrictMono c ∧ Set.range c = A ∧ Determined c := by
  rcases hA with ⟨h1, h2, h3⟩ | ⟨e, l, rfl⟩
  · obtain ⟨n, c, hc, rfl⟩ := exists_tuple h1
    obtain ⟨ε, sc⟩ := (cl_steps hc).mp h3
    refine ⟨n, c, hc, rfl, det_of_steps (fun i hi => ?_) sc⟩
    obtain ⟨j, hj⟩ := h2 ⟨0, Set.mem_Iio.mpr (zero_le.trans_lt (show (c i : Ordinal.{u}) < α from (c i).2))⟩ rfl
    have : c i ≤ c j := hc.monotone (Fin.mk_le_mk.mpr (by rw [hi]; exact Nat.zero_le _))
    have : (c i : Ordinal.{u}) ≤ c j := this
    rw [hj] at this; exact le_antisymm this zero_le
  · have a0 := pw_pos e
    have a1 := lt12 e
    have a2 := lt24 e
    let c : Fin 4 → Iio α := ![⟨0, Set.mem_Iio.mpr (a0.trans (a1.trans (a2.trans l)))⟩, ⟨ω ^ e, Set.mem_Iio.mpr (a1.trans (a2.trans l))⟩, ⟨ω ^ e + ω ^ e, Set.mem_Iio.mpr (a2.trans l)⟩, ⟨_, l⟩]
    have hc : StrictMono c := Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i <;> [exact a0; exact a1; exact a2]
    refine ⟨4, c, hc, ?_, fun β d T => ?_⟩
    · ext x
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (h | h | h | h)
        exacts [⟨0, Subtype.ext h.symm⟩, ⟨1, Subtype.ext h.symm⟩, ⟨2, Subtype.ext h.symm⟩, ⟨3, Subtype.ext h.symm⟩]
    · have hd : StrictMono d := fun i j h => (T.lt i j).mp (hc h)
      have d0 : (d 0 : Ordinal.{u}) = 0 := (T.zero 0).mp rfl
      obtain ⟨p, e1⟩ := tight_iff.mp ((T.tight 0 1).mp (tight_iff.mpr ⟨e, (zero_add _).symm⟩))
      obtain ⟨q, e2⟩ := tight_iff.mp ((T.tight 1 2).mp (tight_iff.mpr ⟨e, rfl⟩))
      rw [d0, zero_add] at e1
      have ez (i j k l : Fin 4) (h : i ≤ j) (h' : k ≤ l) : ((c j : Ordinal.{u}) - c i ≤ c l - c k) ↔ (d j : Ordinal.{u}) - d i ≤ d l - d k := by
        rw [← easier_iff (hc.monotone h) (hc.monotone h'), ← easier_iff (hd.monotone h) (hd.monotone h')]; exact T.easier i j k l h h'
      have eq (i j k l : Fin 4) (h : i ≤ j) (h' : k ≤ l) (s : (c j : Ordinal.{u}) - c i = c l - c k) : (d j : Ordinal.{u}) - d i = d l - d k :=
        le_antisymm ((ez i j k l h h').mp s.le) ((ez k l i j h' h).mp s.ge)
      have s1 := eq 0 1 1 2 (by decide) (by decide) (show ω ^ e - 0 = ω ^ e + ω ^ e - ω ^ e by rw [Ordinal.sub_zero, Ordinal.add_sub_cancel])
      have s2 := eq 0 2 2 3 (by decide) (by decide) (show ω ^ e + ω ^ e - 0 = ω ^ e + ω ^ e + (ω ^ e + ω ^ e) - (ω ^ e + ω ^ e) by rw [Ordinal.sub_zero, Ordinal.add_sub_cancel])
      rw [d0, Ordinal.sub_zero, e2, Ordinal.add_sub_cancel, e1] at s1
      rw [← s1, e1] at e2
      have e3 : (d 3 : Ordinal.{u}) = ω ^ p + ω ^ p + (ω ^ p + ω ^ p) := by
        rw [d0, Ordinal.sub_zero] at s2
        have := Ordinal.add_sub_cancel_of_le (show (d 2 : Ordinal.{u}) ≤ d 3 from hd.monotone (by decide))
        rw [← s2, e2] at this; exact this.symm
      obtain ⟨h, h', hh, hh', k, -⟩ := join_exp 0 1 (ε := fun _ => e) (η := fun _ => p) (fun _ _ _ _ => by simp) (fun _ _ => by simp) (fun _ _ k => absurd k (not_lt.mpr zero_le))
      have k : h e = h' p := k 0 (by omega)
      obtain ⟨γ, w, w'⟩ := two_worlds α β (lift h) (lift h')
      refine ⟨γ, _, _, lift_emb0 hh w, lift_emb0 hh' w', fun i => Subtype.ext ?_⟩
      change lift h (c i) = lift h' (d i)
      fin_cases i
      · change lift h 0 = lift h' (d 0); rw [d0, lift_zero hh, lift_zero hh']
      · change lift h (ω ^ e) = lift h' (d 1); rw [e1, lift_pw hh, lift_pw hh', k]
      · change lift h (ω ^ e + ω ^ e) = lift h' (d 2); rw [e2, lift_add hh, lift_add hh', lift_pw hh, lift_pw hh', k]
      · change lift h (ω ^ e + ω ^ e + (ω ^ e + ω ^ e)) = lift h' (d 3); rw [e3]; simp only [lift_add hh, lift_add hh', lift_pw hh, lift_pw hh', k]

/-- **The hull of {0, 4} is smaller in the second family**: it has not the point 3, which lies in every closed set with 0 and 4. The world is ω. -/
theorem two_smaller : ∃ A : Set (Iio (ω : Ordinal.{u})), Fam ω A ∧ (∃ x ∈ A, (x : Ordinal.{u}) = 0) ∧ (∃ x ∈ A, (x : Ordinal.{u}) = 4) ∧ (∀ x ∈ A, (x : Ordinal.{u}) ≠ 3) ∧
    ∀ B : Set (Iio (ω : Ordinal.{u})), Cl B → (∃ x ∈ B, (x : Ordinal.{u}) = 0) → (∃ x ∈ B, (x : Ordinal.{u}) = 4) → ∃ x ∈ B, (x : Ordinal.{u}) = 3 := by
  have n4 : (ω : Ordinal.{u}) ^ (0 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u}) + (ω ^ (0 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u})) = 4 := by rw [opow_zero]; norm_num
  have l4 : (4 : Ordinal.{u}) < ω := natCast_lt_omega0 4
  refine ⟨Quad 0, Or.inr ⟨0, by rw [n4]; exact l4, rfl⟩, ⟨⟨0, Set.mem_Iio.mpr omega0_pos⟩, Or.inl rfl, rfl⟩, ⟨⟨4, Set.mem_Iio.mpr l4⟩, Or.inr (Or.inr (Or.inr n4.symm)), rfl⟩, ?_, ?_⟩
  · rintro x (h | h | h | h) k <;> rw [k] at h
    · exact absurd h (by norm_num)
    · rw [opow_zero] at h; exact absurd h (by norm_num)
    · rw [opow_zero] at h; exact absurd h (by norm_num)
    · rw [n4] at h; exact absurd h (by norm_num)
  · rintro B cB ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
    have step (k : ℕ) (hk : k < 4) (m : ∃ x ∈ B, (x : Ordinal.{u}) = k) : ∃ x ∈ B, (x : Ordinal.{u}) = (k + 1 : ℕ) := by
      obtain ⟨x, hx, ex⟩ := m
      have ey : (y : Ordinal.{u}) = ((4 : ℕ) : Ordinal.{u}) := ey
      have l : x < y := Subtype.coe_lt_coe.mp (by rw [ex, ey]; exact_mod_cast hk)
      refine ⟨_, cl_iff.mp cB x hx y hy l, ?_⟩
      change stp x y = _
      obtain ⟨r, hr⟩ : ∃ r : ℕ, 4 = k + (1 + r) := ⟨3 - k, by omega⟩
      have d : (y : Ordinal.{u}) - x = ((1 + r : ℕ) : Ordinal.{u}) := by rw [ex, ey, hr, Nat.cast_add, Ordinal.add_sub_cancel]
      rw [stp, d, ex]
      have : log ω (((1 + r : ℕ) : Ordinal.{u})) = 0 := log_eq_zero (natCast_lt_omega0 _)
      rw [this, opow_zero, Nat.cast_add, Nat.cast_one]
    exact step 2 (by omega) (step 1 (by omega) (step 0 (by omega) ⟨x, hx, by rw [ex]; simp⟩))

end LogicUnity.CrossRepo.MainBenchMrp

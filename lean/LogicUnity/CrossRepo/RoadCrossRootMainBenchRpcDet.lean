import LogicUnity.CrossRepo.RoadCrossRootMainBenchRpcTyp
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpAct

/-!
# With a named map: is a closed tuple determined?

The type now also says for which points S x = y and which points are values of S (`TypeEqS`); the embeddings are those of `rep S`.

* `mul_det`: **for S x = ω·x every closed tuple is determined.** More: every tuple from 0 with tight steps in which each exponent except 0 is named once (`Named`).
* `mul_other`: {0, 1, ω, ω², ω² + ω} is determined and not closed: ω + 1 is missing.
* `add_undet`: **for S x = β + x, every β > 0, some closed tuples are not determined**, in all worlds above ω^(e+2) + ω^(e+1), e = log β.
* `sq_undet`: for S x = ω²·x the closed pairs (0, 1) and (0, ω) have one type and do not meet, in all worlds above ω.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb Right sm_lt)
open LogicUnity.CrossRepo.MainMeasMov

set_option autoImplicit false
universe u

section
variable {α β : Ordinal.{u}} {n : ℕ}

/-- **One type, with the map S.** -/
structure TypeEqS (S : Ordinal.{u} → Ordinal.{u}) (c : Fin n → Iio α) (d : Fin n → Iio β) : Prop extends TypeEq c d where
  map : ∀ i j, S (c i) = c j ↔ S (d i) = d j
  val : ∀ i, (∃ z, S z = c i) ↔ ∃ z, S z = d i

/-- The embeddings of `rep S`. -/
def EmbS (S : Ordinal.{u} → Ordinal.{u}) (α γ : Ordinal.{u}) (g : Iio α → Iio γ) : Prop := (rep S).Emb α γ g

/-- **Determined, with the map S.** -/
def DeterminedS (S : Ordinal.{u} → Ordinal.{u}) (c : Fin n → Iio α) : Prop := ∀ (β : Ordinal.{u}) (d : Fin n → Iio β), TypeEqS S c d → Meet (EmbS S) c d

/-! ### Last exponents and multiples of ω -/

theorem last_exp {p q a b : Ordinal.{u}} (h : p + ω ^ a = q + ω ^ b) : a = b := by
  have key {p q a b : Ordinal.{u}} (h : p + ω ^ a = q + ω ^ b) (l : p ≤ q) : a = b := by
    rw [← Ordinal.add_sub_cancel_of_le l, add_assoc, add_right_inj] at h
    refine le_antisymm (not_lt.mp fun k => ?_) ((opow_le_opow_iff_right one_lt_omega0).mp (h ▸ le_add_self))
    have r : q - p < ω ^ a := by rw [h]; exact lt_add_pw _ _
    have : q - p + ω ^ b < ω ^ a := isPrincipal_add_omega0_opow a r ((opow_lt_opow_iff_right one_lt_omega0).mpr k)
    rw [← h] at this; exact lt_irrefl _ this
  rcases le_total p q with l | l
  exacts [key h l, (key h.symm l).symm]

theorem om_pw (x e : Ordinal.{u}) : ω * (x + ω ^ e) = ω * x + ω ^ (1 + e) := by rw [mul_add, opow_add, opow_one]

/-- The multiples of ω. -/
theorem om_val (x e : Ordinal.{u}) : (∃ z, ω * z = x + ω ^ e) ↔ e ≠ 0 := by
  constructor
  · rintro ⟨z, h⟩ rfl
    rw [opow_zero] at h
    have e := Ordinal.div_add_mod x ω
    obtain ⟨m, hm⟩ := lt_omega0.mp (Ordinal.mod_lt x omega0_ne_zero)
    rw [← e, hm, add_assoc] at h
    have a := congrArg (· % ω) h
    simp only [Ordinal.mul_add_mod_self, Ordinal.mul_mod] at a
    rw [show ((m : Ordinal.{u}) + 1) = ((m + 1 : ℕ) : Ordinal.{u}) by push_cast; rfl, Ordinal.mod_eq_of_lt (natCast_lt_omega0 _)] at a
    exact absurd a.symm (by exact_mod_cast Nat.succ_ne_zero m)
  · intro h
    have e1 : 1 + (e - 1) = e := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr h)
    refine ⟨x / ω + ω ^ (e - 1), ?_⟩
    rw [om_pw, e1]
    conv_rhs => rw [← Ordinal.div_add_mod x ω, add_assoc]
    congr 1
    exact (pw_absorb (γ := 1) (by rw [opow_one]; exact Ordinal.mod_lt x omega0_ne_zero) (opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.mpr h))).symm

theorem one_add_fin {e : Ordinal.{u}} (h : 1 + e < ω) : e < 1 + e := by
  obtain ⟨m, rfl⟩ := lt_omega0.mp (lt_of_le_of_lt le_add_self h)
  exact_mod_cast (by omega : m < 1 + m)

/-! ### ξ ↦ ω·ξ -/

/-- **Each exponent ε i ≠ 0 is named**: some step with this exponent ends at ω·x for a point x of the tuple. -/
def Named (c : Fin n → Iio α) (ε : ℕ → Ordinal.{u}) : Prop := ∀ i < n - 1, ε i ≠ 0 → ∃ (k j : ℕ) (hk : k + 1 < n) (hj : j + 1 < n), ε j = ε i ∧ ω * (c ⟨k+1, hk⟩ : Ordinal.{u}) = c ⟨j+1, hj⟩

theorem cl_named {c : Fin n → Iio α} {ε : ℕ → Ordinal.{u}} (sc : Steps c ε) (cl : ClS (fun x : Ordinal.{u} => ω * x) (Set.range c)) : Named c ε := by
  intro i hi ne
  have hj : i + 1 < n := by omega
  obtain ⟨z, hz⟩ := (om_val (c ⟨i, by omega⟩ : Ordinal.{u}) (ε i)).mpr ne
  rw [← sc i hj] at hz
  have lz : z < α := (mulS.le_apply.trans_eq hz).trans_lt (c _).2
  obtain ⟨⟨l, hl⟩, el⟩ := cl.2.2 ⟨z, lz⟩ _ hz ⟨_, rfl⟩
  have el' : (c ⟨l, hl⟩ : Ordinal.{u}) = z := congrArg Subtype.val el
  obtain ⟨m, e0⟩ := cl.2.1 ⟨0, Set.mem_Iio.mpr (zero_le.trans_lt lz)⟩ rfl
  rcases l with _ | l
  · exfalso
    have : (c ⟨0, hl⟩ : Ordinal.{u}) ≤ c m := sc.mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    rw [el', e0] at this
    have z0 : z = 0 := le_antisymm this zero_le
    rw [z0, mul_zero, sc i hj] at hz
    exact absurd hz (ne_of_lt ((pw_pos _).trans_le le_add_self))
  · exact ⟨l, i, hl, hj, rfl, by rw [el', hz]⟩

/-- **The finite exponents are determined by the type.** -/
theorem exp_fix {c : Fin n → Iio α} {d : Fin n → Iio β} {ε η : ℕ → Ordinal.{u}} (sc : Steps c ε) (sd : Steps d η) (le : ∀ i < n - 1, ∀ j < n - 1, (ε i ≤ ε j ↔ η i ≤ η j))
    (T : TypeEqS (fun x : Ordinal.{u} => ω * x) c d) (N : Named c ε) : ∀ e : Ordinal.{u}, ∀ i < n - 1, ε i = e → (ω ≤ ε i ↔ ω ≤ η i) ∧ (ε i < ω → η i = ε i) := by
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro i hi ei
    by_cases z : ε i = 0
    · have a : ¬ ∃ z, ω * z = (c ⟨i+1, by omega⟩ : Ordinal.{u}) := by rw [sc i (by omega), om_val]; exact fun h => h z
      have b : ¬ ∃ z, ω * z = (d ⟨i+1, by omega⟩ : Ordinal.{u}) := fun h => a ((T.val _).mpr h)
      rw [sd i (by omega), om_val, not_not] at b
      rw [z, b]; exact ⟨Iff.rfl, fun _ => rfl⟩
    · obtain ⟨k, j, hk, hj, e1, e2⟩ := N i hi z
      have e3 : ω * (d ⟨k+1, hk⟩ : Ordinal.{u}) = d ⟨j+1, hj⟩ := (T.map _ _).mp e2
      rw [sc k hk, sc j hj, om_pw] at e2
      rw [sd k hk, sd j hj, om_pw] at e3
      have e2 := last_exp e2
      have e3 := last_exp e3
      have same {a b : ℕ} (ha : a < n - 1) (hb : b < n - 1) (h : ε a = ε b) : η a = η b := le_antisymm ((le a ha b hb).mp h.le) ((le b hb a ha).mp h.ge)
      have ej : η j = η i := same (by omega) hi e1
      rw [e1] at e2; rw [ej] at e3
      rcases lt_or_ge (ε i) ω with l | l
      · have lt : ε k < ε i := by have := one_add_fin (e := ε k) (by rw [e2]; exact l); rwa [e2] at this
        obtain ⟨-, h⟩ := ih (ε k) (ei ▸ lt) k (by omega) rfl
        have h := h (lt.trans l)
        have : η i = ε i := by rw [← e3, h, e2]
        exact ⟨by rw [this], fun _ => this⟩
      · have big : ω ≤ ε k := by
          by_contra q
          obtain ⟨m, hm⟩ := lt_omega0.mp (not_le.mp q)
          rw [hm] at e2
          have : (1 + (m : Ordinal.{u})) < ω := by exact_mod_cast natCast_lt_omega0 (1 + m)
          rw [e2] at this; exact absurd l (not_le.mpr this)
        rw [one_add_of_omega0_le big] at e2
        have ek := same (a := k) (by omega) hi e2
        rw [ek] at e3
        have : ω ≤ η i := by
          by_contra q
          have := one_add_fin (e := η i) (by rw [e3]; exact not_le.mp q)
          rw [e3] at this; exact lt_irrefl _ this
        exact ⟨iff_of_true l this, fun h => absurd l (not_le.mpr h)⟩

theorem lift_embM {K : Ordinal.{u} → Ordinal.{u}} (hK : StrictMono K) (fx : ∀ e < ω, K e = e) (hg : ∀ x : Iio α, lift K x < β) :
    EmbS (fun x : Ordinal.{u} => ω * x) α β fun x : Iio α => (⟨lift K x, hg x⟩ : Iio β) := by
  have := lift_emb (α := α) (β := β) bs_strict hK (fun e => ?_) (fun e h => ?_) hg
  · rw [mvo_mul] at this; exact this
  · rcases lt_or_ge e ω with l | l
    · obtain ⟨m, rfl⟩ := lt_omega0.mp l
      rw [fx _ l, bar_nat, fx _ (natCast_lt_omega0 _)]
    · rw [bar_big _ l, bar_big _ (l.trans hK.le_apply)]
  · rw [bs_zero] at h ⊢
    rintro rfl; exact h (fx 0 omega0_pos)

/-- **A tuple with tight steps in which the exponents are named is determined.** -/
theorem named_det {c : Fin n → Iio α} {ε : ℕ → Ordinal.{u}} (c0 : ∀ i : Fin n, i.val = 0 → (c i : Ordinal.{u}) = 0) (sc : Steps c ε) (N : Named c ε) : DeterminedS (fun x : Ordinal.{u} => ω * x) c := by
  intro β d T
  obtain ⟨η, sd, le⟩ := type_steps sc T.toTypeEq
  have F := exp_fix sc sd le T N
  obtain ⟨h, h', hh, hh', e, f, f'⟩ := join_exp ω (n-1) le (fun i hi => (F _ i hi rfl).1) (fun i hi => (F _ i hi rfl).2)
  obtain ⟨γ, w, w'⟩ := two_worlds α β (lift h) (lift h')
  exact ⟨γ, _, _, lift_embM hh f w, lift_embM hh' f' w', fun i => Subtype.ext (lift_same c0 (fun i hi => (T.zero i).mp (c0 i hi)) sc sd hh hh' e i)⟩

theorem clS_first {S : Ordinal.{u} → Ordinal.{u}} {c : Fin n → Iio α} (hc : StrictMono c) (cl : ClS S (Set.range c)) (i : Fin n) (hi : i.val = 0) : (c i : Ordinal.{u}) = 0 := by
  obtain ⟨j, hj⟩ := cl.2.1 ⟨0, Set.mem_Iio.mpr (zero_le.trans_lt (show (c i : Ordinal.{u}) < α from (c i).2))⟩ rfl
  have : (c i : Ordinal.{u}) ≤ c j := hc.monotone (Fin.mk_le_mk.mpr (by rw [hi]; exact Nat.zero_le _))
  rw [hj] at this; exact le_antisymm this zero_le

/-- **For ξ ↦ ω·ξ every closed tuple is determined.** -/
theorem mul_det {c : Fin n → Iio α} (hc : StrictMono c) (cl : ClS (fun x : Ordinal.{u} => ω * x) (Set.range c)) : DeterminedS (fun x : Ordinal.{u} => ω * x) c := by
  obtain ⟨ε, sc⟩ := (cl_steps hc).mp cl.1
  exact named_det (clS_first hc cl) sc (cl_named sc cl)

/-- **A determined tuple that is not closed**: 0, 1, ω, ω², ω² + ω. Its closed hull has also ω + 1. -/
theorem mul_other (hα : ω ^ (2 : Ordinal.{u}) + ω < α) : ∃ c : Fin 5 → Iio α, StrictMono c ∧ (∀ i, (c i : Ordinal.{u}) = ![0, 1, ω, ω ^ (2 : Ordinal.{u}), ω ^ (2 : Ordinal.{u}) + ω] i) ∧
    DeterminedS (fun x : Ordinal.{u} => ω * x) c ∧ ¬ ClS (fun x : Ordinal.{u} => ω * x) (Set.range c) := by
  have w2 : ω * ω = ω ^ (2 : Ordinal.{u}) := by rw [← one_add_one_eq_two, opow_add, opow_one]
  have a1 : (1 : Ordinal.{u}) < ω := one_lt_omega0
  have a2 : ω < ω ^ (2 : Ordinal.{u}) := by
    conv_lhs => rw [← opow_one ω]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_two
  have a3 : ω ^ (2 : Ordinal.{u}) < ω ^ (2 : Ordinal.{u}) + ω := lt_add_of_pos_right _ omega0_pos
  let c : Fin 5 → Iio α := ![⟨0, Set.mem_Iio.mpr (zero_lt_one.trans (a1.trans (a2.trans (a3.trans hα))))⟩, ⟨1, Set.mem_Iio.mpr (a1.trans (a2.trans (a3.trans hα)))⟩, ⟨ω, Set.mem_Iio.mpr (a2.trans (a3.trans hα))⟩,
    ⟨ω ^ (2 : Ordinal.{u}), Set.mem_Iio.mpr (a3.trans hα)⟩, ⟨_, hα⟩]
  have hc : StrictMono c := Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i <;> [exact (zero_lt_one : (0 : Ordinal.{u}) < 1); exact a1; exact a2; exact a3]
  have vc : ∀ i, (c i : Ordinal.{u}) = ![0, 1, ω, ω ^ (2 : Ordinal.{u}), ω ^ (2 : Ordinal.{u}) + ω] i := fun i => by fin_cases i <;> rfl
  let ε : ℕ → Ordinal.{u} := fun i => if i = 0 then 0 else if i = 2 then 2 else 1
  have sc : Steps c ε := by
    intro i h
    have hi : i < 4 := Nat.lt_of_succ_lt_succ h
    interval_cases i
    · change (1 : Ordinal.{u}) = 0 + ω ^ (0 : Ordinal.{u}); simp
    · change ω = 1 + ω ^ (1 : Ordinal.{u}); rw [opow_one, one_add_omega0]
    · change ω ^ (2 : Ordinal.{u}) = ω + ω ^ (2 : Ordinal.{u}); exact (pw_absorb a2 le_rfl).symm
    · change ω ^ (2 : Ordinal.{u}) + ω = ω ^ (2 : Ordinal.{u}) + ω ^ (1 : Ordinal.{u}); rw [opow_one]
  refine ⟨c, hc, vc, named_det (fun i hi => ?_) sc ?_, fun cl => ?_⟩
  · obtain rfl : i = 0 := Fin.ext hi
    rfl
  · intro i hi ne
    have n1 : ω * (c ⟨0+1, by omega⟩ : Ordinal.{u}) = c ⟨1+1, by omega⟩ := by change ω * (1 : Ordinal.{u}) = ω; exact mul_one _
    have n2 : ω * (c ⟨1+1, by omega⟩ : Ordinal.{u}) = c ⟨2+1, by omega⟩ := w2
    have hi : i < 4 := hi
    interval_cases i
    · exact absurd rfl ne
    · exact ⟨0, 1, _, _, rfl, n1⟩
    · exact ⟨1, 2, _, _, rfl, n2⟩
    · exact ⟨0, 1, _, _, rfl, n1⟩
  · have e : ω * (ω + 1) = ω ^ (2 : Ordinal.{u}) + ω := by rw [mul_add, mul_one, w2]
    have b1 : ω < ω + 1 := lt_add_of_pos_right _ zero_lt_one
    have b2 : ω + 1 < ω ^ (2 : Ordinal.{u}) := by
      have := isPrincipal_add_omega0_opow (2 : Ordinal.{u}) a2 (a1.trans a2); exact this
    obtain ⟨i, hi⟩ := cl.2.2 ⟨ω + 1, Set.mem_Iio.mpr (b2.trans (a3.trans hα))⟩ ⟨_, hα⟩ e ⟨4, rfl⟩
    have hi : ![0, 1, ω, ω ^ (2 : Ordinal.{u}), ω ^ (2 : Ordinal.{u}) + ω] i = ω + 1 := (vc i).symm.trans (congrArg Subtype.val hi)
    fin_cases i
    · exact absurd hi (ne_of_lt (omega0_pos.trans b1))
    · exact absurd hi (ne_of_lt (a1.trans b1))
    · exact absurd hi (ne_of_lt b1)
    · exact absurd hi (ne_of_gt b2)
    · exact absurd hi (ne_of_gt (b2.trans a3))

/-! ### ξ ↦ β + ξ -/

/-- The three points 0, ω^a, ω^a + ω^b. -/
noncomputable def tri (a b : Ordinal.{u}) (h : ω ^ a + ω ^ b < α) : Fin 3 → Iio α := ![⟨0, Set.mem_Iio.mpr (zero_le.trans_lt h)⟩, ⟨ω ^ a, Set.mem_Iio.mpr (le_self_add.trans_lt h)⟩, ⟨_, h⟩]

/-- The size of the distance of two of the points. -/
def trk (i j : Fin 3) : Fin 4 := if i = j then 0 else if i = 1 then 1 else if j = 1 then 2 else 3

section Tri
variable {a b : Ordinal.{u}} (h : ω ^ a + ω ^ b < α) (l : b < a)
include l

omit l in
theorem tri_strict : StrictMono (tri a b h) := Fin.strictMono_iff_lt_succ.mpr fun i => by
  fin_cases i <;> [exact pw_pos a; exact lt_add_pw _ b]

omit l in
theorem tri_steps : Steps (tri a b h) fun i => if i = 0 then a else b := by
  intro i hi
  have hi' : i < 2 := Nat.lt_of_succ_lt_succ hi
  interval_cases i
  · exact (zero_add _).symm
  · rfl

omit l in
theorem tri_dist (i j : Fin 3) (ij : i ≤ j) : (tri a b h j : Ordinal.{u}) - tri a b h i = ![0, ω ^ b, ω ^ a, ω ^ a + ω ^ b] (trk i j) := by
  fin_cases i <;> fin_cases j <;> simp [trk, tri] at ij ⊢

theorem tri_rank : StrictMono (![0, ω ^ b, ω ^ a, ω ^ a + ω ^ b] : Fin 4 → Ordinal.{u}) := Fin.strictMono_iff_lt_succ.mpr fun i => by
  fin_cases i <;> [exact pw_pos b; exact (opow_lt_opow_iff_right one_lt_omega0).mpr l; exact lt_add_pw _ b]

theorem tri_easier (i j k m : Fin 3) (ij : i ≤ j) (km : k ≤ m) : Easier (tri a b h i) (tri a b h j) (tri a b h k) (tri a b h m) ↔ trk i j ≤ trk k m := by
  rw [easier_iff ((tri_strict h).monotone ij) ((tri_strict h).monotone km), tri_dist h i j ij, tri_dist h k m km, (tri_rank l).le_iff_le]

theorem tri_tight (i j : Fin 3) : Tight (tri a b h i) (tri a b h j) ↔ j.val = i.val + 1 := by
  have m := tri_strict h
  constructor
  · intro t
    have ij : i < j := m.lt_iff_lt.mp t.1
    fin_cases i <;> fin_cases j <;> simp at ij ⊢
    obtain ⟨e, he⟩ := tight_iff.mp t
    have he : ω ^ a + ω ^ b = 0 + ω ^ e := he
    obtain rfl := last_exp he
    rw [zero_add] at he
    exact absurd he (ne_of_gt (((opow_lt_opow_iff_right one_lt_omega0).mpr l).trans_le le_self_add))
  · intro e
    obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
    obtain rfl : j = i + 1 := e
    exact tight_iff.mpr ⟨_, tri_steps h i hj⟩

variable {β' : Ordinal.{u}} (b0 : 0 < β') (hb : β' < ω ^ a)
include hb

omit l in
theorem tri_fix (i : Fin 3) (hi : i ≠ 0) : β' + (tri a b h i : Ordinal.{u}) = tri a b h i := by
  fin_cases i
  · exact absurd rfl hi
  · exact pw_absorb hb le_rfl
  · exact pw_absorb hb le_self_add

include b0

omit l in
theorem tri_map (i j : Fin 3) : β' + (tri a b h i : Ordinal.{u}) = tri a b h j ↔ i = j ∧ i ≠ 0 := by
  by_cases hi : i = 0
  · subst hi
    refine iff_of_false (fun e => ?_) fun e => e.2 rfl
    change β' + 0 = _ at e
    rw [add_zero] at e
    have : j ≠ 0 := by rintro rfl; exact b0.ne' e
    have : ω ^ a ≤ (tri a b h j : Ordinal.{u}) := by
      fin_cases j
      · exact absurd rfl this
      · exact le_rfl
      · exact le_self_add
    exact absurd hb (not_lt.mpr (e ▸ this))
  · rw [tri_fix h hb i hi]
    exact ⟨fun e => ⟨(tri_strict h).injective (Subtype.ext e), hi⟩, fun e => by rw [e.1]⟩

omit l in
theorem tri_val (i : Fin 3) : (∃ z, β' + z = (tri a b h i : Ordinal.{u})) ↔ i ≠ 0 := by
  constructor
  · rintro ⟨z, e⟩ rfl
    have e : β' + z = 0 := e
    exact absurd (e ▸ le_self_add : β' ≤ 0) (not_le.mpr b0)
  · intro hi; exact ⟨_, tri_fix h hb i hi⟩

omit l in
theorem tri_closed : ClS (fun x : Ordinal.{u} => β' + x) (Set.range (tri a b h)) := by
  refine ⟨(cl_steps (tri_strict h)).mpr ⟨_, tri_steps h⟩, fun x hx => ⟨0, Subtype.ext hx.symm⟩, ?_⟩
  rintro x _ e ⟨j, rfl⟩
  have hj : j ≠ 0 := (tri_val h b0 hb j).mp ⟨x, e⟩
  exact ⟨j, Subtype.ext ((add_right_inj β').mp ((tri_fix h hb j hj).trans e.symm))⟩

end Tri

/-- **For ξ ↦ β + ξ, β > 0, two closed triples of one type do not meet.** -/
theorem add_undet {β α : Ordinal.{u}} (b0 : 0 < β) (hα : ω ^ (log ω β + 2) + ω ^ (log ω β + 1) < α) : ∃ c d : Fin 3 → Iio α, StrictMono c ∧ StrictMono d ∧
    ClS (fun x : Ordinal.{u} => β + x) (Set.range c) ∧ ClS (fun x : Ordinal.{u} => β + x) (Set.range d) ∧ TypeEqS (fun x : Ordinal.{u} => β + x) c d ∧ ¬ Meet (EmbS fun x : Ordinal.{u} => β + x) c d := by
  set N := log ω β with hN
  have l1 : (0 : Ordinal.{u}) < N + 1 := (zero_le).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have l2 : N + 1 < N + 2 := (add_lt_add_iff_left _).mpr one_lt_two
  have p12 := (opow_lt_opow_iff_right (a := ω) one_lt_omega0).mpr l2
  have b1 : β < ω ^ (N + 1) := lt_opow_succ_log_self one_lt_omega0 β
  have b2 : β < ω ^ (N + 2) := b1.trans p12
  have h1 : ω ^ (N + 1) + ω ^ (0 : Ordinal.{u}) < α := by
    refine lt_trans ?_ ((le_self_add).trans_lt hα)
    exact isPrincipal_add_omega0_opow _ p12 (((opow_lt_opow_iff_right one_lt_omega0).mpr l1).trans p12)
  refine ⟨tri (N+1) 0 h1, tri (N+2) (N+1) hα, tri_strict h1, tri_strict hα, tri_closed h1 b0 b1, tri_closed hα b0 b2, ⟨⟨fun i j => ?_, fun i => ?_, fun i j k m ij km => ?_, fun i j => ?_⟩, fun i j => ?_, fun i => ?_⟩, ?_⟩
  · rw [(tri_strict h1).lt_iff_lt, (tri_strict hα).lt_iff_lt]
  · have z {a b : Ordinal.{u}} (h : ω ^ a + ω ^ b < α) (l : b < a) (i : Fin 3) : (tri a b h i : Ordinal.{u}) = 0 ↔ i = 0 :=
      ⟨fun e => (tri_strict h).injective (Subtype.ext e), fun e => by rw [e]; rfl⟩
    rw [z h1 l1, z hα l2]
  · rw [tri_easier h1 l1 i j k m ij km, tri_easier hα l2 i j k m ij km]
  · rw [tri_tight h1 l1, tri_tight hα l2]
  · exact (tri_map h1 b0 b1 i j).trans (tri_map hα b0 b2 i j).symm
  · exact (tri_val h1 b0 b1 i).trans (tri_val hα b0 b2 i).symm
  · rintro ⟨γ, g, g', hg, hg', e⟩
    obtain ⟨sg, z, mp, -⟩ := hg
    have mono := scales_strict sg
    have mono' := scales_strict hg'.1
    obtain ⟨h, q1, q2⟩ := sg
    obtain ⟨h', -, q2'⟩ := hg'.1
    have a0 : 0 < α := zero_le.trans_lt h1
    have bα : β < α := b1.trans (le_self_add.trans_lt h1)
    have g0 : (g ⟨0, a0⟩ : Ordinal.{u}) = 0 := z _ rfl
    have gb : (g ⟨β, bα⟩ : Ordinal.{u}) = β := by
      have := mp ⟨0, a0⟩ ⟨β, bα⟩ (add_zero β)
      simp only [g0, add_zero] at this; exact this.symm
    have nα : 0 + ω ^ N < α := by rw [zero_add]; exact (opow_log_le_self ω b0.ne').trans_lt bα
    have gN : (g ⟨0 + ω ^ N, nα⟩ : Ordinal.{u}) = ω ^ h N := (q2 ⟨0, a0⟩ N nα).trans (by rw [g0, zero_add])
    have le : (g ⟨0 + ω ^ N, nα⟩ : Ordinal.{u}) ≤ g ⟨β, bα⟩ := mono.monotone (Subtype.coe_le_coe.mp (show 0 + ω ^ N ≤ β by rw [zero_add]; exact opow_log_le_self ω b0.ne'))
    rw [gN, gb] at le
    have hN' : h N ≤ N := by
      have := (opow_lt_opow_iff_right one_lt_omega0).mp (le.trans_lt b1)
      exact Order.lt_succ_iff.mp this
    have s0 : ω ^ (0 : Ordinal.{u}) < α := le_add_self.trans_lt h1
    have hz : h 0 ≤ h N := q1.monotoneOn s0 (show ω ^ N < α by rwa [zero_add] at nα) zero_le
    have e2 : (g (tri (N+1) 0 h1 2) : Ordinal.{u}) = g' (tri (N+2) (N+1) hα 2) := congrArg Subtype.val (e 2)
    have v1 : (g (tri (N+1) 0 h1 2) : Ordinal.{u}) = g (tri (N+1) 0 h1 1) + ω ^ h 0 := q2 (tri (N+1) 0 h1 1) 0 h1
    have v2 : (g' (tri (N+2) (N+1) hα 2) : Ordinal.{u}) = g' (tri (N+2) (N+1) hα 1) + ω ^ h' (N+1) := q2' (tri (N+2) (N+1) hα 1) (N+1) hα
    rw [v1, v2] at e2
    have e3 := last_exp e2
    have n1 : 0 + ω ^ (N+1) < α := by rw [zero_add]; exact le_self_add.trans_lt h1
    have w := q2' ⟨0, a0⟩ (N+1) n1
    have w : (g' ⟨0 + ω ^ (N+1), n1⟩ : Ordinal.{u}) = ω ^ h' (N+1) := w.trans (by rw [hg'.2.1 ⟨0, a0⟩ rfl, zero_add])
    have up : (0 + ω ^ (N+1) : Ordinal.{u}) ≤ g' ⟨0 + ω ^ (N+1), n1⟩ := mover_ge (σ := fun x => (g' x : Ordinal.{u})) (fun _ _ l => mono' l) ⟨_, n1⟩
    rw [w, zero_add] at up
    have up := (opow_le_opow_iff_right one_lt_omega0).mp up
    rw [← e3] at up
    exact absurd (up.trans (hz.trans hN')) (not_le.mpr (lt_add_of_pos_right _ zero_lt_one))

/-! ### ξ ↦ ω²·ξ -/

/-- **For ξ ↦ ω²·ξ the closed pairs (0, 1) and (0, ω) have one type and do not meet.** -/
theorem sq_undet {α : Ordinal.{u}} (hα : ω < α) : ∃ c d : Fin 2 → Iio α, StrictMono c ∧ StrictMono d ∧ (c 1 : Ordinal.{u}) = 1 ∧ (d 1 : Ordinal.{u}) = ω ∧
    ClS (fun x : Ordinal.{u} => ω ^ (2 : Ordinal.{u}) * x) (Set.range c) ∧ ClS (fun x : Ordinal.{u} => ω ^ (2 : Ordinal.{u}) * x) (Set.range d) ∧
      TypeEqS (fun x : Ordinal.{u} => ω ^ (2 : Ordinal.{u}) * x) c d ∧ ¬ Meet (EmbS fun x : Ordinal.{u} => ω ^ (2 : Ordinal.{u}) * x) c d := by
  have a0 : 0 < α := omega0_pos.trans hα
  have a1 : 1 < α := one_lt_omega0.trans hα
  have w2 : ω < ω ^ (2 : Ordinal.{u}) := by
    conv_lhs => rw [← opow_one ω]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_two
  have big {z : Ordinal.{u}} (h : z ≠ 0) : ω < ω ^ (2 : Ordinal.{u}) * z := w2.trans_le (by
    calc ω ^ (2 : Ordinal.{u}) = ω ^ (2 : Ordinal.{u}) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_right (Order.one_le_iff_ne_zero.mpr h) _)
  let p : Ordinal.{u} → Prop := fun y => 0 < y ∧ y ≤ ω ∧ ∃ ε : Ordinal.{u}, y = ω ^ ε
  let c (y : Ordinal.{u}) (hy : y < α) : Fin 2 → Iio α := ![⟨0, a0⟩, ⟨y, hy⟩]
  have nv {y z : Ordinal.{u}} (hy : p y) : ω ^ (2 : Ordinal.{u}) * z ≠ y := fun e => by
    rcases eq_or_ne z 0 with rfl | q
    · rw [mul_zero] at e; exact hy.1.ne e
    · exact absurd (e ▸ big q) (not_lt.mpr hy.2.1)
  have st {y : Ordinal.{u}} (hy : y < α) (py : p y) : StrictMono (c y hy) := Fin.strictMono_iff_lt_succ.mpr fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact py.1
  have tg {y : Ordinal.{u}} (hy : y < α) (py : p y) : Tight (c y hy 0) (c y hy 1) := by
    obtain ⟨ε, e⟩ := py.2.2
    exact tight_iff.mpr ⟨ε, e.trans (zero_add _).symm⟩
  have cl {y : Ordinal.{u}} (hy : y < α) (py : p y) : ClS (fun x : Ordinal.{u} => ω ^ (2 : Ordinal.{u}) * x) (Set.range (c y hy)) := by
    refine ⟨(cl_tuple (st hy py)).mpr fun i h => ?_, fun x hx => ⟨0, Subtype.ext hx.symm⟩, ?_⟩
    · obtain rfl : i = 0 := by omega
      exact tg hy py
    · rintro x _ e ⟨j, rfl⟩
      fin_cases j
      · refine ⟨0, Subtype.ext ?_⟩
        by_contra q
        have e : ω ^ (2 : Ordinal.{u}) * (x : Ordinal.{u}) = 0 := e
        have := big (z := x) fun k => q k.symm
        rw [e] at this; exact absurd this (not_lt.mpr zero_le)
      · exact absurd e (nv py)
  have p1 : p 1 := ⟨zero_lt_one, one_lt_omega0.le, 0, (opow_zero _).symm⟩
  have pw : p ω := ⟨omega0_pos, le_rfl, 1, (opow_one _).symm⟩
  refine ⟨c 1 a1, c ω hα, st a1 p1, st hα pw, rfl, rfl, cl a1 p1, cl hα pw, ⟨pair_type rfl rfl p1.1 pw.1 (iff_of_true (tg a1 p1) (tg hα pw)), fun i j => ?_, fun i => ?_⟩, ?_⟩
  · have m {y : Ordinal.{u}} (hy : y < α) (py : p y) (i j : Fin 2) : ω ^ (2 : Ordinal.{u}) * (c y hy i : Ordinal.{u}) = c y hy j ↔ i = 0 ∧ j = 0 := by
      fin_cases j
      · fin_cases i
        · exact iff_of_true (mul_zero _) ⟨rfl, rfl⟩
        · refine iff_of_false (fun e => ?_) fun e => absurd e.1 (by decide)
          have := big (z := y) py.1.ne'
          rw [show ω ^ (2 : Ordinal.{u}) * y = 0 from e] at this; exact absurd this (not_lt.mpr zero_le)
      · exact iff_of_false (nv py) fun e => absurd e.2 (by decide)
    exact (m a1 p1 i j).trans (m hα pw i j).symm
  · have m {y : Ordinal.{u}} (hy : y < α) (py : p y) (i : Fin 2) : (∃ z, ω ^ (2 : Ordinal.{u}) * z = (c y hy i : Ordinal.{u})) ↔ i = 0 := by
      fin_cases i
      · exact iff_of_true ⟨0, mul_zero _⟩ rfl
      · exact iff_of_false (fun ⟨z, e⟩ => nv py e) (by decide)
    exact (m a1 p1 i).trans (m hα pw i).symm
  · rintro ⟨γ, g, g', hg, hg', e⟩
    -- the exponents 0 and 1 are fixed
    have fix {γ : Ordinal.{u}} {g : Iio α → Iio γ} (hg : EmbS (fun x : Ordinal.{u} => ω ^ (2 : Ordinal.{u}) * x) α γ g) : (g ⟨1, a1⟩ : Ordinal.{u}) = 1 := by
      obtain ⟨sg, z, -, rf⟩ := hg
      obtain ⟨h, q1, q2⟩ := sg
      have g0 : (g ⟨0, a0⟩ : Ordinal.{u}) = 0 := z _ rfl
      have at' (ε : Ordinal.{u}) (hy : ω ^ ε < α) : (g ⟨ω ^ ε, hy⟩ : Ordinal.{u}) = ω ^ h ε := by
        have := q2 ⟨0, a0⟩ ε (by rw [zero_add]; exact hy)
        rw [g0] at this
        refine Eq.trans ?_ (this.trans (zero_add _))
        congr 2; exact Subtype.ext (zero_add _).symm
      have k0 : ω ^ (0 : Ordinal.{u}) < α := by rw [opow_zero]; exact a1
      have k1 : ω ^ (1 : Ordinal.{u}) < α := by rw [opow_one]; exact hα
      have h1 : h 1 < 2 := by
        by_contra q
        obtain ⟨z, hz⟩ := rf ⟨ω ^ (1 : Ordinal.{u}), k1⟩ ⟨ω ^ (h 1 - 2), by
          change ω ^ (2 : Ordinal.{u}) * _ = _
          rw [at' 1 k1, ← opow_add, Ordinal.add_sub_cancel_of_le (not_lt.mp q)]⟩
        exact nv ⟨by rw [opow_one]; exact omega0_pos, by rw [opow_one], 1, rfl⟩ hz
      have h0 : h 0 < h 1 := q1 k0 k1 zero_lt_one
      have : h 0 = 0 := by
        rw [← one_add_one_eq_two] at h1
        exact Order.lt_one_iff.mp (h0.trans_le (Order.lt_succ_iff.mp h1))
      have := (at' 0 k0).trans (by rw [this, opow_zero])
      refine Eq.trans ?_ this
      congr 2; exact Subtype.ext (opow_zero _).symm
    have e1 := congrArg Subtype.val (e 1)
    have f1 : (g (c 1 a1 1) : Ordinal.{u}) = 1 := fix hg
    have f2 : (g' ⟨1, a1⟩ : Ordinal.{u}) = 1 := fix hg'
    have lt : (g' ⟨1, a1⟩ : Ordinal.{u}) < g' (c ω hα 1) := scales_strict hg'.1 (Subtype.mk_lt_mk.mpr one_lt_omega0)
    rw [← e1, f1, f2] at lt
    exact lt_irrefl _ lt

end

end LogicUnity.CrossRepo.MainBenchMrp

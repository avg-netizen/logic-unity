import LogicUnity.CrossRepo.DotCompilerSeedSupply
import LogicUnity.CrossRepo.RnQ2DirectUpper

/-! Finite block and omega-block reflection from a positive seed, with
structural row-two exclusion in place of the fixed finite level cap. -/
namespace LogicUnity.CrossRepo.DotCompilerNextPair

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnCanonicalValueLimit RnKappaIndex RnKappaRecursion RnCodedMinima
open RnCarlsonRecurrence RnGeneralCoreHierarchy RnSerialCalibration
open RnTopPointUnconditional RnRootsEps RnSharedExact
open RnSigmaExactUnconditional
open DotCompilerSerialAll DotCompilerOmegaPower UnitNotationCompilerPowOmega
open DotCompilerInverse DotCompilerNextBand DotCompilerNextWall DotCompilerSeedSupply
open scoped Ordinal
set_option maxRecDepth 2400
abbrev O := Ordinal.{0}

structure Data (rows : Rows) (E : O) : Prop where
  ow : OpenWall rows E
  ap : IsPrincipal (· + ·) E
  gtP : P < E
  reach : ∀ c < E, rows 1 E (E+c)

variable {rows : Rows} {E : O}

theorem Data.one_lt (D : Data rows E) : (1 : Ord) < E :=
  (Order.one_le_iff_pos.2 P_pos).trans_lt D.gtP

theorem Data.pos (D : Data rows E) : 0 < E :=
  zero_lt_one.trans D.one_lt

theorem Data.lim (D : Data rows E) : ∀ o < E, o + 1 < E :=
  fun _ ho => D.ap ho D.one_lt

theorem Data.mul_nat_lt_omega (D : Data rows E) (k : ℕ) : E * (k : Ord) < E * ω :=
  (mul_lt_mul_iff_right₀ D.pos).2 (natCast_lt_omega0 k)

theorem Data.mul_nat_strictMono (D : Data rows E) {j k : ℕ} (h : j < k) :
    E * (j : Ord) < E * (k : Ord) :=
  (mul_lt_mul_iff_right₀ D.pos).2 (by exact_mod_cast h)

theorem Data.nat_lt_of_mul_lt (_D : Data rows E) {j k : ℕ}
    (h : E * (j : Ord) < E * (k : Ord)) : j < k := by
  by_contra hjk
  exact (not_lt.2 (mul_le_mul_right (by exact_mod_cast not_lt.1 hjk) E)) h

theorem Data.exists_block_above (D : Data rows E) {α : Ord} (hα : α < E * ω) :
    ∃ k : ℕ, α < E * ((k + 1 : ℕ) : Ord) := by
  obtain ⟨k, hk⟩ := lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt D.pos.ne').1 hα)
  refine ⟨k, ?_⟩
  have := Ordinal.lt_mul_succ_div α D.pos.ne'
  rwa [hk, Order.succ_eq_add_one, ← Nat.cast_succ] at this

theorem Data.le_mul_nat (_D : Data rows E) {k : ℕ} (hk : 1 ≤ k) :
    E ≤ E * (k : Ord) := by
  have : (1 : Ord) ≤ (k : Ord) := by exact_mod_cast hk
  simpa using mul_le_mul_right this E

theorem Data.omega_principal (D : Data rows E) :
    IsPrincipal (· + ·) (E * ω) := by
  intro a b ha hb
  obtain ⟨k, hk⟩ := D.exists_block_above ha
  obtain ⟨j, hj⟩ := D.exists_block_above hb
  calc a + b
      ≤ E * ((k + 1 : ℕ) : Ord) + b := add_le_add hk.le le_rfl
    _ < E * ((k + 1 : ℕ) : Ord) + E * ((j + 1 : ℕ) : Ord) := (add_lt_add_iff_left _).2 hj
    _ = E * (((k + 1 + (j + 1) : ℕ) : Ord)) := by rw [← mul_add, ← Nat.cast_add]
    _ < E * ω := D.mul_nat_lt_omega _

theorem Data.one_lt_mul_omega (D : Data rows E) : (1 : Ord) < E * ω :=
  D.one_lt.trans_le (Ordinal.le_mul_left _ omega0_pos)

theorem Data.omega_not_succ (D : Data rows E) : ∀ z : Ord, z + 1 ≠ E * ω :=
  not_succ_of_principal D.omega_principal D.one_lt_mul_omega

theorem Data.blocks (hR : presents (· ≤ 2) false rows) (D : Data rows E) :
    ∀ k : ℕ, 1 ≤ k → rows 1 E (E * (k : Ord)) ∧
      ∀ c < E, rows 1 (E * (k : Ord)) (E * (k : Ord) + c) := by
  intro k hk
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [zero_add, Nat.cast_one, mul_one]
      exact ⟨rows_refl hR one_pos (by decide) _, D.reach⟩
    obtain ⟨hchain, hblk⟩ := ih hk0
    have hfull : rows 1 (E * (k : Ord)) (E * ((k + 1 : ℕ) : Ord)) := by
      rw [eps_mul_succ']
      exact RnUpperWitness.reach_closed_block hR D.lim D.pos hblk
    have hchain' : rows 1 E (E * ((k + 1 : ℕ) : Ord)) :=
      RnUpperWitness.rows1_trans' hR hchain hfull
    refine ⟨hchain', ?_⟩
    intro c
    induction c using WellFoundedLT.induction with
    | ind c ihc =>
    intro hc
    have hsplit : E * ((k + 1 : ℕ) : Ord) + c = E + (E * (k : Ord) + c) := by
      rw [eps_mul_succ, add_assoc]
    have hreach : ∀ z, E ≤ z → z < E + (E * (k : Ord) + c) → rows 1 E z := by
      intro z hz hz'
      rw [← hsplit] at hz'
      rcases le_or_gt z (E * ((k + 1 : ℕ) : Ord)) with hle | hgt
      · exact RnUpperWitness.rows1_between' hR hz hle hchain'
      · have hd := offset_eq hgt.le
        set d := z - E * ((k + 1 : ℕ) : Ord)
        have hdc : d < c := by
          rw [← hd] at hz'; exact (add_lt_add_iff_left _).1 hz'
        rw [← hd]
        exact RnUpperWitness.rows1_trans' hR hchain' (ihc d hdc (hdc.trans hc))
    have hP1 : P + 1 ≤ E * (k : Ord) :=
      (Order.add_one_le_of_lt D.gtP).trans (D.le_mul_nat hk0)
    have key := translate hR D.ow D.ap D.one_lt D.gtP hP1 le_self_add hreach (Or.inl rfl)
    rw [eps_mul_succ, add_assoc, key]
    exact hblk c hc

theorem Data.step_full (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    {k : ℕ} (hk : 1 ≤ k) :
    rows 1 (E * (k : Ord)) (E * ((k + 1 : ℕ) : Ord)) := by
  rw [eps_mul_succ']
  exact RnUpperWitness.reach_closed_block hR D.lim D.pos (D.blocks hR k hk).2

theorem Data.chain (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    rows 1 (E * (j : Ord)) (E * (k : Ord)) := by
  induction k, hjk using Nat.le_induction with
  | base => exact rows_refl hR one_pos (by decide) _
  | succ k hjk ih => exact RnUpperWitness.rows1_trans' hR ih (D.step_full hR (hj.trans hjk))

theorem Data.chain_omega (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    {j : ℕ} (hj : 1 ≤ j) :
    rows 1 (E * (j : Ord)) (E * ω) := by
  refine RnKappaIndex.rows1_closed hR (D.mul_nat_lt_omega j).le fun α hα => ?_
  obtain ⟨k, hk⟩ := D.exists_block_above hα
  refine ⟨E * ((k + 1 + j : ℕ) : Ord), hk.trans_le ?_, D.mul_nat_lt_omega _,
    D.chain hR hj (by omega)⟩
  exact mul_le_mul_right (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + j)) E

theorem Data.inside_block (hR : presents (· ≤ 2) false rows) (D : Data rows E) :
    ∀ j : ℕ, 1 ≤ j → ∀ b : Ord, 0 < b → b < E →
      ¬ rows 1 (E * (j : Ord) + b) (E * ((j + 1 : ℕ) : Ord)) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro b hb0 hbE h
    simp only [Nat.cast_one, mul_one] at h
    rw [eps_mul_succ, Nat.cast_one, mul_one] at h
    exact inside_first_block hR D.ow D.ap D.gtP D.reach hb0 hbE h
  | succ j hj ih =>
    intro b hb0 hbE h
    have hx : P + 1 ≤ E * (j : Ord) + b :=
      ((Order.add_one_le_of_lt D.gtP).trans (D.le_mul_nat hj)).trans le_self_add
    have hxx' : E * (j : Ord) + b ≤ E * ((j + 1 : ℕ) : Ord) := by
      rw [eps_mul_succ']; exact (add_le_add_iff_left _).2 hbE.le
    have hreach : ∀ z, E ≤ z → z < E + E * ((j + 1 : ℕ) : Ord) → rows 1 E z := by
      intro z hz hz'
      rw [← eps_mul_succ] at hz'
      have := D.chain hR (le_refl 1) (show 1 ≤ j + 1 + 1 by omega)
      simp only [Nat.cast_one, mul_one] at this
      exact RnUpperWitness.rows1_between' hR hz hz'.le this
    have key := translate hR D.ow D.ap D.one_lt D.gtP hx hxx' hreach (Or.inl rfl)
    have e1 : E * ((j + 1 : ℕ) : Ord) + b = E + (E * (j : Ord) + b) := by
      rw [eps_mul_succ, add_assoc]
    have e2 : E * ((j + 1 + 1 : ℕ) : Ord) = E + E * ((j + 1 : ℕ) : Ord) :=
      eps_mul_succ E (j + 1)
    rw [e1, e2] at h
    exact ih b hb0 hbE (key.1 h)

theorem Data.reacher_eq (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    {u y Y : Ord} (_huY : u < Y) (hYy : Y ≤ y)
    (hYmul : ∀ j : ℕ, E * (j : Ord) ≤ u → E * ((j + 1 : ℕ) : Ord) ≤ Y)
    (hu : u < E * ω) (h : rows 1 u y) : ∃ j : ℕ, 1 ≤ j ∧ u = E * (j : Ord) := by
  obtain ⟨n, hn⟩ := lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt D.pos.ne').1 hu)
  have hdm := Ordinal.div_add_mod u E
  rw [hn] at hdm
  set b := u % E with hb
  have hbE : b < E := Ordinal.mod_lt u D.pos.ne'
  have hnu : E * (n : Ord) ≤ u := by rw [← hdm]; exact le_self_add
  have hY := hYmul n hnu
  have huE : u < E * ((n + 1 : ℕ) : Ord) := by
    rw [← hdm, eps_mul_succ']; exact (add_lt_add_iff_left _).2 hbE
  have hreach : rows 1 u (E * ((n + 1 : ℕ) : Ord)) :=
    RnUpperWitness.rows1_between' hR huE.le (hY.trans hYy) h
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.cast_zero, mul_zero, zero_add] at hdm
    simp only [zero_add, Nat.cast_one, mul_one] at hreach
    exact absurd hreach (D.ow u (by rw [← hdm]; exact hbE) E le_rfl)
  · rcases eq_zero_or_pos b with hb0 | hb0
    · exact ⟨n, hn0, by rw [← hdm, hb0, add_zero]⟩
    · rw [← hdm] at hreach
      exact absurd hreach (D.inside_block hR n hn0 b hb0 hbE)

theorem Data.hYmul_nat (D : Data rows E) {k : ℕ} :
    ∀ u < E * (k : Ord), ∀ j : ℕ, E * (j : Ord) ≤ u →
      E * ((j + 1 : ℕ) : Ord) ≤ E * (k : Ord) := by
  intro u hu j hj
  have : j < k := D.nat_lt_of_mul_lt (hj.trans_lt hu)
  exact mul_le_mul_right (by exact_mod_cast this) E

theorem Data.hYmul_omega (D : Data rows E) :
    ∀ u < E * ω, ∀ j : ℕ, E * (j : Ord) ≤ u →
      E * ((j + 1 : ℕ) : Ord) ≤ E * ω :=
  fun _ _ j _ => (D.mul_nat_lt_omega (j + 1)).le

theorem Data.root_succ_lt_omega (D : Data rows E) (j : ℕ) :
    E * (j : Ord) + 1 < E * ω :=
  (((add_lt_add_iff_left _).2 D.one_lt).trans_eq (eps_mul_succ' E j).symm).trans
    (D.mul_nat_lt_omega (j + 1))

theorem Data.rootSource (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    {j : ℕ} (hj : 1 ≤ j) {y : Ord} (hjy : E * (j : Ord) + 1 < y)
    (hreach : ∀ z, E * (j : Ord) ≤ z → z < y → rows 1 (E * (j : Ord)) z) :
    ¬ rows 2 (E * (j : Ord)) y := by
  refine not_rows2_of_reach_param hR (p := E * ((j - 1 : ℕ) : Ord))
    (D.mul_nat_strictMono (by omega)) hjy hreach fun x hpx hxs hxr => ?_
  obtain ⟨i, hi, rfl⟩ := D.reacher_eq hR hxs le_rfl (D.hYmul_nat x hxs)
    (hxs.trans (D.mul_nat_lt_omega j)) hxr
  have h1 := D.nat_lt_of_mul_lt hpx
  have h2 := D.nat_lt_of_mul_lt hxs
  omega

/-- The entire positive-open part of each finite block is the same,
via repeated removal of the left open-wall summand. -/
theorem Data.shift_pos (D : Data rows E) (hR : presents (· ≤ 2) false rows)
    {n : ℕ} (hn : 1 ≤ n) {a b : O} (ha : 0 < a) (hab : a ≤ b) :
    (rows 1 (E*(n:O)+a) (E*(n:O)+b) ↔ rows 1 a b) ∧
      (rows 2 (E*(n:O)+a) (E*(n:O)+b) ↔ rows 2 a b) := by
  have M : Min1 (rows 1) E := fun x hx => D.ow x hx E le_rfl
  induction n, hn using Nat.le_induction with
  | base => simpa only [Nat.cast_one,mul_one] using min1_shift_iff hR M ha hab
  | succ n hn ih =>
    rw [eps_mul_succ,add_assoc,add_assoc]
    obtain ⟨h1,h2⟩ := min1_shift_iff hR M (ha.trans_le le_add_self)
      ((add_le_add_iff_left _).2 hab)
    exact ⟨h1.trans ih.1,h2.trans ih.2⟩

theorem Data.root_noRow2 (D : Data rows E) (hR : presents (· ≤ 2) false rows)
    {n : ℕ} (hn : 1 ≤ n) {y : O} (hy : E*(n:O) < y)
    (hr : ∀ z, E*(n:O) ≤ z → z < y → rows 1 (E*(n:O)) z) :
    ¬ rows 2 (E*(n:O)) y := by
  have H : E*(n:O)+1 ≤ y := Order.add_one_le_of_lt hy
  rcases H.lt_or_eq with h | rfl
  · exact D.rootSource hR hn h hr
  · exact RnAnFamily.not_rows2_succ_target hR
      (fun z e => by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [Nat.cast_succ,mul_add_one] at e
        have ze : z < E*(k:O)+E := e ▸ lt_add_one z
        by_cases z0 : z < E*(k:O)
        · have l := (Order.add_one_le_of_lt z0).trans_lt
            (lt_add_of_pos_right (E*(k:O)) D.pos)
          exact l.ne e
        · have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt z0)
          have l : z-E*(k:O)<E := (add_lt_add_iff_left _).1 (eq ▸ ze)
          have lt : z+1<E*(k:O)+E := by
            rw [←eq,add_assoc]
            exact (add_lt_add_iff_left _).2 (D.lim _ l)
          exact lt.ne e)


/-- Positive occurrence of an original code strictly above the base. -/
def AboveCover (rows : Rows) (c : ℕ) (u y : O) : Prop :=
  ∃ f : Fin (size c) → O, covers rows 2 c f ∧ ∀ i, u < f i ∧ f i ≤ y
theorem Data.constAbove_root (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    {Y B : Ord} (hYω : Y ≤ E * ω)
    (hYmul : ∀ u < Y, ∀ j : ℕ, E * (j : Ord) ≤ u → E * ((j + 1 : ℕ) : Ord) ≤ Y)
    (hroot : ∀ j : ℕ, 1 ≤ j → E * (j : Ord) < Y → ∀ y, Y ≤ y → y < Y + B →
      rows 1 (E * (j : Ord)) y ∧ ¬ rows 2 (E * (j : Ord)) y) :
    ConstAbove rows Y B := by
  intro u hu y z hy hy' hz hz'
  by_cases hroot' : ∃ j : ℕ, 1 ≤ j ∧ u = E * (j : Ord)
  · obtain ⟨j, hj, rfl⟩ := hroot'
    obtain ⟨h1, h2⟩ := hroot j hj hu y hy hy'
    obtain ⟨h1', h2'⟩ := hroot j hj hu z hz hz'
    exact ⟨iff_of_true h1 h1', iff_of_false h2 h2'⟩
  · have hno : ∀ w, Y ≤ w → ¬ rows 1 u w := fun w hw hr =>
      hroot' (D.reacher_eq hR hu hw (hYmul u hu) (hu.trans_le hYω) hr)
    exact ⟨iff_of_false (hno y hy) (hno z hz),
      iff_of_false (fun h => hno y hy (rows2_rows1 hR h))
        (fun h => hno z hz (rows2_rows1 hR h))⟩

theorem Data.hroot_nat (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ j : ℕ, 1 ≤ j → E * (j : Ord) < E * (k : Ord) → ∀ y, E * (k : Ord) ≤ y →
      y < E * (k : Ord) + E →
      rows 1 (E * (j : Ord)) y ∧ ¬ rows 2 (E * (j : Ord)) y := by
  intro j hj hjk y hy hy'
  have hjk' : j ≤ k := (D.nat_lt_of_mul_lt hjk).le
  have hreach : ∀ z, E * (j : Ord) ≤ z → z < E * (k : Ord) + E →
      rows 1 (E * (j : Ord)) z := by
    intro z hz hz'
    rcases lt_or_ge z (E * (k : Ord)) with hzk | hzk
    · exact RnUpperWitness.rows1_between' hR hz hzk.le (D.chain hR hj hjk')
    · have hd := offset_eq hzk
      rw [← hd] at hz' ⊢
      exact RnUpperWitness.rows1_trans' hR (D.chain hR hj hjk')
        ((D.blocks hR k hk).2 _ ((add_lt_add_iff_left _).1 hz'))
  refine ⟨hreach y (hjk.le.trans hy) hy', ?_⟩
  exact D.root_noRow2 hR hj (hjk.trans_le hy)
    (fun z hz hzy => hreach z hz (hzy.trans hy'))

theorem Data.hroot_omega (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    {B : Ord} (htop : ∀ a < B, rows 1 (E * ω) (E * ω + a)) :
    ∀ j : ℕ, 1 ≤ j → E * (j : Ord) < E * ω → ∀ y, E * ω ≤ y → y < E * ω + B →
      rows 1 (E * (j : Ord)) y ∧ ¬ rows 2 (E * (j : Ord)) y := by
  intro j hj _ y hy hy'
  have hreach : ∀ z, E * (j : Ord) ≤ z → z < E * ω + B → rows 1 (E * (j : Ord)) z := by
    intro z hz hz'
    rcases lt_or_ge z (E * ω) with hzk | hzk
    · exact RnUpperWitness.rows1_between' hR hz hzk.le (D.chain_omega hR hj)
    · have hd := offset_eq hzk
      rw [← hd] at hz' ⊢
      exact RnUpperWitness.rows1_trans' hR (D.chain_omega hR hj)
        (htop _ ((add_lt_add_iff_left _).1 hz'))
  refine ⟨hreach y ((D.mul_nat_lt_omega j).le.trans hy) hy', ?_⟩
  have hjy : E * (j : Ord) + 1 < y := (D.root_succ_lt_omega j).trans_le hy
  exact D.rootSource hR hj hjy fun z hz hzy => hreach z hz (hzy.trans hy')


private noncomputable def coverMx (c : ℕ) : Matrix :=
  let n := size c
  .conj (RnNest.conjRange (fun i => .neg (.le i (n+1))) n)
    (RnNest.conjRange (fun i =>
      RnNest.conjRange (fun j =>
        .conj (if i<j then .neg (.le j i) else .le 0 0)
          (.conj (if rel c 1 i j then .row 1 i j else .le 0 0)
                 (if rel c 2 i j then .row 2 i j else .le 0 0))) n) n)

theorem aboveCover_ex (hR : presents (· ≤ 2) false rows) (c : ℕ) : RnDepthTwo.Ex rows (AboveCover rows c) := by
  let n := size c
  refine ⟨n,coverMx c,?_ ,?_⟩
  · unfold coverMx
    refine ⟨RnNest.conjRange_scope (by omega) _ _ (fun i hi => ⟨by omega,by omega⟩),
      RnNest.conjRange_scope (by omega) _ _ fun i hi =>
        RnNest.conjRange_scope (by omega) _ _ fun j hj => ?_⟩
    refine ⟨?_,?_,?_⟩ <;> split_ifs <;> simp [Matrix.inScope] <;> omega
  · intro u y
    constructor
    · rintro ⟨f,hf,hb⟩
      let v (i : ℕ) := if h : i<n then f ⟨i,h⟩ else if i=n then y else u
      have vn : v n = y := by simp [v]
      have vn1 : v (n+1) = u := by simp [v]
      refine ⟨v,fun i hi => by simpa [v,hi] using (hb ⟨i,hi⟩).2,vn,vn1,?_⟩
      unfold coverMx
      simp only [Matrix.eval,RnNest.conjRange_eval]
      refine ⟨?_,?_⟩
      · intro i hi
        change i<n at hi
        rw [vn1]
        simpa [v,hi,not_le] using (hb ⟨i,hi⟩).1
      · intro i hi j hj
        change i<n at hi
        change j<n at hj
        refine ⟨?_ ,?_ ,?_⟩
        · split_ifs with h
          · simpa [Matrix.eval,v,hi,hj,not_le] using hf.1 (show (⟨i,hi⟩:Fin n)<⟨j,hj⟩ from h)
          · simp [Matrix.eval]
        · split_ifs with h
          · simpa [Matrix.eval,v,hi,hj] using hf.2 1 (by decide) ⟨i,hi⟩ ⟨j,hj⟩ h
          · simp [Matrix.eval]
        · split_ifs with h
          · simpa [Matrix.eval,v,hi,hj] using hf.2 2 le_rfl ⟨i,hi⟩ ⟨j,hj⟩ h
          · simp [Matrix.eval]
    · rintro ⟨v,hv,_,hu,he⟩
      unfold coverMx at he
      simp only [Matrix.eval,RnNest.conjRange_eval] at he
      have mon : StrictMono (fun i : Fin n => v i) := by
        intro i j hij
        have e := (he.2 _ i.isLt _ j.isLt).1
        rw [if_pos (show i.val<j.val from hij)] at e
        exact not_le.mp e
      refine ⟨fun i => v i,⟨mon,?_⟩,fun i => ⟨by simpa only [show v (size c+1)=u from hu,not_le] using he.1 _ i.isLt,hv _ i.isLt⟩⟩
      intro k hk i j r
      rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl
      · exact ((hR.1 _ _).2 (mon.monotone (show i≤j from r)))
      · have e := (he.2 _ i.isLt _ j.isLt).2.1
        simpa [if_pos (show rel c 1 i j from r),Matrix.eval] using e
      · have e := (he.2 _ i.isLt _ j.isLt).2.2
        simpa [if_pos (show rel c 2 i j from r),Matrix.eval] using e

theorem aboveCover_shift {c : ℕ} {X Y L a : O} (hR : presents (· ≤ 2) false rows)
    (hi : IsoBelow rows X Y L) (ha : a < L) (h : AboveCover rows c Y (Y+a)) :
    AboveCover rows c X (X+a) := by
  obtain ⟨f,hf,hb⟩ := h
  let g (i : Fin (size c)) := f i - Y
  have eq (i) : Y + g i = f i := Ordinal.add_sub_cancel_of_le (hb i).1.le
  have pos (i) : 0 < g i := by
    exact (add_lt_add_iff_left Y).1 (by rw [add_zero,eq]; exact (hb i).1)
  have cap (i) : g i ≤ a := (add_le_add_iff_left Y).1 (eq i ▸ (hb i).2)
  have gm : StrictMono g := by
    intro i j e
    apply (add_lt_add_iff_left Y).1
    rw [eq,eq]; exact hf.1 e
  have sm : StrictMono (fun i => X+g i) := fun _ _ h =>
    (add_lt_add_iff_left X).2 (gm h)
  refine ⟨fun i => X+g i,⟨sm,?_⟩,fun i =>
    ⟨lt_add_of_pos_right _ (pos i),(add_le_add_iff_left X).2 (cap i)⟩⟩
  intro k hk i j e
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl
  · exact (hR.1 _ _).2 (sm.monotone (show i≤j from e))
  · have he := hf.2 1 (by decide) i j e
    rw [←eq i,←eq j] at he
    have hg := (add_le_add_iff_left Y).1 (presented_row_le hR (by decide) he)
    exact (hi _ _ hg ((cap j).trans_lt ha)).1.2 he
  · have he := hf.2 2 le_rfl i j e
    rw [←eq i,←eq j] at he
    have hg := (add_le_add_iff_left Y).1 (presented_row_le hR le_rfl he)
    exact (hi _ _ hg ((cap j).trans_lt ha)).2.2 he

theorem Data.cover_in_finite (D : Data rows E) (hR : presents (· ≤ 2) false rows)
    {c : ℕ} {f : Fin (size c) → O} (hf : covers rows 2 c f)
    (hp : ∀ i, 0 < f i) {k : ℕ} (hk : 1 ≤ k)
    {b : O} (hcap : ∀ i, f i ≤ b) :
    AboveCover rows c (E*(k:O)) (E*(k:O)+b) := by
  let g (i : Fin (size c)) := E*(k:O)+f i
  have mono : StrictMono g := fun _ _ e => (add_lt_add_iff_left _).2 (hf.1 e)
  refine ⟨g,⟨mono,?_⟩,fun i =>
    ⟨lt_add_of_pos_right _ (hp i),(add_le_add_iff_left _).2 (hcap i)⟩⟩
  intro l hl i j e
  rcases (show l=0 ∨ l=1 ∨ l=2 by omega) with rfl | rfl | rfl
  · exact (hR.1 _ _).2 (mono.monotone (show i≤j from e))
  · have e' := hf.2 1 (by decide) i j e
    exact (D.shift_pos hR hk (hp i) (presented_row_le hR (by decide) e')).1.2 e'
  · have e' := hf.2 2 le_rfl i j e
    exact (D.shift_pos hR hk (hp i) (presented_row_le hR le_rfl e')).2.2 e'

def AvoidSupply (rows : Rows) (E : O) : Prop :=
  ∀ l < E, ∃ δ : O, δ+l < E ∧ OpenWall rows δ ∧
    (∀ d ≤ l, rows 1 δ (δ+d)) ∧
    ∃ (c : ℕ) (f : Fin (size c) → O) (b : O),
      δ+l < b ∧ b < E ∧ pattern 2 c ∧ covers rows 2 c f ∧ (∀ i, 0 < f i ∧ f i ≤ b) ∧
      ∀ g : Fin (size c) → O, covers rows 2 c g → ∀ z, (∀ i, g i ≤ z) → b ≤ z

theorem Data.limitAtoms (D : Data rows E) (hR : presents (· ≤ 2) false rows)
    (A : AvoidSupply rows E) {l : O} (hl0 : 0 < l) (hlE : l < E)
    (h1 : rows 1 (E*ω) (E*ω+l))
    (prev : ∀ d < l, 0 < d → ¬ rows 2 (E*ω) (E*ω+d)) :
    ¬ rows 2 (E*ω) (E*ω+l) := by
  intro h2
  obtain ⟨δ,hδ,how,hdr,c,f,b,blo,bhi,hcP,hf,hfb,hmin⟩ := A l hlE
  have htop : ∀ d < l, rows 1 (E*ω) (E*ω+d) := fun d hd =>
    RnUpperWitness.rows1_between' hR le_self_add ((add_le_add_iff_left _).2 hd.le) h1
  have ca : ConstAbove rows (E*ω) l :=
    D.constAbove_root hR le_rfl D.hYmul_omega (D.hroot_omega hR htop)
  have cb : ConstAbove rows δ l := by
    intro u hu y z hy hy' hz hz'
    exact ⟨iff_of_false (how u hu y hy) (how u hu z hz),
      iff_of_false (fun h => how u hu y hy (rows2_rows1 hR h))
        (fun h => how u hu z hz (rows2_rows1 hR h))⟩
  have iso : IsoBelow rows δ (E*ω) l := by
    intro q d hqd hdl
    have i := iso_of_zeroC hR (cb.mono hdl.le) (ca.mono hdl.le) (fun e he _ => ?_)
    · exact i q d hqd (lt_add_one d)
    refine ⟨iff_of_true (hdr e (he.trans hdl.le)) (htop e (he.trans_lt hdl)),?_⟩
    rcases eq_zero_or_pos e with rfl | he0
    · simp only [add_zero]
      exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    · exact iff_of_false (RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
          (fun u hu => how u hu δ le_rfl) (lt_add_pos _ he0))
        (prev e (he.trans_lt hdl) he0)
  have havoid : ∀ z < E*ω+l, ¬ AboveCover rows c (E*ω) z := by
    intro z hz hc
    have zl : E*ω ≤ z := by
      obtain ⟨g,hg,hg'⟩ := hc
      exact (hg' ⟨0,hcP.1⟩).1.le.trans (hg' ⟨0,hcP.1⟩).2
    have eq := Ordinal.add_sub_cancel_of_le zl
    have dl : z-E*ω < l := (add_lt_add_iff_left _).1 (eq ▸ hz)
    obtain ⟨g,hg,hg'⟩ := aboveCover_shift hR iso dl (eq ▸ hc)
    exact (blo.trans_le' ((add_le_add_iff_left δ).2 dl.le)).not_ge
      (hmin g hg _ fun i => (hg' i).2)
  have hfull : ∀ z, E*ω ≤ z → z < E*ω+l → rows 1 (E*ω) z := fun z hz hz' =>
    RnUpperWitness.rows1_between' hR hz hz'.le h1
  obtain ⟨x,hx,hxr,hxa⟩ := sigma2_reach_avoid_ex hR (aboveCover_ex hR c)
    (lt_add_pos _ hl0) h2 hfull havoid
  have xE : rows 1 x (E*ω) := by
    refine Proofs.N61.rowOne_right_at_limit hR (by decide) hx ?_
      (fun d hxd hd => hxr d hxd hd)
    exact fun q hq => ⟨q+1,D.omega_principal hq D.one_lt_mul_omega,lt_add_one q⟩
  obtain ⟨j,hj,rfl⟩ := D.reacher_eq hR hx le_rfl (D.hYmul_omega x hx) hx xE
  have hh : E*(j:O)+b < E*ω :=
    (((add_lt_add_iff_left _).2 bhi).trans_eq (eps_mul_succ' E j).symm).trans
      (D.mul_nat_lt_omega (j+1))
  exact hxa _ hh (D.cover_in_finite hR hf (fun i => (hfb i).1) hj (fun i => (hfb i).2))

theorem Data.top (hR : presents (· ≤ 2) false rows) (D : Data rows E) (A : AvoidSupply rows E) :
    ∀ c < E, rows 1 (E * ω) (E * ω + c) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
  intro hc
  have hX0 : 0 < E * ω := zero_lt_one.trans D.one_lt_mul_omega
  have hzeroX : ∀ c', c' < c → 0 < c' → ¬ rows 2 (E * ω) (E * ω + c') := by
    intro c'
    induction c' using WellFoundedLT.induction with
    | ind c' prev =>
    intro hc' hc'0
    by_cases hs : ∃ z, z + 1 = c'
    · obtain ⟨z, rfl⟩ := hs
      rw [← add_assoc]
      exact RnAnFamily.not_rows2_succ_target hR D.omega_not_succ
    · exact D.limitAtoms hR A hc'0 (hc'.trans hc) (ih c' hc' (hc'.trans hc))
        (fun d hd dp => prev d hd (hd.trans hc') dp)
  refine rows1_of_copies hR hX0 fun γ hγ => ?_
  obtain ⟨K, hK⟩ := D.exists_block_above hγ
  have hk1 : 1 ≤ K + 1 := by omega
  set k := K + 1 with hk
  have hblkk := (D.blocks hR k hk1).2
  have hkE : ∀ a < E, E * (k : Ord) + a < E * ω := fun a ha =>
    (((add_lt_add_iff_left _).2 ha).trans_eq (eps_mul_succ' E k).symm).trans
      (D.mul_nat_lt_omega _)
  refine ⟨E * (k : Ord), hK, (hkE c hc).le, ?_, ?_⟩
  · intro a d had hdc
    have hdE : d < E := hdc.trans hc
    have hiso : IsoBelow rows (E * (k : Ord)) (E * ω) (d + 1) := by
      refine iso_of_zeroC hR
        (D.constAbove_root hR (D.mul_nat_lt_omega k).le D.hYmul_nat
          (fun j hj hjk y hy hy' => D.hroot_nat hR hk1 j hj hjk y hy
            (hy'.trans ((add_lt_add_iff_left _).2 hdE))))
        (D.constAbove_root hR le_rfl D.hYmul_omega
          (D.hroot_omega hR fun a' ha' => ih a' (ha'.trans hdc) ((ha'.trans hdc).trans hc)))
        fun c' hc' _ => ?_
      have hc'c : c' < c := hc'.trans_lt hdc
      refine ⟨iff_of_true (hblkk c' (hc'c.trans hc)) (ih c' hc'c (hc'c.trans hc)), ?_⟩
      rcases eq_zero_or_pos c' with h0 | hc'0
      · rw [h0, add_zero, add_zero]
        exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
      · refine iff_of_false ?_ (hzeroX c' hc'c hc'0)
        exact D.root_noRow2 hR hk1 (lt_add_pos _ hc'0)
          (fun z hz hz' => RnUpperWitness.rows1_between' hR hz hz'.le (hblkk c' (hc'c.trans hc)))
    exact hiso a d had (lt_add_one d)
  · intro u hu a ha k' hk'
    have huk : u < E * (k : Ord) := hu.trans_lt hK
    by_cases hr : ∃ j : ℕ, 1 ≤ j ∧ u = E * (j : Ord)
    · obtain ⟨j, hj, rfl⟩ := hr
      obtain ⟨h1, h2⟩ := D.hroot_nat hR hk1 j hj huk (E * (k : Ord) + a) le_self_add
        ((add_lt_add_iff_left _).2 (ha.trans hc))
      obtain ⟨h1', h2'⟩ := D.hroot_omega hR (B := c) (fun a' ha' => ih a' ha' (ha'.trans hc))
        j hj (D.mul_nat_lt_omega j) (E * ω + a) le_self_add ((add_lt_add_iff_left _).2 ha)
      rcases hk' with rfl | rfl
      · exact iff_of_true h1 h1'
      · exact iff_of_false h2 h2'
    · have hnoK : ¬ rows 1 u (E * (k : Ord) + a) := fun h =>
        hr (D.reacher_eq hR huk le_self_add (D.hYmul_nat u huk)
          (huk.trans (D.mul_nat_lt_omega k)) h)
      have hnoX : ¬ rows 1 u (E * ω + a) := fun h =>
        hr (D.reacher_eq hR (huk.trans (D.mul_nat_lt_omega k)) le_self_add
          (D.hYmul_omega u (huk.trans (D.mul_nat_lt_omega k)))
          (huk.trans (D.mul_nat_lt_omega k)) h)
      rcases hk' with rfl | rfl
      · exact iff_of_false hnoK hnoX
      · exact iff_of_false (fun h => hnoK (rows2_rows1 hR h))
          (fun h => hnoX (rows2_rows1 hR h))

theorem Data.roots (hR : presents (· ≤ 2) false rows) (D : Data rows E) (A : AvoidSupply rows E) :
    RnUpperWitness.Roots rows E where
  pos := D.pos
  lim := D.lim
  blk := fun k hk c hc => (D.blocks hR k hk).2 c hc
  top := D.top hR A


theorem Data.noBefore (D : Data rows E) (hR : presents (· ≤ 2) false rows)
    (A : AvoidSupply rows E) : ∀ d < E, 0 < d → ¬ rows 2 (E*ω) (E*ω+d) := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro hd hd0
    by_cases hs : ∃ z, z+1=d
    · obtain ⟨z,rfl⟩ := hs
      rw [←add_assoc]
      exact RnAnFamily.not_rows2_succ_target hR D.omega_not_succ
    · exact D.limitAtoms hR A hd0 hd (D.top hR A d hd)
        (fun e he ep => ih e he (he.trans hd) ep)

theorem Data.cross (D : Data rows E) (A : AvoidSupply rows E)
    (hR : presents (· ≤ 2) false rows) {M : ℕ} (hM : 1 ≤ M) {u o : O}
    (hu : u < E*(M:O)) (ho : o < E) :
    (rows 1 u (E*ω+o) ↔ rows 1 u (E*(M:O)+o)) ∧
      ¬ rows 2 u (E*ω+o) ∧ ¬ rows 2 u (E*(M:O)+o) := by
  have huω := hu.trans (D.mul_nat_lt_omega M)
  by_cases h : ∃ j : ℕ, 1 ≤ j ∧ u=E*(j:O)
  · obtain ⟨j,hj,rfl⟩ := h
    have hfin := D.hroot_nat hR hM j hj hu _ le_self_add ((add_lt_add_iff_left _).2 ho)
    have htop := D.hroot_omega hR (D.top hR A) j hj huω _ le_self_add
      ((add_lt_add_iff_left _).2 ho)
    exact ⟨iff_of_true htop.1 hfin.1,htop.2,hfin.2⟩
  have t1 : ¬ rows 1 u (E*ω+o) := fun p => h
    (D.reacher_eq hR huω le_self_add (D.hYmul_omega u huω) huω p)
  have t2 : ¬ rows 1 u (E*(M:O)+o) := fun p => h
    (D.reacher_eq hR hu le_self_add (D.hYmul_nat u hu) huω p)
  exact ⟨iff_of_false t1 t2,fun p => t1 (rows2_rows1 hR p),fun p => t2 (rows2_rows1 hR p)⟩

theorem Data.iso (D : Data rows E) (A : AvoidSupply rows E)
    (hR : presents (· ≤ 2) false rows) {M : ℕ} (hM : 1 ≤ M) :
    IsoBelow rows (E*ω) (E*(M:O)) E := by
  intro a c hac hc
  have K := iso_of_zeroC hR
    ((D.constAbove_root hR le_rfl D.hYmul_omega (D.hroot_omega hR (D.top hR A))).mono hc.le)
    ((D.constAbove_root hR (D.mul_nat_lt_omega M).le D.hYmul_nat
      (D.hroot_nat hR hM)).mono hc.le)
  refine (K (fun d hd _ => ?_)) a c hac (lt_add_one c)
  have T := D.top hR A
  have F := (D.blocks hR M hM).2
  refine ⟨iff_of_true (T d ?_) (F d ?_),?_⟩
  · exact hd.trans_lt hc
  · exact hd.trans_lt hc
  · rcases eq_zero_or_pos d with rfl | dp
    · simp only [add_zero]
      exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    · exact iff_of_false (D.noBefore hR A d (hd.trans_lt hc) dp)
        (D.root_noRow2 hR hM (lt_add_pos _ dp) (fun z hz hz' =>
          RnUpperWitness.rows1_between' hR hz hz'.le (F d (hd.trans_lt hc))))

open RnUpperWitness
open RnFirstPairWitness (push sigma_two push_map push_y push_x push_v push_inner_x push_inner_v)
/-- Forward: a universal witness block valid below `E·ω` stays valid below `E·ω + E`. -/
theorem sigma2_fwd (hR : presents (· ≤ 2) false rows) (D : Data rows E) (A : AvoidSupply rows E) {k1 k2 n : ℕ} (q : Mx)
    (hs : q.inScope (k2 + (k1 + n))) (v : ℕ → Ord)
    (hv : ∀ i < n, v i < E * ω) (x : Fin k1 → Ord) (hx : ∀ t, x t < E * ω)
    (hA : ∀ y : Fin k2 → Ord, (∀ t, y t < E * ω) → ev rows q (RnFirstPairWitness.push k2 y (RnFirstPairWitness.push k1 x v))) :
    ∀ y : Fin k2 → Ord, (∀ t, y t < E * ω + E) → ev rows q (RnFirstPairWitness.push k2 y (RnFirstPairWitness.push k1 x v)) := by
  let hE := D.roots hR A
  intro y hy
  set a : Ord := E * ω with ha
  set N := k2 + (k1 + n) with hN
  set W := RnFirstPairWitness.push k2 y (RnFirstPairWitness.push k1 x v) with hW
  have ha0 : (⊥ : Ord) < a := by rw [Ordinal.bot_eq_zero]; exact mul_omega_pos hE.pos
  let s := ((Finset.range N).filter (fun i => W i < a)).sup W
  have hslt : s < a := (Finset.sup_lt_iff ha0).2 fun i hi => (Finset.mem_filter.1 hi).2
  have hlow : ∀ i < N, W i < a → W i ≤ s := fun i hi h =>
    Finset.le_sup (f := W) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h⟩)
  obtain ⟨M, hM, hsM⟩ := exists_nat_gt hE.pos hslt
  set c : Ord := E * (M : Ord) with hc
  have hca : c < a := mul_nat_lt_omega hE.pos M
  have hWb : ∀ i < N, W i < a + E := push_bound y x v hy
    (fun t => (hx t).trans_le le_self_add) (fun i hi => (hv i hi).trans_le le_self_add)
  have hsplit : ∀ i < N, W i < c ∨ (a ≤ W i ∧ W i < a + E) := by
    intro i hi
    by_cases h : W i < a
    · exact Or.inl ((hlow i hi h).trans_lt hsM)
    · exact Or.inr ⟨not_lt.1 h, hWb i hi⟩
  have hST := tail_sameType hR (N := N) (w := W) hca.le le_rfl (D.iso A hR hM)
    (fun u hu o ho => D.cross A hR hM hu ho) hsplit
  let Ψ := tmap c a c
  have hfix : ∀ i < N, W i < a → Ψ (W i) = W i := fun i hi h =>
    if_pos ((hlow i hi h).trans_lt hsM)
  have hxfix : ∀ t, Ψ (x t) = x t := by
    intro t
    have hi : k2 + t.val < N := by have := t.isLt; omega
    have h := hfix _ hi (by rw [hW, push_x]; exact hx t)
    rwa [hW, push_x] at h
  have hvfix : ∀ t < n, Ψ (v t) = v t := by
    intro t ht
    have hi : k2 + (k1 + t) < N := by omega
    have h := hfix _ hi (by rw [hW, push_v]; exact hv t ht)
    rwa [hW, push_v] at h
  have hy' : ∀ t, Ψ (y t) < a := by
    intro t
    have hi : t.val < N := by have := t.isLt; omega
    have hyt : W t.val = y t := push_y y _ t
    rcases hsplit _ hi with h | ⟨h1, h2⟩
    · rw [hyt] at h
      change (if y t < c then y t else c + (y t - a)) < a
      rw [if_pos h]; exact h.trans hca
    · rw [hyt] at h1 h2
      change (if y t < c then y t else c + (y t - a)) < a
      rw [if_neg (not_lt.2 (hca.le.trans h1))]
      have := (add_lt_add_iff_left c).2 (sub_lt_of_lt_add' h1 h2)
      rw [hc, ← mul_nat_succ] at this
      exact this.trans (mul_nat_lt_omega hE.pos _)
  have hmap := push_map Ψ x x y v hxfix hvfix
  have h1 := hA _ hy'
  rw [eval_congr_eq hR q hs hmap] at h1
  exact (eval_congr hR q N W _ hs hST).2 h1

/-- Backward: an existential block below `E·ω + E` has a copy below `E·ω`. -/
theorem sigma2_bwd (hR : presents (· ≤ 2) false rows) (D : Data rows E) (A : AvoidSupply rows E) {k1 k2 n : ℕ} (q : Mx)
    (hs : q.inScope (k2 + (k1 + n))) (v : ℕ → Ord)
    (hv : ∀ i < n, v i < E * ω) (x : Fin k1 → Ord) (hx : ∀ t, x t < E * ω + E)
    (hB : ∀ y : Fin k2 → Ord, (∀ t, y t < E * ω + E) → ev rows q (RnFirstPairWitness.push k2 y (RnFirstPairWitness.push k1 x v))) :
    ∃ x' : Fin k1 → Ord, (∀ t, x' t < E * ω) ∧
      ∀ y' : Fin k2 → Ord, (∀ t, y' t < E * ω) → ev rows q (RnFirstPairWitness.push k2 y' (RnFirstPairWitness.push k1 x' v)) := by
  let hE := D.roots hR A
  set a : Ord := E * ω with ha
  have ha0 : (⊥ : Ord) < a := by rw [Ordinal.bot_eq_zero]; exact mul_omega_pos hE.pos
  set Wl := RnFirstPairWitness.push k1 x v with hWl
  let s := ((Finset.range (k1 + n)).filter (fun i => Wl i < a)).sup Wl
  have hslt : s < a := (Finset.sup_lt_iff ha0).2 fun i hi => (Finset.mem_filter.1 hi).2
  have hlow : ∀ i < k1 + n, Wl i < a → Wl i ≤ s := fun i hi h =>
    Finset.le_sup (f := Wl) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h⟩)
  obtain ⟨M, hM, hsM⟩ := exists_nat_gt hE.pos hslt
  set c : Ord := E * (M : Ord) with hc
  have hca : c < a := mul_nat_lt_omega hE.pos M
  set d : Ord := E * ((M + 1 : ℕ) : Ord) with hd
  have hdc : d = c + E := mul_nat_succ M
  have hda : d < a := mul_nat_lt_omega hE.pos _
  have hxlow : ∀ t, x t < a → x t < c := by
    intro t h
    have h' := hlow t.val (by have := t.isLt; omega) (by rw [hWl, push_inner_x]; exact h)
    rw [hWl, push_inner_x] at h'
    exact h'.trans_lt hsM
  have hvlow : ∀ t < n, v t < c := by
    intro t ht
    have h' := hlow (k1 + t) (by omega) (by rw [hWl, push_inner_v]; exact hv t ht)
    rw [hWl, push_inner_v] at h'
    exact h'.trans_lt hsM
  let x' : Fin k1 → Ord := fun t => if x t < a then x t else c + (x t - a)
  have hx'd : ∀ t, x' t < d := by
    intro t
    by_cases h : x t < a
    · simp only [x', if_pos h]; exact (hxlow t h).trans_le (hdc ▸ le_self_add)
    · simp only [x', if_neg h]; rw [hdc]
      exact (add_lt_add_iff_left c).2 (sub_lt_of_lt_add' (not_lt.1 h) (hx t))
  refine ⟨x', fun t => (hx'd t).trans hda, ?_⟩
  intro y' hy'
  set N := k2 + (k1 + n) with hN
  set W := RnFirstPairWitness.push k2 y' (RnFirstPairWitness.push k1 x' v) with hW
  have hWa : ∀ i < N, W i < a := push_bound y' x' v hy' (fun t => (hx'd t).trans hda) hv
  -- reflect everything below `d`
  have ha1 : ∀ z < a, z + 1 < a := by
    intro z hz
    obtain ⟨j, -, hj⟩ := exists_nat_gt hE.pos hz
    exact (Order.add_one_le_of_lt hj).trans_lt (mul_nat_lt_omega hE.pos j)
  let S := (Finset.range N).sup W
  have hS : S < a := (Finset.sup_lt_iff ha0).2 fun i hi => hWa i (Finset.mem_range.1 hi)
  let T := max d (S + 1)
  have hT : T < a := max_lt hda (ha1 S hS)
  have hWT : ∀ i < N, W i < T := fun i hi =>
    (Order.lt_add_one_iff.2 (Finset.le_sup (f := W) (Finset.mem_range.2 hi))).trans_le
      (le_max_right _ _)
  have hdT : rows 1 d T := hE.reach hR (by omega) (le_max_left _ _) hT
  have hd0 : 0 < d := mul_pos hE.pos (by exact_mod_cast Nat.succ_pos M)
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · -- no slots: the matrix sees nothing
    have hsN : q.inScope 0 := by rw [← hN0]; exact hs
    have h0 := hB (fun _ => 0) (fun t => absurd t.isLt (by omega))
    exact (eval_congr hR q 0 _ _ hsN (fun i hi => absurd hi (Nat.not_lt_zero _))).1 h0
  obtain ⟨z, hzd, hWz, hzfix⟩ := reflect_type hR hd0 hdT hNpos W hWT
  -- move the block `[c, d)` to the top block
  let y'' : Fin k2 → Ord := fun t => z t.val
  have hzpush : ∀ i < N, z i = RnFirstPairWitness.push k2 y'' (RnFirstPairWitness.push k1 x' v) i := by
    intro i hi
    by_cases h2 : i < k2
    · simp [RnFirstPairWitness.push, h2, y'']
    · have hWd : W i < d := by
        have hlt : RnFirstPairWitness.push k1 x' v (i - k2) < d := by
          have := push_bound (k2 := 0) (fun t : Fin 0 => t.elim0) x' v (β := d)
            (fun t => t.elim0) hx'd (fun j hj => (hvlow j hj).trans_le (hdc ▸ le_self_add))
            (i - k2) (by omega)
          simpa [RnFirstPairWitness.push] using this
        simpa [hW, RnFirstPairWitness.push, h2] using hlt
      rw [hzfix i hi hWd]
      simp [hW, RnFirstPairWitness.push, h2]
  have hsplit : ∀ i < N, z i < c ∨ (c ≤ z i ∧ z i < c + E) := by
    intro i hi
    by_cases h : z i < c
    · exact Or.inl h
    · exact Or.inr ⟨not_lt.1 h, hdc ▸ hzd i hi⟩
  have hST := tail_sameType hR (N := N) (w := z) (X := c) (Y := a) le_rfl hca.le
    (D.iso A hR hM).symm
    (fun u hu o ho => by
      obtain ⟨h1, h2, h3⟩ := D.cross A hR hM hu ho
      exact ⟨h1.symm, h3, h2⟩) hsplit
  let χ := tmap c c a
  have hxmap : ∀ t, χ (x' t) = x t := by
    intro t
    by_cases h : x t < a
    · have hx't : x' t = x t := if_pos h
      rw [hx't]; exact if_pos (hxlow t h)
    · have hx't : x' t = c + (x t - a) := if_neg h
      change (if x' t < c then x' t else a + (x' t - c)) = x t
      rw [hx't, if_neg (not_lt.2 le_self_add), Ordinal.add_sub_cancel,
        Ordinal.add_sub_cancel_of_le (not_lt.1 h)]
  have hvmap : ∀ t < n, χ (v t) = v t := fun t ht => if_pos (hvlow t ht)
  have hmap := push_map χ x' x y'' v hxmap hvmap
  have hyb : ∀ t, χ (y'' t) < a + E := by
    intro t
    have hi : t.val < N := by have := t.isLt; omega
    change (if z t.val < c then z t.val else a + (z t.val - c)) < a + E
    rcases hsplit _ hi with h | ⟨h1, h2⟩
    · rw [if_pos h]; exact (h.trans hca).trans_le le_self_add
    · rw [if_neg (not_lt.2 h1)]
      exact (add_lt_add_iff_left a).2 (sub_lt_of_lt_add' h1 h2)
  have h1 := hB _ hyb
  rw [eval_congr_eq hR q hs hmap] at h1
  -- `h1` is the statement at `χ ∘ (RnFirstPairWitness.push k2 y'' (RnFirstPairWitness.push k1 x' v))`; pass to `z`, then to `W`
  have h2 : ev rows q (fun i => χ (z i)) := by
    refine (eval_congr_eq hR q hs (fun i hi => ?_)).1 h1
    rw [hzpush i hi]
  have h3 : ev rows q z := (eval_congr hR q N z _ hs hST).2 h2
  exact (eval_congr hR q N W z hs hWz).2 h3



/-! ### 5. The pair -/

/-- The original two-block comparison, with structural exclusions in place of a finite cap. -/
theorem pair_of_cover_supply (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    (A : AvoidSupply rows E) : rows 2 (E*ω) (E*ω+E) := by
  let hE := D.roots hR A
  have hab : rows 1 (E * ω) (E * ω + E) := hE.top_end hR
  have hsig := ((hR.2 1 one_pos (show (1 : ℕ) ≤ 2 by decide) _ _).1 hab).2
  rw [hR.2 2 two_pos le_rfl]
  refine ⟨le_self_add, ?_⟩
  intro blocks hlen n p hs v hv
  match blocks, hlen with
  | [], _ => exact hsig [] (by simp) n p hs v hv
  | [k1], _ => exact hsig [k1] (by simp) n p hs v hv
  | [k1, k2], _ =>
    have hs' : p.inScope (k2 + (k1 + n)) := by
      have e : [k1, k2].sum + n = k2 + (k1 + n) := by simp; omega
      rwa [e] at hs
    rw [RnFirstPairWitness.sigma_two, RnFirstPairWitness.sigma_two]
    constructor
    · rintro ⟨x, hx, hA⟩
      exact ⟨x, fun t => (hx t).trans_le le_self_add,
        sigma2_fwd hR D A p hs' v hv x hx hA⟩
    · rintro ⟨x, hx, hB⟩
      exact sigma2_bwd hR D A p hs' v hv x hx hB
  | _ :: _ :: _ :: _, h => exact absurd h (by simp)


private abbrev nativeRows := RnWilken313.rows
private theorem nativeR : presents (· ≤ 2) false nativeRows := RnWilken313.presents_rows

theorem seedData {c : ℕ} {α : O} (S : SeedAt c α) (hα : 0 < α) :
    Data nativeRows (ε_ α) where
  ow := S.openAt
  ap := eps_ap _
  gtP := RnSigmaExactUnconditional.P_lt_eps hα
  reach := S.reaches

theorem seedAvoid {a : ℕ} {α : O} (S : SeedAt a α) :
    AvoidSupply nativeRows (ε_ α) := by
  intro l hl
  obtain ⟨δ,_,hlδ,how,hr⟩ := S.principal_reacher l hl
  obtain ⟨c,hc,hz,hb,he⟩ := S.cofinal_positive_codes hlδ
  obtain ⟨⟨w,hw,hwp,hW⟩,_⟩ := positiveTop_of_zeroEdge hc hz
  refine ⟨δ,hlδ,how,hr,c,w,canonicalValue 2 c,hb,he,hc,hw,
    fun i => ⟨hwp i,hW.2 ⟨i,rfl⟩⟩,?_⟩
  intro g hg z hin
  let j : Fin (size c) := ⟨size c-1,Nat.sub_lt hc.1 Nat.one_pos⟩
  have hj : IsGreatest (Set.range g) (g j) := by
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hg.1.monotone (show i.val ≤ size c-1 by have := i.isLt;omega)
  have hv := codeValue_valueIs nativeR hc
  rw [codeValue_eq_canonical nativeR hc] at hv
  exact (hv.2 ⟨g,hg,hj⟩).trans (hin j)

theorem nextSeedAt : SeedAt seed ((ω : O)^ω+1) :=
  ⟨seed_pattern,seed_zeroEdge,seed_top_lt,seed_nfp⟩

theorem nextBand_data : Data nativeRows bandEnd :=
  seedData nextSeedAt (zero_lt_one.trans_le le_add_self)

theorem nextBand_avoid : AvoidSupply nativeRows bandEnd := seedAvoid nextSeedAt

theorem nextBand_pair : nativeRows 2 (bandEnd*ω) (bandEnd*(ω+1)) := by
  rw [mul_add_one]
  exact pair_of_cover_supply nativeR nextBand_data nextBand_avoid

theorem nextBand_native_top (d : O) (hd : d < bandEnd) :
    nativeRows 1 (bandEnd*ω) (bandEnd*ω+d) :=
  nextBand_data.top nativeR nextBand_avoid d hd

open DotCompilerEpsCnfIndex

private theorem inner_cover {c m : ℕ} {f : Fin (size (layer c m)) → O}
    (hf : covers nativeRows 2 (layer c m) f) : covers nativeRows 2 c (f ∘ intoLayer c m) := by
  refine ⟨fun _ _ h => hf.1 (Nat.add_lt_add_right h 1),?_⟩
  intro k hk i j r
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · exact hf.1.monotone (Nat.add_le_add_right (show i.val ≤ j.val from r) 1)
  · have hi := i.isLt
    have hj := j.isLt
    exact hf.2 k hk (intoLayer c m i) (intoLayer c m j)
      ((layer_rel hp hk (by omega : i.val+1 < size c+m+2) (by omega : j.val+1 < size c+m+2)).2
        (Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega,by simpa only [Nat.add_sub_cancel] using r⟩)))

private theorem outer_cover {c m : ℕ} {a b e : O} {g : Fin (size c) → O}
    (hg : covers nativeRows 2 c g) (ha : ∀ i, a < g i) (hb : ∀ i, g i < b)
    (ab : a < b) (r : nativeRows 2 a b) (re : nativeRows 1 a e) (room : b+(m : O) ≤ e) :
    ∃ f : Fin (size (layer c m)) → O, covers nativeRows 2 (layer c m) f ∧
      f (layerFirst c m)=a ∧ f (layerLast c m)≤e := by
  let f (i : Fin (size (layer c m))) : O :=
    if z : i.val=0 then a else if h : i.val≤size c then
      g ⟨i.val-1, by omega⟩ else b+((i.val-(size c+1) : ℕ):O)
  have f0 : f (layerFirst c m) = a := rfl
  have fn : f (layerLast c m) = b+(m : O) := by
    have h0 : size c+m+1 ≠ 0 := by omega
    have hs : ¬ size c+m+1≤size c := by omega
    have hsub : size c+m+1-(size c+1)=m := by omega
    simp only [f,layerLast,dif_neg h0,dif_neg hs,hsub]
  have mono : StrictMono f := by
    intro i j hh
    have ij : i.val<j.val := hh
    have j0 : j.val≠0 := by omega
    by_cases i0 : i.val=0
    · by_cases js : j.val≤size c
      · simpa only [f,dif_pos i0,dif_neg j0,dif_pos js] using ha ⟨j.val-1,by omega⟩
      · simpa only [f,dif_pos i0,dif_neg j0,dif_neg js] using ab.trans_le
          (show b≤b+((j.val-(size c+1) : ℕ):O) from le_self_add)
    · by_cases is : i.val≤size c
      · by_cases js : j.val≤size c
        · simp only [f,dif_neg i0,dif_neg j0,dif_pos is,dif_pos js]
          exact hg.1 (show i.val-1 < j.val-1 by omega)
        · simp only [f,dif_neg i0,dif_neg j0,dif_pos is,dif_neg js]
          exact (hb _).trans_le le_self_add
      · have js : ¬ j.val≤size c := by omega
        simp only [f,dif_neg i0,dif_neg j0,dif_neg is,dif_neg js]
        apply (add_lt_add_iff_left b).2
        exact_mod_cast (show i.val-(size c+1) < j.val-(size c+1) by omega)
  refine ⟨f,⟨mono,?_⟩,f0,fn ▸ room⟩
  intro k hk i j h
  rcases Nat.eq_zero_or_pos k with rfl | kp
  · exact mono.monotone (show i≤j from h)
  have hi : i.val < size c+m+2 := by simpa only [layer_size] using i.isLt
  have hj : j.val < size c+m+2 := by simpa only [layer_size] using j.isLt
  rcases (layer_rel kp hk hi hj).1 h with ei | ⟨i0, k1 | je⟩ | ⟨ip,is,jp,js,grel⟩
  · obtain rfl : i=j := Fin.ext ei
    exact row_reflexive nativeR kp hk _
  · subst k
    have jl : j ≤ layerLast c m := by change j.val ≤ size c+m+1;omega
    have ia : f i=a := by simp only [f,dif_pos i0]
    rw [ia]
    have lo : a≤ f j := by
      rw [←f0]
      exact mono.monotone (Nat.zero_le _)
    exact (laws nativeR).between re lo ((mono.monotone jl).trans (fn ▸ room))
  · have ja : f j=b := by
      have j0 : j.val≠0 := by omega
      have js : ¬ size c+1≤size c := by omega
      simp only [f,dif_neg j0,je,dif_neg js,Nat.sub_self,Nat.cast_zero,add_zero]
    have ia : f i=a := by simp only [f,dif_pos i0]
    rw [ia,ja]
    exact presented_row_down nativeR hk le_rfl hk r
  · have i0 : i.val≠0 := by omega
    have j0 : j.val≠0 := by omega
    simp only [f,dif_neg i0,dif_neg j0,dif_pos is,dif_pos js]
    exact hg.2 k hk _ _ grel

def appendCode (c : ℕ) : ℕ :=
  encodeMatrix 2 (size c+1) fun k i j =>
    if i < size c ∧ j < size c then
      if k = 0 then decide (i ≤ j) else rawRowBit c k i j
    else decide (i=j)

theorem append_eq (c : ℕ) : appendCode c = addIsolatedTop 2 c := by
  unfold appendCode addIsolatedTop
  congr 1
  funext k i j
  split_ifs with h z
  · subst k; simp [rel]
  · apply Bool.eq_iff_iff.2
    rw [rawRowBit_spec c k i j z,decide_eq_true_eq]
  · rfl

theorem layer_top_of_seed {c : ℕ} {α : O} (S : SeedAt c α) (hα : 0 < α) :
    canonicalValue 2 (layer c 0) ≤ ε_ α*(ω+1) := by
  let D := seedData S hα
  let A := seedAvoid S
  have pair := pair_of_cover_supply nativeR D A
  have rp : nativeRows 2 ((ε_ α)*ω) ((ε_ α)*(ω+1)) := by
    rwa [mul_add_one]
  obtain ⟨⟨f,hf,hpos,hTop⟩,_⟩ := positiveTop_of_zeroEdge S.pat S.zeroEdge
  have cap : ∀ i, f i ≤ canonicalValue 2 c := fun i => hTop.2 ⟨i,rfl⟩
  have inner := D.cover_in_finite nativeR hf hpos (by decide : 1≤1) cap
  simp only [Nat.cast_one,mul_one] at inner
  obtain ⟨g,hg,hgb⟩ := aboveCover_shift nativeR
    (by simpa only [Nat.cast_one,mul_one] using
      D.iso A nativeR (by decide : 1≤1))
    S.cap inner
  have hG (i) : g i < (ε_ α)*(ω+1) := (hgb i).2.trans_lt (by
    rw [mul_add_one]
    exact (add_lt_add_iff_left _).2 S.cap)
  have hab : (ε_ α)*ω < (ε_ α)*(ω+1) := by
    rw [mul_add_one];exact lt_add_of_pos_right _ D.pos
  obtain ⟨w,hw,_,he⟩ := outer_cover (c:=c) (m:=0) hg (fun i => (hgb i).1) hG hab rp
    (rows2_rows1 nativeR rp) (by simp)
  have H : IsGreatest (Set.range w) (w (layerLast c 0)) := by
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    have j : i.val < size (layer c 0) := i.isLt
    have j2 : i.val < size c+0+2 := by simpa only [layer_size] using j
    exact hw.1.monotone (show i.val ≤ size c+0+1 by omega)
  have hPatt := layer_pattern S.pat 0
  have val := codeValue_valueIs nativeR hPatt
  rw [codeValue_eq_canonical nativeR hPatt] at val
  exact (val.2 ⟨w,hw,H⟩).trans he

theorem positive_layer_zeroEdge (c : ℕ) : HasZeroEdge (layer c 0) := by
  refine ⟨size c+1,by omega,by rw [layer_size];omega,?_⟩
  exact (layer_rel (by decide) (by decide) (by omega : 0 < size c+0+2)
    (by omega : size c+1 < size c+0+2)).2 (Or.inr (Or.inl ⟨rfl,Or.inr rfl⟩))

theorem layer_index_of_seed {c : ℕ} {β : O} (S : SeedAt c (β+1))
    (I : valueIndex (asValue c S.pat) = ε_ β+1) :
    valueIndex (asValue (layer c 0) (layer_pattern S.pat 0)) = ε_ (β+1) := by
  have hp : (ω : O)^valueIndex (asValue (layer c 0) (layer_pattern S.pat 0)) =
    valueIndex (asValue (layer c 0) (layer_pattern S.pat 0)) := by
    apply side_edge_epsilon (k:=size (c)+1)
    · rw [layer_size];omega
    · omega
    · exact layer_pair _ _
    · rw [layer_size,show size (c)+0+2-1=size (c)+0+1 by omega]
      exact layer_span _ _
  obtain ⟨q,hq⟩ := epsilon_in_range hp
  let hPatt := layer_pattern S.pat 0
  have hv := codeValue_valueIs nativeR hPatt
  rw [codeValue_eq_canonical nativeR hPatt] at hv
  obtain ⟨⟨f,hf,hT⟩,_⟩ := hv
  have hInner := inner_cover hf
  let j : Fin (size c) := ⟨size c-1,Nat.sub_lt S.pat.1 Nat.one_pos⟩
  have hj : IsGreatest (Set.range (f ∘ intoLayer c 0)) ((f ∘ intoLayer c 0) j) := by
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hInner.1.monotone (show i.val ≤ size c-1 by have := i.isLt;omega)
  have hseed := codeValue_valueIs nativeR S.pat
  rw [codeValue_eq_canonical nativeR S.pat] at hseed
  have lo : (asValue c S.pat).val ≤ (asValue (layer c 0) (layer_pattern S.pat 0)).val := by
    change canonicalValue 2 c ≤ canonicalValue 2 (layer (c) 0)
    exact (hseed.2 ⟨_,hInner,hj⟩).trans (hT.2 ⟨_,rfl⟩)
  have low := (valueIndex_le_iff (asValue c S.pat) (asValue (layer c 0) (layer_pattern S.pat 0))).2 lo
  have up := (RnIndexCalibration.valueIndex_le_val (asValue (layer c 0) (layer_pattern S.pat 0))).trans
    (layer_top_of_seed S (zero_lt_one.trans_le le_add_self))
  rw [I,←hq] at low
  rw [←hq] at up
  have up' : ε_ q < ε_ ((β+1)+1) :=
    up.trans_lt (RnSigmaExactUnconditional.eps_mul_omega_add_one_lt_eps_succ _)
  have lq : β < q := (veblen_right_strictMono 1).lt_iff_lt.1 ((lt_add_one (ε_ β)).trans_le low)
  have uq := (veblen_right_strictMono 1).lt_iff_lt.1 up'
  have eq : q = β+1 := le_antisymm (Order.lt_add_one_iff.1 uq) (Order.add_one_le_of_lt lq)
  rw [←hq,eq]

def atomCode : ℕ := layer (appendCode edgeCode) 0

theorem atom_pattern : pattern 2 atomCode := by
  unfold atomCode
  rw [append_eq]
  exact layer_pattern seed_pattern 0

theorem atom_top_upper : canonicalValue 2 atomCode ≤ bandEnd*(ω+1) := by
  unfold atomCode
  rw [append_eq]
  exact layer_top_of_seed nextSeedAt (zero_lt_one.trans_le le_add_self)

theorem atom_index : valueIndex (asValue atomCode atom_pattern) = bandEnd := by
  have ecs : appendCode edgeCode = seed := append_eq edgeCode
  have elem : atomCode = layer seed 0 := congrArg (fun k => layer k 0) ecs
  have eqv : asValue atomCode atom_pattern =
      asValue (layer seed 0) (layer_pattern seed_pattern 0) :=
    Subtype.ext (congrArg (canonicalValue 2) elem)
  rw [eqv]
  exact layer_index_of_seed nextSeedAt seed_index

#print axioms Data.limitAtoms
#print axioms Data.top
#print axioms pair_of_cover_supply
#print axioms nextBand_pair
#print axioms nextBand_native_top
#print axioms layer_top_of_seed
#print axioms layer_index_of_seed
#print axioms atom_index
end LogicUnity.CrossRepo.DotCompilerNextPair

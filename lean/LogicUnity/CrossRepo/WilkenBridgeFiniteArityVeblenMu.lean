import LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerMu

namespace LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec V LexLt V_pad base_fixes V_lt_svo svoStep svo_eq_iSup)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open HeightStopsTernaryVeblen Wilken2021W22Witness

noncomputable section
set_option maxHeartbeats 1500000

abbrev Ω : O := stdΩ 1

/-! ### 1. Basic ordinal & Cantor-normal-form helpers -/

private theorem omega_lt_epsilon {x : O} (E : (ω:O)^x = x) : (ω:O) < x := by
  calc
    (ω:O) = (ω:O)^(1:O) := (opow_one _).symm
    _ < (ω:O)^x := (isNormal_opow one_lt_omega0).strictMono (admissible_epsilon E).1
    _ = x := E

private theorem sub_opow_log_lt {y : O} (hy : 0 < y) : y - (ω:O)^(log ω y) < y := by
  let p : O := (ω:O)^(log ω y)
  have hple : p ≤ y := opow_log_le_self ω hy.ne'
  have hp_pos : 0 < p := opow_pos _ omega0_pos
  have hlt : y < p * ω := by
    simpa only [p, Order.succ_eq_add_one, opow_add_one] using lt_opow_succ_log_self one_lt_omega0 y
  have hle : y - p ≤ y := Ordinal.sub_le_self y p
  refine hle.lt_of_ne ?_
  intro heq
  have hadd : p + y = y := by
    calc
      p + y = p + (y - p) := by rw [heq]
      _ = y := Ordinal.add_sub_cancel_of_le hple
  have hmul (n : ℕ) : p * (n:O) + y = y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add_one, add_assoc, hadd, ih]
  have hle_w : p * ω ≤ y := by
    rw [(Ordinal.isNormal_mul_right hp_pos).apply_of_isSuccLimit isSuccLimit_omega0]
    refine Ordinal.iSup_le fun z => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 z.2
    rw [hn]
    exact le_self_add.trans (hmul n).le
  exact hlt.not_ge hle_w

private theorem principal_le_opow_log {q y : O} (hq : IsPrincipal (· + ·) q)
    (hq0 : q ≠ 0) (hlep : q ≤ y) : q ≤ (ω:O)^(log ω y) := by
  have hy0 : y ≠ 0 := (pos_iff_ne_zero.2 hq0).trans_le hlep |>.ne'
  have hq_eq : q = (ω:O)^(log ω q) := by
    obtain ⟨e, rfl⟩ := (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hq).resolve_left hq0
    rw [Ordinal.log_opow one_lt_omega0]
  rw [hq_eq]
  exact (isNormal_opow one_lt_omega0).monotone (Ordinal.log_mono_right ω hlep)

private theorem dvd_add_of_dvd {q A p : O} (hA : q ∣ A) (hp : q ∣ p) : q ∣ A + p := by
  rcases hA with ⟨u, rfl⟩
  rcases hp with ⟨v, rfl⟩
  exact ⟨u + v, (mul_add q u v).symm⟩

private theorem omega_dvd_Omega : (ω:O) ∣ Ω :=
  principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
    (stdLadder.principal 1) (stdLadder.pos 1).ne' omega0_lt_Ω₁.le

private theorem mod_add_of_omega_dvd {x η : O} (hx : (ω:O) ∣ x) : (x + η) % ω = η % ω := by
  rcases hx with ⟨q, rfl⟩
  exact Ordinal.mul_add_mod_self ω q η

private theorem limPart_add_of_omega_dvd {x η : O} (hx : (ω:O) ∣ x) :
    limPart (x + η) = x + limPart η := by
  have h1 := limPart_add_mod (x + η)
  have h2 := limPart_add_mod η
  rw [mod_add_of_omega_dvd hx] at h1
  have h3 : limPart (x + η) + η % ω = (x + limPart η) + η % ω := by
    rw [h1, add_assoc, h2]
  have hlt : η % ω < ω := Ordinal.mod_lt η omega0_ne_zero
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hlt
  rw [hk] at h3
  clear hlt hk h1 h2
  induction k with
  | zero => simpa only [Nat.cast_zero, add_zero] using h3
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc,
      ← Order.succ_eq_add_one, ← Order.succ_eq_add_one] at h3
    exact ih (Order.succ_injective h3)

private theorem limPart_le (x : O) : limPart x ≤ x :=
  le_self_add.trans_eq (limPart_add_mod x)

private theorem limPart_eq_zero_of_lt_omega {x : O} (hx : x < ω) : limPart x = 0 := by
  by_contra hne
  obtain ⟨q, hq⟩ := omega0_dvd_limPart x
  have hq0 : 0 < q := pos_iff_ne_zero.2 fun h0 => hne (by rw [hq, h0, mul_zero])
  have hle : ω ≤ limPart x := by
    rw [hq]
    calc
      ω = ω * 1 := (mul_one ω).symm
      _ ≤ ω * q := mul_le_mul_right (Order.one_le_iff_pos.2 hq0) ω
  exact hx.not_ge (hle.trans (limPart_le x))

private theorem limPart_pos_of_omega_le {x : O} (hx : ω ≤ x) : 0 < limPart x := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h := limPart_add_mod x
  rw [h0, zero_add] at h
  exact (Ordinal.mod_lt x omega0_ne_zero).not_ge (h.symm ▸ hx)

private theorem baseΩ_one_eq_Omega {a : O} (aΩ : a < Ω) : (baseΩ a) 1 = Ω := by
  have hΩ_eq : Ω = baseΩ 1 1 := by rw [baseΩ_one]
  have hbc1 : baseCard 1 = Cardinal.aleph0 := by
    unfold baseCard
    exact max_eq_left (by simp)
  have hcard : a.card ≤ Cardinal.aleph0 := by
    have hlt : a < (Order.succ Cardinal.aleph0).ord := by
      simpa only [hΩ_eq, baseΩ_succ, Nat.zero_add, Function.iterate_one, hbc1] using aΩ
    exact Order.le_of_lt_succ (Cardinal.lt_ord.1 hlt)
  have hbc : baseCard a = Cardinal.aleph0 := by
    unfold baseCard
    exact max_eq_left hcard
  rw [hΩ_eq, baseΩ_succ, baseΩ_succ, hbc, hbc1]

private theorem isSuccLimit_iff_ne_zero_and_add_one_lt {x : O} :
    Order.IsSuccLimit x ↔ x ≠ 0 ∧ ∀ b < x, b + 1 < x := by
  constructor
  · intro h
    refine ⟨by simpa [bot_eq_zero] using h.ne_bot, fun b hb => ?_⟩
    simpa only [Order.succ_eq_add_one] using h.succ_lt hb
  · rintro ⟨hx0, h⟩
    refine ⟨by simpa [bot_eq_zero] using hx0, fun b hbc => ?_⟩
    exact hbc.2 (lt_add_one b) (h b hbc.1)

private theorem exists_add_one_of_pos_not_limit {c : O} (hc : 0 < c)
    (hlim : ¬ Order.IsSuccLimit c) : ∃ c' : O, c = c' + 1 := by
  rw [isSuccLimit_iff_ne_zero_and_add_one_lt] at hlim
  push Not at hlim
  obtain ⟨b, hbc, hle⟩ := hlim hc.ne'
  exact ⟨b, le_antisymm hle (Order.add_one_le_of_lt hbc)⟩

private theorem isSuccLimit_opow_omega0 {r : O} (hr : 0 < r) :
    Order.IsSuccLimit ((ω:O)^r) := by
  rw [isSuccLimit_iff_ne_zero_and_add_one_lt]
  refine ⟨(opow_pos r omega0_pos).ne', fun b hb => ?_⟩
  have h1lt : (1:O) < (ω:O)^r := by
    calc
      (1:O) < (ω:O) := one_lt_omega0
      _ = (ω:O)^(1:O) := (opow_one _).symm
      _ ≤ (ω:O)^r := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 hr)
  exact isPrincipal_add_omega0_opow r hb h1lt

private theorem isSuccLimit_add_iff_right {p c : O} (hc : 0 < c) :
    Order.IsSuccLimit (p + c) ↔ Order.IsSuccLimit c := by
  rw [isSuccLimit_iff_ne_zero_and_add_one_lt, isSuccLimit_iff_ne_zero_and_add_one_lt]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨hc.ne', fun b hb => ?_⟩
    have hlt := h (p + b) ((add_lt_add_iff_left p).2 hb)
    rw [add_assoc] at hlt
    exact (add_lt_add_iff_left p).1 hlt
  · rintro ⟨hc0, h⟩
    refine ⟨fun hz => hc0 (add_eq_zero_iff.1 hz).2, fun b hb => ?_⟩
    rcases lt_or_ge b p with hbp | hpb
    · have h1 : b + 1 ≤ p := Order.add_one_le_of_lt hbp
      exact h1.trans_lt (lt_add_of_pos_right p hc)
    · have hsub : b - p < c := by
        have := (Ordinal.add_sub_cancel_of_le hpb).symm ▸ hb
        exact (add_lt_add_iff_left p).1 this
      have hlt := h (b - p) hsub
      calc
        b + 1 = p + (b - p) + 1 := by rw [Ordinal.add_sub_cancel_of_le hpb]
        _ = p + ((b - p) + 1) := add_assoc _ _ _
        _ < p + c := (add_lt_add_iff_left p).2 hlt

private theorem cnf_last_term {c : O} (hc : 0 < c) :
    ∃ q r : O, r ≤ c ∧ c = q + (ω:O)^r ∧ (r = 0 ↔ ¬ Order.IsSuccLimit c) := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
  let p : O := (ω:O)^(log ω c)
  have hple : p ≤ c := opow_log_le_self ω hc.ne'
  let c₂ : O := c - p
  have hceq : c = p + c₂ := (Ordinal.add_sub_cancel_of_le hple).symm
  by_cases hc₂ : c₂ = 0
  · have hcp : c = p := by rw [hceq, hc₂, add_zero]
    refine ⟨0, log ω c, log_le_self ω c, ?_, ?_⟩
    · rw [zero_add]; exact hcp
    · constructor
      · intro hr0 hlim
        have hp_eq : p = (ω:O)^(log ω c) := rfl
        have hc1 : c = 1 := by rw [hcp, hp_eq, hr0, opow_zero]
        rw [hc1, isSuccLimit_iff_ne_zero_and_add_one_lt] at hlim
        have := hlim.2 0 zero_lt_one
        rw [zero_add] at this
        exact lt_irrefl _ this
      · intro hnlim
        by_contra hr0
        have hpos : 0 < log ω c := pos_iff_ne_zero.2 hr0
        exact hnlim (hcp ▸ isSuccLimit_opow_omega0 hpos)
  · have hc₂_pos : 0 < c₂ := pos_iff_ne_zero.2 hc₂
    have hc₂_lt : c₂ < c := sub_opow_log_lt hc
    obtain ⟨q, r, hrc₂, hqeq, hiff⟩ := ih c₂ hc₂_lt hc₂_pos
    refine ⟨p + q, r, hrc₂.trans hc₂_lt.le, ?_, ?_⟩
    · rw [hceq, hqeq, add_assoc]
    · rw [hiff, hceq, isSuccLimit_add_iff_right hc₂_pos]

/-! ### 2. `polyAt` and exact `theta` for general finite-arity Veblen values below `Ω` -/

/-- Base-`b` polynomial matching `HeightThetaSvo.poly` when `b = Ω`. -/
def polyAt (b : O) : List O → O → O
  | [], y => y
  | c :: l, y => b ^ ((l.length : O) + 1) * c + polyAt b l y

theorem polyAt_nil (b y : O) : polyAt b [] y = y := rfl

theorem polyAt_cons (b c : O) (l : List O) (y : O) :
    polyAt b (c :: l) y = b ^ ((l.length : O) + 1) * c + polyAt b l y := rfl

theorem polyAt_Omega (l : List O) (y : O) : polyAt Ω l y = poly l y := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [polyAt_cons, poly_cons, ih]

theorem polyAt_add (b : O) (l : List O) (y z : O) :
    polyAt b l (y + z) = polyAt b l y + z := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [polyAt_cons, polyAt_cons, ih, add_assoc]

private theorem natCast_succ_eq_one_add (n : ℕ) : ((n : O) + 1) = (1 : O) + (n : O) := by
  rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.add_comm]

theorem polyAt_append_singleton (b : O) (l : List O) (η : O) :
    polyAt b (l ++ [η]) 0 = b * polyAt b l η := by
  induction l with
  | nil =>
    simp [polyAt_cons, polyAt_nil, opow_one, add_zero]
  | cons c l ih =>
    rw [List.cons_append, polyAt_cons, polyAt_cons, ih, mul_add, ← mul_assoc]
    congr 2
    rw [List.length_append, List.length_singleton]
    have h1 : (((l.length + 1 : ℕ) : O) + 1) = (1 : O) + ((l.length : O) + 1) := by
      have hL : (((l.length + 1 : ℕ) : O) + 1) = ((l.length + 2 : ℕ) : O) := by
        push_cast; rw [add_assoc, one_add_one_eq_two]
      have hR : (1 : O) + ((l.length : O) + 1) = ((1 + (l.length + 1) : ℕ) : O) := by
        push_cast; rfl
      rw [hL, hR]; congr 1; omega
    rw [h1, opow_add, opow_one]

theorem polyAt_zero_dvd (b : O) (l : List O) : b ∣ polyAt b l 0 := by
  induction l with
  | nil => exact dvd_zero b
  | cons c l ih =>
    rw [polyAt_cons]
    have hd : b ∣ b ^ ((l.length : O) + 1) * c := by
      rw [natCast_succ_eq_one_add, opow_add, opow_one, mul_assoc]
      exact dvd_mul_right b _
    exact dvd_add_of_dvd hd ih

theorem poly_append_singleton_div_Omega (l : List O) (η : O) :
    poly (l ++ [η]) 0 / Ω = poly l η := by
  rw [← polyAt_Omega, polyAt_append_singleton, polyAt_Omega,
    Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne']

/-- Exact `theta` evaluation for any finite-arity Veblen value `b = V (ω ^ ·) l₀ 0`
which is an ε-number below `Ω` strictly above all its coefficients. -/
theorem V_exact_theta (l₀ : List O)
    (Eb : (ω:O)^(V (ω ^ ·) l₀ 0) = V (ω ^ ·) l₀ 0)
    (hlt : V (ω ^ ·) l₀ 0 < Ω)
    (hcoeff : ∀ c ∈ l₀, c < V (ω ^ ·) l₀ 0) :
    theta stdΩ 2 0 (poly l₀ 0) = V (ω ^ ·) l₀ 0 := by
  let b := V (ω ^ ·) l₀ 0
  have wn : IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
  have wp : (0:O) < (ω:O)^(0:O) := by simp
  have coeff_lt_Omega : ∀ c ∈ l₀, c < Ω := fun c hc => (hcoeff c hc).trans hlt
  have low : b ≤ theta stdΩ 2 0 (poly l₀ 0) :=
    V_le_theta_poly coeff_lt_Omega Ω₁_pos
  have Ac : poly l₀ 0 < Ω^ω := poly_lt_opow_omega coeff_lt_Omega Ω₁_pos
  have b1 := (admissible_epsilon Eb).1
  have bp := b1.pos
  have closedPow : ∀ r < b, (ω:O)^r < b := fun r hr =>
    (wn.strictMono hr).trans_eq Eb
  have hull : ∀ {u : O}, C stdΩ 2 0 (poly l₀ 0) b u → PolyLt b u := by
    refine polyLt_of_hull bp hlt.le (principal_of_eps Eb) closedPow ?_
    intro ξ ξA Ξ
    obtain ⟨l', y', ll, yy, rfl⟩ := Ξ (ξA.trans Ac)
    let m := max l'.length l₀.length
    let p := List.replicate (m - l'.length) 0 ++ l'
    let q := List.replicate (m - l₀.length) 0 ++ l₀
    have len : p.length = q.length := by
      simp only [p, q, List.length_append, List.length_replicate]; omega
    have PB : ∀ c ∈ p, c < b := by
      intro c hc
      rcases List.mem_append.1 hc with L | L
      · rw [List.eq_of_mem_replicate L]; exact bp
      · exact ll c L
    have QB : ∀ c ∈ q, c < Ω := by
      intro c hc
      rcases List.mem_append.1 hc with L | L
      · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
      · exact coeff_lt_Omega c L
    have pp : poly p y' = poly l' y' := poly_pad _ _ _
    have qp : poly q 0 = poly l₀ 0 := poly_pad _ _ _
    have cmp : poly p y' < poly q 0 := by rw [pp, qp]; exact ξA
    have Lex : LexLt p q := by
      rcases (poly_lt_iff_lex len (fun c hc => (PB c hc).trans hlt) QB (yy.trans hlt) Ω₁_pos).1 cmp with H | ⟨_, J⟩
      · exact H
      · exact (not_lt_bot J).elim
    have T : b = V (ω ^ ·) q 0 := congrFun (V_pad wn wp (m - l₀.length) l₀).symm 0
    have Vt : V (ω ^ ·) p (y' + 1) < b := by
      rw [T]
      exact V_lt_of_lexLt wn wp len Lex (fun c hc => T ▸ PB c hc)
        (T ▸ ((principal_of_eps Eb) yy b1))
    have L := theta_poly_le_V_succ (fun c hc => (PB c hc).trans hlt) (yy.trans hlt) (Vt.trans hlt)
    rw [pp] at L
    exact L.trans_lt Vt
  have H : ∀ z, C stdΩ 2 0 (poly l₀ 0) b z → z < Ω → z < b := by
    intro z Z zΩ
    have hz : z < Ω^ω := zΩ.trans (by
      simpa only [opow_one] using (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
    obtain ⟨l, y, _, Y, rfl⟩ := hull Z hz
    rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
    exact Y
  exact (theta_le_of_candidate (by decide) ⟨hlt, H, poly_mem_C bp hlt.le hcoeff bp⟩).antisymm low

private theorem argD_of_theta_lt_opow_Omega {a d : O}
    (hlt : d < Ω^Ω)
    (htheta : theta stdΩ 2 0 d = a)
    (hdvd : Ω ∣ d) :
    argD stdΩ a = d := by
  let L := stdLadder
  have A2 : d < thetaSup stdΩ 2 1 :=
    hlt.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n := 2) (j := 1) L (by decide) 3)
  have dD : d < thetaLimSup stdΩ 1 := A2.trans_le
    (Ordinal.le_iSup (fun n => thetaSup stdΩ (n + 2) 1) 0)
  have eval : thetaLim stdΩ 0 d = a := by
    rw [thetaLim_eq L (by decide) A2, htheta]
  rw [← eval]
  have U := theta0_argD L (s := 0) (d := d) (by simpa only [add_zero] using dD) hdvd (L.pos 1)
  simpa only [add_zero] using U

/-! ### 3. General `IT` evaluation on `poly l y` and `Ω^ω` -/

/-- No ordinal `x ≤ a * ω` lies in an `EpsTail` above an ε-number `a`. -/
theorem not_epsTail_of_le_mul_omega {a x : O} (E : IsEps a) (hx : x ≤ a * ω) :
    ¬ EpsTail a x := by
  rintro ⟨δ, n, hδ, haδ, rfl⟩
  have ha1 : a + 1 ≤ δ := Order.add_one_le_of_lt haδ
  have hle : a * ω ≤ δ := by
    calc
      a * ω = (ω:O)^(a + 1) := by rw [opow_add_one, E]
      _ ≤ (ω:O)^δ := opow_le_opow_right omega0_pos ha1
      _ = δ := hδ
  have hδ_eq : δ = a * ω := le_antisymm (le_self_add.trans hx) hle
  have h1_lt_a : (1:O) < a := (admissible_epsilon E).1
  have hlt1 : a + 1 < a * ω := by
    calc
      a + 1 < a + a := (add_lt_add_iff_left a).2 h1_lt_a
      _ = a * (2:O) := by rw [← one_add_one_eq_two, mul_add, mul_one]
      _ < a * ω := (Ordinal.isNormal_mul_right h1_lt_a.pos).strictMono (natCast_lt_omega0 2)
  have hlt2 : a * ω < (ω:O)^(a * ω) := by
    calc
      a * ω = (ω:O)^(a + 1) := by rw [opow_add_one, E]
      _ < (ω:O)^(a * ω) := (isNormal_opow one_lt_omega0).strictMono hlt1
  rw [← hδ_eq, hδ] at hlt2
  exact lt_irrefl _ hlt2

theorem IT_add_lt_base {a : O} (y : O) :
    ∀ {A A' : O},
      a ≤ A →
      A ≠ 0 →
      (∀ q, IsPrincipal (· + ·) q → q ≠ 0 → q ≤ y → q ∣ A ∧ q ∣ A') →
      (∃ n, IT stdΩ (baseΩ a) n A A') →
      y < a →
      ∃ n, IT stdΩ (baseΩ a) n (A + y) (A' + y) := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
  intro A A' hAge hAne hdiv hIT hya
  by_cases hy0 : y = 0
  · subst hy0; simpa only [add_zero] using hIT
  · have hypos : 0 < y := pos_iff_ne_zero.2 hy0
    let p : O := (ω:O)^(log ω y)
    have hp_princ : IsPrincipal (· + ·) p := Ordinal.isPrincipal_add_omega0_opow _
    have hp_ne : p ≠ 0 := (opow_pos _ omega0_pos).ne'
    have hp_le : p ≤ y := opow_log_le_self ω hy0
    have hp_lt_a : p < a := hp_le.trans_lt hya
    obtain ⟨hpA, hpA'⟩ := hdiv p hp_princ hp_ne hp_le
    obtain ⟨n, hn⟩ := hIT
    have hstep : ∃ m, IT stdΩ (baseΩ a) m (A + p) (A' + p) := by
      refine ⟨n + 0 + 1, ?_⟩
      exact IT.add (by rw [baseΩ_zero]; exact hAge.trans le_self_add) hp_princ hp_ne hpA hAne
        hn (IT.par (by simpa only [baseΩ_zero] using hp_lt_a)) hpA'
    let y₂ : O := y - p
    have hy₂_lt : y₂ < y := sub_opow_log_lt hypos
    have hy_eq : y = p + y₂ := (Ordinal.add_sub_cancel_of_le hp_le).symm
    have hdiv₂ : ∀ q, IsPrincipal (· + ·) q → q ≠ 0 → q ≤ y₂ → q ∣ A + p ∧ q ∣ A' + p := by
      intro q hq hq0 hqy₂
      have hqy : q ≤ y := hqy₂.trans (Ordinal.sub_le_self y p)
      have hqp : q ≤ p := principal_le_opow_log hq hq0 hqy
      have hqdvd_p : q ∣ p := principal_dvd_of_le hq hq0 hp_princ hp_ne hqp
      obtain ⟨hqA, hqA'⟩ := hdiv q hq hq0 hqy
      exact ⟨dvd_add_of_dvd hqA hqdvd_p, dvd_add_of_dvd hqA' hqdvd_p⟩
    have hrec := ih y₂ hy₂_lt (hAge.trans le_self_add)
      (by intro h; exact hp_ne ((add_eq_zero_iff.1 h).2))
      hdiv₂ hstep (hy₂_lt.trans hya)
    simpa only [hy_eq, add_assoc] using hrec

private theorem IT_Omega_mul_nat {a : O} (E : IsEps a) (aI : a < oneInf stdΩ) (m : ℕ) :
    ∃ n, IT stdΩ (baseΩ a) n (Ω * (m : O)) (a * (m : O)) := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  have aΩ : a < Ω := aI.trans (oneInf_lt L)
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    simpa only [Nat.cast_zero, mul_zero, baseΩ_zero] using IT.par (Ω := stdΩ) (Ωα := baseΩ a) (one_lt_of_eps E).pos
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨1, ?_⟩
      simpa only [Nat.zero_add, Nat.cast_one, mul_one, baseΩ_zero] using IT_Omega_shift L M 0
    | succ k =>
      obtain ⟨j, hT⟩ := ih
      have hU : IT stdΩ (baseΩ a) 1 Ω a := by
        simpa only [baseΩ_zero] using IT_Omega_shift L M 0
      have hp : (0:O) < ((k + 1 : ℕ) : O) := by exact_mod_cast Nat.succ_pos k
      have am : (baseΩ a) 0 ≤ Ω * ((k + 1 : ℕ) : O) + Ω := by
        rw [baseΩ_zero]
        exact aΩ.le.trans le_add_self
      refine ⟨j + 1 + 1, ?_⟩
      simpa only [Nat.cast_succ, mul_add_one] using
        IT.add am (L.principal 1) (L.pos 1).ne' (dvd_mul_right _ _)
          (mul_pos (L.pos 1) hp).ne' hT hU (dvd_mul_right _ _)

private theorem IT_Omega_mul_nat_add {a : O} (E : IsEps a) (aI : a < oneInf stdΩ)
    (m : ℕ) {r : O} (hr : r < a) :
    ∃ n, IT stdΩ (baseΩ a) n (Ω * (m : O) + r) (a * (m : O) + r) := by
  cases m with
  | zero =>
    refine ⟨0, ?_⟩
    simpa only [Nat.cast_zero, mul_zero, zero_add, baseΩ_zero] using IT.par (Ω := stdΩ) (Ωα := baseΩ a) hr
  | succ k =>
    let L := stdLadder
    have aΩ : a < Ω := aI.trans (oneInf_lt L)
    have hpos : (0:O) < ((k + 1 : ℕ) : O) := by exact_mod_cast Nat.succ_pos k
    have ha_le : a ≤ Ω * ((k + 1 : ℕ) : O) := by
      calc
        a ≤ Ω := aΩ.le
        _ = Ω * (1:O) := (mul_one Ω).symm
        _ ≤ Ω * ((k + 1 : ℕ) : O) := mul_le_mul_right (Order.one_le_iff_pos.2 hpos) Ω
    refine IT_add_lt_base r ha_le (mul_pos (L.pos 1) hpos).ne' ?_ (IT_Omega_mul_nat E aI (k + 1)) hr
    intro q hq hq0 hqr
    have hqa : q ≤ a := (hqr.trans_lt hr).le
    have hqΩ : q ≤ Ω := hqa.trans aΩ.le
    exact ⟨dvd_mul_of_dvd_left (principal_dvd_of_le hq hq0 (L.principal 1) (L.pos 1).ne' hqΩ) _,
      dvd_mul_of_dvd_left (principal_dvd_of_le hq hq0 (principal_of_eps E) (one_lt_of_eps E).pos.ne' hqa) _⟩

/-- Core single-monomial `IT` step: for any `m : ℕ` and `r < a`,
`ι_{1,a}(Ω^(m+1) * ω^r) = a^(m+1) * ω^r`. -/
theorem IT_Omega_opow_mul_opow {a : O} (E : IsEps a) (aI : a < oneInf stdΩ)
    (m : ℕ) {r : O} (hr : r < a) :
    ∃ n, IT stdΩ (baseΩ a) n (Ω ^ ((m + 1 : ℕ) : O) * (ω:O)^r)
      (a ^ ((m + 1 : ℕ) : O) * (ω:O)^r) := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  have aΩ : a < Ω := aI.trans (oneInf_lt L)
  have ap : 0 < a := (one_lt_of_eps E).pos
  have hmΩ : (m : O) < Ω := (natCast_lt_omega0 m).trans omega0_lt_Ω₁
  have hrΩ : r < Ω := hr.trans aΩ
  have harg_lt_Ωsq : Ω * (m : O) + r < Ω * Ω := by
    calc
      Ω * (m : O) + r < Ω * (m : O) + Ω := (add_lt_add_iff_left _).2 hrΩ
      _ = Ω * ((m : O) + 1) := by rw [mul_add_one]
      _ < Ω * Ω := (Ordinal.isNormal_mul_right (L.pos 1)).strictMono (L.add_one_lt hmΩ)
  have hdom2 : Ω * (m : O) + r < Wilken2021.dom stdΩ 2 1 := by
    rw [Wilken2021.dom, if_neg (by decide : ¬ 1 + 1 < (2:ℕ))]
    exact harg_lt_Ωsq.trans (mul_lt_Ω₂ Ω₁_lt_Ω₂ Ω₁_lt_Ω₂)
  have hsup : Ω * (m : O) + r < thetaLimSup stdΩ 2 :=
    (harg_lt_Ωsq.trans (mul_lt_Ω₂ Ω₁_lt_Ω₂ Ω₁_lt_Ω₂)).trans (Omega_lt_thetaLimSup L 1)
  have hLHS : thetaLim stdΩ 1 (Ω * (m : O) + r) = Ω ^ ((m + 1 : ℕ) : O) * (ω:O)^r := by
    rw [thetaLim_eq_of_lt_dom L (by decide : (1:ℕ) < 2) hdom2,
      theta_std_two_one_mul_add hmΩ hrΩ]
    congr 2
    rw [Nat.cast_succ, natCast_succ_eq_one_add]
  have hamr_lt_aw : a * (m : O) + r < a * ω := by
    calc
      a * (m : O) + r < a * (m : O) + a := (add_lt_add_iff_left _).2 hr
      _ = a * ((m : O) + 1) := by rw [mul_add_one]
      _ < a * ω := (Ordinal.isNormal_mul_right ap).strictMono
        (by exact_mod_cast natCast_lt_omega0 (m + 1))
  have hamr_lt_Ω : a * (m : O) + r < (baseΩ a) 1 := by
    rw [baseΩ_one_eq_Omega aΩ]
    exact hamr_lt_aw.trans (mul_lt_Ω₁ aΩ omega0_lt_Ω₁)
  have hlog : log ω ((baseΩ a) 0) = a := by
    rw [baseΩ_zero]
    have h := log_opow one_lt_omega0 a
    rwa [E] at h
  have hRHS : thetaLim (baseΩ a) 0 (a * (m : O) + r) = a ^ ((m + 1 : ℕ) : O) * (ω:O)^r := by
    rw [thetaLim_zero_eq_opow M _ hamr_lt_Ω, hlog,
      expoT_of_not_tail (by rw [E]; exact not_epsTail_of_le_mul_omega E hamr_lt_aw.le),
      ← add_assoc]
    have h1 : a + a * (m : O) = a * ((m + 1 : ℕ) : O) := by
      rw [Nat.cast_succ, natCast_succ_eq_one_add, mul_add, mul_one]
    rw [h1, opow_add, opow_mul, E]
  obtain ⟨n, hn⟩ := IT_Omega_mul_nat_add E aI m hr
  refine ⟨n + 1, ?_⟩
  have hth := IT.theta (Ω := stdΩ) (Ωα := baseΩ a) (k := 0) hsup hn
  rwa [hLHS, hRHS] at hth

private theorem principal_opow_mul_opow {b : O} (Eb : (ω:O)^b = b) (m : ℕ) (r : O) :
    IsPrincipal (· + ·) (b ^ ((m + 1 : ℕ) : O) * (ω:O)^r) := by
  have heq : b ^ ((m + 1 : ℕ) : O) * (ω:O)^r = (ω:O)^(b * ((m + 1 : ℕ) : O) + r) := by
    rw [opow_add, opow_mul, Eb]
  rw [heq]
  exact isPrincipal_add_omega0_opow _

private theorem isEps_Omega : IsEps Ω := by
  have hlim : Order.IsSuccLimit Ω := by
    rw [isSuccLimit_iff_ne_zero_and_add_one_lt]
    exact ⟨(stdLadder.pos 1).ne', fun b hb => stdLadder.add_one_lt hb⟩
  refine le_antisymm ?_ (right_le_opow Ω one_lt_omega0)
  rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
  refine Ordinal.iSup_le fun x => ?_
  have hx : x.1 < stdΩ 1 := x.2
  have hθ_lt : thetaLim stdΩ 0 x.1 < stdΩ 1 :=
    thetaLim_lt stdLadder (by simpa only [zero_add] using dom0_of_lt stdLadder hx)
  have hle : (ω : O) ^ x.1 ≤ thetaLim stdΩ 0 x.1 := by
    rw [thetaLim_zero_eq_opow stdLadder x.1 hx]
    apply opow_le_opow_right omega0_pos
    unfold expoT
    split_ifs
    · exact le_self_add
    · exact le_add_self
  exact (hle.trans_lt hθ_lt).le

/-- Additive closure for monomials `Ω^(m+1) * c` with `c < a`. -/
private theorem IT_add_Omega_opow_mul {a : O} (E : IsEps a) (aI : a < oneInf stdΩ) (m : ℕ) (c : O) :
    ∀ {A A' : O},
      a ≤ A →
      A ≠ 0 →
      (∀ r < a, (ω:O)^r ≤ c →
        Ω ^ ((m + 1 : ℕ) : O) * (ω:O)^r ∣ A ∧ a ^ ((m + 1 : ℕ) : O) * (ω:O)^r ∣ A') →
      (∃ n, IT stdΩ (baseΩ a) n A A') →
      c < a →
      ∃ n, IT stdΩ (baseΩ a) n (A + Ω ^ ((m + 1 : ℕ) : O) * c)
        (A' + a ^ ((m + 1 : ℕ) : O) * c) := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
  intro A A' hAge hAne hdiv hIT hca
  by_cases hc0 : c = 0
  · subst hc0; simpa only [mul_zero, add_zero] using hIT
  · have hcpos : 0 < c := pos_iff_ne_zero.2 hc0
    let r : O := log ω c
    have hr_lt : r < a := (log_le_self ω c).trans_lt hca
    let p : O := (ω:O)^r
    have hp_le : p ≤ c := opow_log_le_self ω hc0
    let P : O := Ω ^ ((m + 1 : ℕ) : O) * p
    let P' : O := a ^ ((m + 1 : ℕ) : O) * p
    have hP_princ : IsPrincipal (· + ·) P := principal_opow_mul_opow isEps_Omega m r
    have hP_ne : P ≠ 0 := (mul_pos (opow_pos _ (stdLadder.pos 1)) (opow_pos _ omega0_pos)).ne'
    obtain ⟨hPA, hPA'⟩ := hdiv r hr_lt hp_le
    obtain ⟨n, hn⟩ := hIT
    obtain ⟨k, hk⟩ := IT_Omega_opow_mul_opow E aI m hr_lt
    have hstep : ∃ j, IT stdΩ (baseΩ a) j (A + P) (A' + P') := by
      refine ⟨n + k + 1, ?_⟩
      exact IT.add (by rw [baseΩ_zero]; exact hAge.trans le_self_add) hP_princ hP_ne hPA hAne hn hk hPA'
    let c₂ : O := c - p
    have hc₂_lt : c₂ < c := sub_opow_log_lt hcpos
    have hc_eq : c = p + c₂ := (Ordinal.add_sub_cancel_of_le hp_le).symm
    have hdiv₂ : ∀ r' < a, (ω:O)^r' ≤ c₂ →
        Ω ^ ((m + 1 : ℕ) : O) * (ω:O)^r' ∣ A + P ∧ a ^ ((m + 1 : ℕ) : O) * (ω:O)^r' ∣ A' + P' := by
      intro r' hr' hle'
      have hle_c : (ω:O)^r' ≤ c := hle'.trans (Ordinal.sub_le_self c p)
      have hr'_le_r : r' ≤ r := (opow_le_opow_iff_right one_lt_omega0).1
        (principal_le_opow_log (isPrincipal_add_omega0_opow r') (opow_pos _ omega0_pos).ne' hle_c)
      have hpr'_dvd_p : (ω:O)^r' ∣ p :=
        principal_dvd_of_le (isPrincipal_add_omega0_opow r') (opow_pos _ omega0_pos).ne'
          (isPrincipal_add_omega0_opow r) (opow_pos _ omega0_pos).ne'
          (opow_le_opow_right omega0_pos hr'_le_r)
      obtain ⟨hA1, hA'1⟩ := hdiv r' hr' hle_c
      exact ⟨dvd_add_of_dvd hA1 (mul_dvd_mul_left _ hpr'_dvd_p),
        dvd_add_of_dvd hA'1 (mul_dvd_mul_left _ hpr'_dvd_p)⟩
    have hrec := ih c₂ hc₂_lt (hAge.trans le_self_add)
      (by intro h; exact hP_ne ((add_eq_zero_iff.1 h).2))
      hdiv₂ hstep (hc₂_lt.trans hca)
    simpa only [hc_eq, mul_add, add_assoc, P, P'] using hrec

private theorem IT_Omega_opow_mul_pos {a : O} (E : IsEps a) (aI : a < oneInf stdΩ)
    (m : ℕ) {c : O} (hc0 : 0 < c) (hca : c < a) :
    ∃ n, IT stdΩ (baseΩ a) n (Ω ^ ((m + 1 : ℕ) : O) * c) (a ^ ((m + 1 : ℕ) : O) * c) := by
  let r : O := log ω c
  have hr_lt : r < a := (log_le_self ω c).trans_lt hca
  let p : O := (ω:O)^r
  have hp_le : p ≤ c := opow_log_le_self ω hc0.ne'
  let c₂ : O := c - p
  have hc_eq : c = p + c₂ := (Ordinal.add_sub_cancel_of_le hp_le).symm
  have hc₂_lt : c₂ < c := sub_opow_log_lt hc0
  have aΩ : a < Ω := aI.trans (oneInf_lt stdLadder)
  have hAge : a ≤ Ω ^ ((m + 1 : ℕ) : O) * p := by
    calc
      a ≤ Ω := aΩ.le
      _ = Ω ^ (1:O) := (opow_one Ω).symm
      _ ≤ Ω ^ ((m + 1 : ℕ) : O) := opow_le_opow_right (stdLadder.pos 1) (by exact_mod_cast Nat.succ_pos m)
      _ = Ω ^ ((m + 1 : ℕ) : O) * 1 := (mul_one _).symm
      _ ≤ Ω ^ ((m + 1 : ℕ) : O) * p := mul_le_mul_right (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)) _
  have hAne : Ω ^ ((m + 1 : ℕ) : O) * p ≠ 0 :=
    (mul_pos (opow_pos _ (stdLadder.pos 1)) (opow_pos _ omega0_pos)).ne'
  have hdiv : ∀ r' < a, (ω:O)^r' ≤ c₂ →
      Ω ^ ((m + 1 : ℕ) : O) * (ω:O)^r' ∣ Ω ^ ((m + 1 : ℕ) : O) * p ∧
      a ^ ((m + 1 : ℕ) : O) * (ω:O)^r' ∣ a ^ ((m + 1 : ℕ) : O) * p := by
    intro r' _ hle'
    have hle_c : (ω:O)^r' ≤ c := hle'.trans (Ordinal.sub_le_self c p)
    have hr'_le_r : r' ≤ r := (opow_le_opow_iff_right one_lt_omega0).1
      (principal_le_opow_log (isPrincipal_add_omega0_opow r') (opow_pos _ omega0_pos).ne' hle_c)
    have hpr'_dvd_p : (ω:O)^r' ∣ p :=
      principal_dvd_of_le (isPrincipal_add_omega0_opow r') (opow_pos _ omega0_pos).ne'
        (isPrincipal_add_omega0_opow r) (opow_pos _ omega0_pos).ne'
        (opow_le_opow_right omega0_pos hr'_le_r)
    exact ⟨mul_dvd_mul_left _ hpr'_dvd_p, mul_dvd_mul_left _ hpr'_dvd_p⟩
  have hrec := IT_add_Omega_opow_mul E aI m c₂ hAge hAne hdiv (IT_Omega_opow_mul_opow E aI m hr_lt) (hc₂_lt.trans hca)
  simpa only [hc_eq, mul_add] using hrec

private theorem opow_mul_opow_dvd_opow_mul {b : O} (Eb : (ω:O)^b = b)
    {k m : ℕ} (hkm : k < m) {r c : O} (hr : r < b) :
    b ^ ((k + 1 : ℕ) : O) * (ω:O)^r ∣ b ^ ((m + 1 : ℕ) : O) * c := by
  have hb_pos : 0 < b := (one_lt_of_eps Eb).pos
  have hle : b ^ ((k + 1 : ℕ) : O) * (ω:O)^r ≤ b ^ ((m + 1 : ℕ) : O) := by
    calc
      b ^ ((k + 1 : ℕ) : O) * (ω:O)^r
        = (ω:O)^(b * ((k + 1 : ℕ) : O) + r) := by rw [opow_add, opow_mul, Eb]
      _ ≤ (ω:O)^(b * ((k + 1 : ℕ) : O) + b) :=
          opow_le_opow_right omega0_pos ((add_le_add_iff_left _).2 hr.le)
      _ = (ω:O)^(b * ((k + 2 : ℕ) : O)) := by
            congr 1; rw [show ((k + 2 : ℕ) : O) = ((k + 1 : ℕ) : O) + 1 by norm_cast, mul_add_one]
      _ = b ^ ((k + 2 : ℕ) : O) := by rw [opow_mul, Eb]
      _ ≤ b ^ ((m + 1 : ℕ) : O) :=
          opow_le_opow_right hb_pos (by exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hkm))
  have hdvd : b ^ ((k + 1 : ℕ) : O) * (ω:O)^r ∣ b ^ ((m + 1 : ℕ) : O) :=
    principal_dvd_of_le (principal_opow_mul_opow Eb k r)
      (mul_pos (opow_pos _ hb_pos) (opow_pos _ omega0_pos)).ne'
      (by
        have heq : b ^ ((m + 1 : ℕ) : O) = (ω:O)^(b * ((m + 1 : ℕ) : O)) := by rw [opow_mul, Eb]
        rw [heq]; exact isPrincipal_add_omega0_opow _)
      (opow_pos _ hb_pos).ne' hle
  exact dvd_mul_of_dvd_left hdvd c

/-- Helper: adding `poly l y` on the right of `A` when `A` is divisible by every monomial of degree `≤ l.length`. -/
private theorem IT_add_poly {a : O} (E : IsEps a) (aI : a < oneInf stdΩ) (l : List O) :
    ∀ {A A' y : O},
      a ≤ A →
      A ≠ 0 →
      (∀ (k : ℕ) (r : O), k < l.length → r < a →
        Ω ^ ((k + 1 : ℕ) : O) * (ω:O)^r ∣ A ∧ a ^ ((k + 1 : ℕ) : O) * (ω:O)^r ∣ A') →
      (∀ q, IsPrincipal (· + ·) q → q ≠ 0 → q ≤ y → q ∣ A ∧ q ∣ A') →
      (∃ n, IT stdΩ (baseΩ a) n A A') →
      (∀ c ∈ l, c < a) →
      y < a →
      ∃ n, IT stdΩ (baseΩ a) n (A + poly l y) (A' + polyAt a l y) := by
  induction l with
  | nil =>
    intro A A' y hAge hAne _ hdivY hIT _ hya
    simpa only [poly_nil, polyAt_nil] using IT_add_lt_base y hAge hAne hdivY hIT hya
  | cons c l ih =>
    intro A A' y hAge hAne hdivL hdivY hIT hcl hya
    have hc_lt : c < a := hcl c List.mem_cons_self
    have hl_lt : ∀ x ∈ l, x < a := fun x hx => hcl x (List.mem_cons_of_mem _ hx)
    have hstep : ∃ n, IT stdΩ (baseΩ a) n
        (A + Ω ^ ((l.length + 1 : ℕ) : O) * c) (A' + a ^ ((l.length + 1 : ℕ) : O) * c) := by
      refine IT_add_Omega_opow_mul E aI l.length c hAge hAne ?_ hIT hc_lt
      intro r hr _
      exact hdivL l.length r (Nat.lt_succ_self l.length) hr
    have hAge' : a ≤ A + Ω ^ ((l.length + 1 : ℕ) : O) * c := hAge.trans le_self_add
    have hAne' : A + Ω ^ ((l.length + 1 : ℕ) : O) * c ≠ 0 := by
      intro h; exact hAne ((add_eq_zero_iff.1 h).1)
    have hdivL' : ∀ (k : ℕ) (r : O), k < l.length → r < a →
        Ω ^ ((k + 1 : ℕ) : O) * (ω:O)^r ∣ A + Ω ^ ((l.length + 1 : ℕ) : O) * c ∧
        a ^ ((k + 1 : ℕ) : O) * (ω:O)^r ∣ A' + a ^ ((l.length + 1 : ℕ) : O) * c := by
      intro k r hk hr
      obtain ⟨hA, hA'⟩ := hdivL k r (Nat.lt_succ_of_lt hk) hr
      have aΩ : a < Ω := aI.trans (oneInf_lt stdLadder)
      exact ⟨dvd_add_of_dvd hA (opow_mul_opow_dvd_opow_mul isEps_Omega hk (hr.trans aΩ)),
        dvd_add_of_dvd hA' (opow_mul_opow_dvd_opow_mul E hk hr)⟩
    have hdivY' : ∀ q, IsPrincipal (· + ·) q → q ≠ 0 → q ≤ y →
        q ∣ A + Ω ^ ((l.length + 1 : ℕ) : O) * c ∧
        q ∣ A' + a ^ ((l.length + 1 : ℕ) : O) * c := by
      intro q hq hq0 hqy
      obtain ⟨hA, hA'⟩ := hdivY q hq hq0 hqy
      have aΩ : a < Ω := aI.trans (oneInf_lt stdLadder)
      have hqa : q ≤ a := (hqy.trans_lt hya).le
      have hqΩ : q ≤ Ω := hqa.trans aΩ.le
      have hq_dvd_Ωpow : q ∣ Ω ^ ((l.length + 1 : ℕ) : O) * c := by
        have hqΩ' : q ∣ Ω := principal_dvd_of_le hq hq0 (stdLadder.principal 1) (stdLadder.pos 1).ne' hqΩ
        have hΩpow : Ω ∣ Ω ^ ((l.length + 1 : ℕ) : O) := by
          rw [Nat.cast_succ, natCast_succ_eq_one_add, opow_add, opow_one]; exact dvd_mul_right _ _
        exact dvd_mul_of_dvd_left (hqΩ'.trans hΩpow) c
      have hq_dvd_apow : q ∣ a ^ ((l.length + 1 : ℕ) : O) * c := by
        have hqa' : q ∣ a := principal_dvd_of_le hq hq0 (principal_of_eps E) (one_lt_of_eps E).pos.ne' hqa
        have hapow : a ∣ a ^ ((l.length + 1 : ℕ) : O) := by
          rw [Nat.cast_succ, natCast_succ_eq_one_add, opow_add, opow_one]; exact dvd_mul_right _ _
        exact dvd_mul_of_dvd_left (hqa'.trans hapow) c
      exact ⟨dvd_add_of_dvd hA hq_dvd_Ωpow, dvd_add_of_dvd hA' hq_dvd_apow⟩
    have hrec := ih hAge' hAne' hdivL' hdivY' hstep hl_lt hya
    simpa only [poly_cons, polyAt_cons, Nat.cast_succ, add_assoc] using hrec

/-- General `IT` evaluation on any polynomial `poly (d :: rest) y` with `0 < d < a`,
all coefficients `< a`, and `y < a`: `ι_{1,a}(poly (d :: rest) y) = polyAt a (d :: rest) y`. -/
theorem IT_poly {a : O} (E : IsEps a) (aI : a < oneInf stdΩ)
    {d : O} (hd0 : 0 < d) (rest : List O) {y : O}
    (hcoeff : ∀ c ∈ d :: rest, c < a) (hya : y < a) :
    ∃ n, IT stdΩ (baseΩ a) n (poly (d :: rest) y) (polyAt a (d :: rest) y) := by
  have hd_lt : d < a := hcoeff d List.mem_cons_self
  have hrest_lt : ∀ c ∈ rest, c < a := fun c hc => hcoeff c (List.mem_cons_of_mem _ hc)
  have aΩ : a < Ω := aI.trans (oneInf_lt stdLadder)
  have hAge : a ≤ Ω ^ ((rest.length + 1 : ℕ) : O) * d := by
    calc
      a ≤ Ω := aΩ.le
      _ = Ω ^ (1:O) := (opow_one Ω).symm
      _ ≤ Ω ^ ((rest.length + 1 : ℕ) : O) :=
        opow_le_opow_right (stdLadder.pos 1) (by exact_mod_cast Nat.succ_pos rest.length)
      _ = Ω ^ ((rest.length + 1 : ℕ) : O) * 1 := (mul_one _).symm
      _ ≤ Ω ^ ((rest.length + 1 : ℕ) : O) * d :=
        mul_le_mul_right (Order.one_le_iff_pos.2 hd0) _
  have hAne : Ω ^ ((rest.length + 1 : ℕ) : O) * d ≠ 0 :=
    (mul_pos (opow_pos _ (stdLadder.pos 1)) hd0).ne'
  have hdivL : ∀ (k : ℕ) (r : O), k < rest.length → r < a →
      Ω ^ ((k + 1 : ℕ) : O) * (ω:O)^r ∣ Ω ^ ((rest.length + 1 : ℕ) : O) * d ∧
      a ^ ((k + 1 : ℕ) : O) * (ω:O)^r ∣ a ^ ((rest.length + 1 : ℕ) : O) * d := by
    intro k r hk hr
    exact ⟨opow_mul_opow_dvd_opow_mul isEps_Omega hk (hr.trans aΩ),
      opow_mul_opow_dvd_opow_mul E hk hr⟩
  have hdivY : ∀ q, IsPrincipal (· + ·) q → q ≠ 0 → q ≤ y →
      q ∣ Ω ^ ((rest.length + 1 : ℕ) : O) * d ∧
      q ∣ a ^ ((rest.length + 1 : ℕ) : O) * d := by
    intro q hq hq0 hqy
    have hqa : q ≤ a := (hqy.trans_lt hya).le
    have hqΩ : q ≤ Ω := hqa.trans aΩ.le
    have hqΩ' : q ∣ Ω := principal_dvd_of_le hq hq0 (stdLadder.principal 1) (stdLadder.pos 1).ne' hqΩ
    have hqa' : q ∣ a := principal_dvd_of_le hq hq0 (principal_of_eps E) (one_lt_of_eps E).pos.ne' hqa
    have hΩpow : Ω ∣ Ω ^ ((rest.length + 1 : ℕ) : O) := by
      rw [Nat.cast_succ, natCast_succ_eq_one_add, opow_add, opow_one]; exact dvd_mul_right _ _
    have hapow : a ∣ a ^ ((rest.length + 1 : ℕ) : O) := by
      rw [Nat.cast_succ, natCast_succ_eq_one_add, opow_add, opow_one]; exact dvd_mul_right _ _
    exact ⟨dvd_mul_of_dvd_left (hqΩ'.trans hΩpow) d, dvd_mul_of_dvd_left (hqa'.trans hapow) d⟩
  have hrec := IT_add_poly E aI rest hAge hAne hdivL hdivY
    (IT_Omega_opow_mul_pos E aI rest.length hd0 hd_lt) hrest_lt hya
  simpa only [poly_cons, polyAt_cons, Nat.cast_succ] using hrec

/-! ### 4. Exact `chi` classification for `polyAt a init y` -/

/-- The last nonzero entry of a coefficient list, if any. -/
def lastNonzero : List O → Option O
  | [] => none
  | c :: l =>
    match lastNonzero l with
    | some x => some x
    | none => if c = 0 then none else some c

theorem lastNonzero_mem {l : List O} {c : O} (h : lastNonzero l = some c) :
    0 < c ∧ c ∈ l := by
  induction l with
  | nil => simp [lastNonzero] at h
  | cons x rest ih =>
    simp only [lastNonzero] at h
    cases hr : lastNonzero rest with
    | some y =>
      rw [hr] at h
      cases h
      obtain ⟨hy0, hym⟩ := ih hr
      exact ⟨hy0, List.mem_cons_of_mem _ hym⟩
    | none =>
      rw [hr] at h
      by_cases hx0 : x = 0
      · simp [hx0] at h
      · simp [hx0] at h
        subst h
        exact ⟨pos_iff_ne_zero.2 hx0, List.mem_cons_self⟩

theorem lastNonzero_eq_some_of_head_pos {d : O} (hd : 0 < d) (rest : List O) :
    ∃ c : O, lastNonzero (d :: rest) = some c ∧ 0 < c ∧ c ∈ d :: rest := by
  cases h : lastNonzero (d :: rest) with
  | some c => exact ⟨c, rfl, lastNonzero_mem h⟩
  | none =>
    simp only [lastNonzero] at h
    cases hr : lastNonzero rest with
    | some y => rw [hr] at h; cases h
    | none => rw [hr] at h; simp [hd.ne'] at h

theorem polyAt_add_tail (a : O) (l : List O) (y : O) :
    polyAt a l y = polyAt a l 0 + y := by
  induction l with
  | nil => simp [polyAt]
  | cons c rest ih =>
    simp only [polyAt_cons, ih, add_assoc]

theorem polyAt_eq_zero_of_lastNonzero_none (a : O) {l : List O} (h : lastNonzero l = none) :
    polyAt a l 0 = 0 := by
  induction l with
  | nil => simp [polyAt]
  | cons c rest ih =>
    simp only [lastNonzero] at h
    cases hr : lastNonzero rest with
    | some y => rw [hr] at h; cases h
    | none =>
      rw [hr] at h
      have hc : c = 0 := by
        by_contra hc0
        simp [hc0] at h
      simp [polyAt_cons, hc, ih hr]

theorem polyAt_ne_zero_of_lastNonzero_some {a : O} (ha : 0 < a) {l : List O} {c : O}
    (h : lastNonzero l = some c) : polyAt a l 0 ≠ 0 := by
  induction l generalizing c with
  | nil => simp [lastNonzero] at h
  | cons x rest ih =>
    simp only [lastNonzero] at h
    cases hr : lastNonzero rest with
    | some y =>
      rw [hr] at h
      have hne := ih hr
      intro hz
      exact hne ((add_eq_zero_iff.1 hz).2)
    | none =>
      rw [hr] at h
      by_cases hx0 : x = 0
      · simp [hx0] at h
      · have hxpos : 0 < x := pos_iff_ne_zero.2 hx0
        have hpos : 0 < a ^ ((rest.length : O) + 1) * x :=
          mul_pos (opow_pos _ ha) hxpos
        intro hz
        exact hpos.ne' ((add_eq_zero_iff.1 hz).1)

private theorem a_mul_nat_add_lt_Omega {a : O} (aΩ : a < Ω) (k : ℕ) {r : O} (hr : r < a) :
    a * ((k + 1 : ℕ) : O) + r < Ω := by
  have h1 : a * ((k + 1 : ℕ) : O) < Ω :=
    mul_lt_Ω₁ aΩ ((natCast_lt_omega0 (k + 1)).trans omega0_lt_Ω₁)
  exact stdLadder.principal 1 h1 (hr.trans aΩ)

theorem chi_a_opow_nat {a : O} (E : IsEps a) (aI : a < oneInf stdΩ) (k : ℕ) :
    chi (baseΩ a) (a ^ ((k + 1 : ℕ) : O)) = 1 := by
  have aΩ : a < Ω := aI.trans (oneInf_lt stdLadder)
  have hL : Ladder (baseΩ a) := baseLadder (.inr E)
  have hpow : a ^ ((k + 1 : ℕ) : O) = (ω:O) ^ (a * ((k + 1 : ℕ) : O)) := by
    conv_lhs => rw [← E]
    rw [← opow_mul]
  have hlt : a * ((k + 1 : ℕ) : O) < (baseΩ a) 1 := by
    rw [baseΩ_one_eq_Omega aΩ]
    exact mul_lt_Ω₁ aΩ ((natCast_lt_omega0 (k + 1)).trans omega0_lt_Ω₁)
  rw [hpow, chi_opow hL E hlt, Nat.cast_succ, mul_add_one,
    chi_add hL _ (one_lt_of_eps E).pos.ne']
  simpa [baseΩ_zero] using (chi_Omega0 (Ω := baseΩ a))

theorem chi_a_opow_mul_opow {a : O} (E : IsEps a) (aI : a < oneInf stdΩ) (k : ℕ)
    {r : O} (hr0 : 0 < r) (hra : r < a) :
    chi (baseΩ a) (a ^ ((k + 1 : ℕ) : O) * (ω:O)^r) = 0 := by
  have aΩ : a < Ω := aI.trans (oneInf_lt stdLadder)
  have hL : Ladder (baseΩ a) := baseLadder (.inr E)
  have hpow : a ^ ((k + 1 : ℕ) : O) * (ω:O)^r = (ω:O) ^ (a * ((k + 1 : ℕ) : O) + r) := by
    rw [opow_add, opow_mul, E]
  have hlt : a * ((k + 1 : ℕ) : O) + r < (baseΩ a) 1 := by
    rw [baseΩ_one_eq_Omega aΩ]
    exact a_mul_nat_add_lt_Omega aΩ k hra
  rw [hpow, chi_opow hL E hlt, chi_add hL _ hr0.ne']
  exact chi_of_lt (by simpa [baseΩ_zero] using hra)

theorem chi_a_opow_mul_pos {a : O} (E : IsEps a) (aI : a < oneInf stdΩ) (k : ℕ)
    {c : O} (hc0 : 0 < c) (hca : c < a) :
    chi (baseΩ a) (a ^ ((k + 1 : ℕ) : O) * c) = if Order.IsSuccLimit c then 0 else 1 := by
  have hL : Ladder (baseΩ a) := baseLadder (.inr E)
  by_cases hlim : Order.IsSuccLimit c
  · rw [if_pos hlim]
    obtain ⟨q, r, hrc, hceq, hiff⟩ := cnf_last_term hc0
    have hr0 : 0 < r := pos_iff_ne_zero.2 (fun h => hiff.1 h hlim)
    have hra : r < a := hrc.trans_lt hca
    have hne : a ^ ((k + 1 : ℕ) : O) * (ω:O)^r ≠ 0 :=
      (mul_pos (opow_pos _ (one_lt_of_eps E).pos) (opow_pos _ omega0_pos)).ne'
    rw [hceq, mul_add, chi_add hL _ hne]
    exact chi_a_opow_mul_opow E aI k hr0 hra
  · rw [if_neg hlim]
    obtain ⟨c', rfl⟩ := exists_add_one_of_pos_not_limit hc0 hlim
    have hne : a ^ ((k + 1 : ℕ) : O) ≠ 0 := (opow_pos _ (one_lt_of_eps E).pos).ne'
    rw [mul_add_one, chi_add hL _ hne]
    exact chi_a_opow_nat E aI k

/-- Exact `chi` value on `polyAt a l y` when `0 < y < a`: always `0`. -/
theorem chi_polyAt_pos {a : O} (E : IsEps a)
    (l : List O) {y : O} (hy0 : 0 < y) (hya : y < a) :
    chi (baseΩ a) (polyAt a l y) = 0 := by
  have hL : Ladder (baseΩ a) := baseLadder (.inr E)
  rw [polyAt_add_tail, chi_add hL _ hy0.ne']
  exact chi_of_lt (by simpa [baseΩ_zero] using hya)

/-- Exact `chi` value on `polyAt a l 0`: equals `1` iff the last nonzero coefficient of `l`
is a successor ordinal, and `0` iff it is a limit ordinal. -/
theorem chi_polyAt_zero {a : O} (E : IsEps a) (aI : a < oneInf stdΩ)
    {l : List O} {c : O} (hl : lastNonzero l = some c) (hcoeff : ∀ x ∈ l, x < a) :
    chi (baseΩ a) (polyAt a l 0) = if Order.IsSuccLimit c then 0 else 1 := by
  have hL : Ladder (baseΩ a) := baseLadder (.inr E)
  induction l generalizing c with
  | nil => simp [lastNonzero] at hl
  | cons x rest ih =>
    simp only [lastNonzero] at hl
    have hx_lt : x < a := hcoeff x List.mem_cons_self
    have hrest_lt : ∀ z ∈ rest, z < a := fun z hz => hcoeff z (List.mem_cons_of_mem _ hz)
    cases hr : lastNonzero rest with
    | some y =>
      rw [hr] at hl
      cases hl
      have hne : polyAt a rest 0 ≠ 0 := polyAt_ne_zero_of_lastNonzero_some (one_lt_of_eps E).pos hr
      rw [polyAt_cons, chi_add hL _ hne]
      exact ih hr hrest_lt
    | none =>
      rw [hr] at hl
      by_cases hx0 : x = 0
      · simp [hx0] at hl
      · simp [hx0] at hl
        subst hl
        have hzero : polyAt a rest 0 = 0 := polyAt_eq_zero_of_lastNonzero_none a hr
        rw [polyAt_cons, hzero, add_zero, ← Nat.cast_succ]
        exact chi_a_opow_mul_pos E aI rest.length (pos_iff_ne_zero.2 hx0) hx_lt

/-! ### 5. Master theorem: exact `muBase 1` on all finite-arity Veblen ordinals `< SVO` -/

/-- For every finite-arity Veblen ordinal `a = V (ω ^ ·) (init ++ [η]) 0` with `init = d :: rest`,
`0 < d`, all coefficients `< a`, and `η < a`:
1. `argD stdΩ a = poly (init ++ [η]) 0 = Ω₁ * poly init η`,
2. `limPart (argD stdΩ a / Ω₁) = poly init (limPart η)`,
3. `iotaT stdΩ (baseΩ a) (poly init (limPart η)) = polyAt a init (limPart η)`,
4. `muBase 1 a = ω ^ (polyAt a init (limPart η) + ↑(chi (baseΩ a) (polyAt a init (limPart η))) + η % ω)`.

Explicitly, letting `c` be the last nonzero entry of `init = d :: rest`:
- `chi = 1` iff `η < ω` AND `¬ Order.IsSuccLimit c`;
- `chi = 0` iff `ω ≤ η` OR `Order.IsSuccLimit c`. -/
theorem finite_arity_veblen_wilken_mu {d : O} (hd0 : 0 < d) (rest : List O) (η : O)
    (hlt : V (ω ^ ·) ((d :: rest) ++ [η]) 0 < oneInf stdΩ)
    (hcoeff : ∀ x ∈ d :: rest, x < V (ω ^ ·) ((d :: rest) ++ [η]) 0)
    (hη : η < V (ω ^ ·) ((d :: rest) ++ [η]) 0) :
    let a := V (ω ^ ·) ((d :: rest) ++ [η]) 0
    ∃ c : O, lastNonzero (d :: rest) = some c ∧
      argD stdΩ a = poly ((d :: rest) ++ [η]) 0 ∧
      muBase 1 a =
        (ω:O) ^ (polyAt a (d :: rest) (limPart η)
          + ((if η < ω ∧ ¬ Order.IsSuccLimit c then (1 : ℕ) else 0) : O)
          + η % ω) := by
  intro a
  have wn : IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
  have wp : (0:O) < (ω:O)^(0:O) := by simp
  have E : IsEps a := by
    change (ω:O) ^ (V (ω ^ ·) (d :: (rest ++ [η])) 0) = V (ω ^ ·) (d :: (rest ++ [η])) 0
    exact base_fixes wn wp hd0 (rest ++ [η]) 0
  have aΩ : a < Ω := hlt.trans (oneInf_lt stdLadder)
  have hmem : ∀ x ∈ (d :: rest) ++ [η], x < a := by
    intro x hx
    rcases List.mem_append.1 hx with h1 | h2
    · exact hcoeff x h1
    · simp at h2; subst h2; exact hη
  have htheta : theta stdΩ 2 0 (poly ((d :: rest) ++ [η]) 0) = a :=
    V_exact_theta ((d :: rest) ++ [η]) E aΩ hmem
  have hd_lt_opow : poly ((d :: rest) ++ [η]) 0 < Ω^Ω :=
    (poly_lt_opow_omega (fun c hc => (hmem c hc).trans aΩ) Ω₁_pos).trans
      ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  have hd_dvd : Ω ∣ poly ((d :: rest) ++ [η]) 0 := by
    rw [← polyAt_Omega, polyAt_append_singleton]
    exact dvd_mul_right Ω _
  have harg : argD stdΩ a = poly ((d :: rest) ++ [η]) 0 :=
    argD_of_theta_lt_opow_Omega hd_lt_opow htheta hd_dvd
  have hdiv : argD stdΩ a / Ω = poly (d :: rest) η := by
    rw [harg, poly_append_singleton_div_Omega]
  have hω_dvd_poly0 : (ω:O) ∣ poly (d :: rest) 0 := by
    rw [← polyAt_Omega]
    exact omega_dvd_Omega.trans (polyAt_zero_dvd Ω (d :: rest))
  have hpoly_split : poly (d :: rest) η = poly (d :: rest) 0 + η := by
    rw [← polyAt_Omega, polyAt_add_tail, polyAt_Omega]
  have hmod : (argD stdΩ a / Ω) % ω = η % ω := by
    rw [hdiv, hpoly_split, mod_add_of_omega_dvd hω_dvd_poly0]
  have hlim : limPart (argD stdΩ a / Ω) = poly (d :: rest) (limPart η) := by
    rw [hdiv, hpoly_split, limPart_add_of_omega_dvd hω_dvd_poly0,
      ← polyAt_Omega, ← polyAt_add_tail, polyAt_Omega]
  have hlim_lt : limPart η < a := (limPart_le η).trans_lt hη
  have hIT : ∃ n, IT stdΩ (baseΩ a) n (poly (d :: rest) (limPart η))
      (polyAt a (d :: rest) (limPart η)) :=
    IT_poly E hlt hd0 rest hcoeff hlim_lt
  have hiota : iotaT stdΩ (baseΩ a) (limPart (argD stdΩ a / Ω)) =
      polyAt a (d :: rest) (limPart η) := by
    obtain ⟨n, hn⟩ := hIT
    rw [hlim]
    exact iotaT_eq stdLadder (baseLadder (.inr E)) hlt hn
  obtain ⟨c, hc_last, _, _⟩ := lastNonzero_eq_some_of_head_pos hd0 rest
  have hchi : chi (baseΩ a) (polyAt a (d :: rest) (limPart η)) =
      if η < ω ∧ ¬ Order.IsSuccLimit c then 1 else 0 := by
    by_cases hηω : η < ω
    · have hlim0 : limPart η = 0 := limPart_eq_zero_of_lt_omega hηω
      rw [hlim0, chi_polyAt_zero E hlt hc_last hcoeff]
      by_cases hlimc : Order.IsSuccLimit c
      · simp [hηω, hlimc]
      · simp [hηω, hlimc]
    · have hlimpos : 0 < limPart η := limPart_pos_of_omega_le (not_lt.1 hηω)
      rw [chi_polyAt_pos E (d :: rest) hlimpos hlim_lt]
      simp [hηω]
  have hmu : muBase 1 a =
      (ω:O) ^ (polyAt a (d :: rest) (limPart η)
        + ((if η < ω ∧ ¬ Order.IsSuccLimit c then (1 : ℕ) else 0) : O)
        + η % ω) := by
    unfold muBase
    rw [baseΩ_one, muOp]
    change (ω:O) ^ (iotaT stdΩ (baseΩ a) (limPart (argD stdΩ a / Ω))
      + ↑(chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart (argD stdΩ a / Ω))))
      + (argD stdΩ a / Ω) % ω) = _
    rw [hiota, hchi, hmod]
    split_ifs <;> simp
  exact ⟨c, hc_last, harg, hmu⟩

/-- Clean `χ = 0` specialization: whenever `ω ≤ η` or the last nonzero entry of `d :: rest`
is a limit ordinal, `muBase 1 a = ω ^ (polyAt a (d :: rest) η)`. -/
theorem finite_arity_veblen_wilken_mu_chi_zero {d : O} (hd0 : 0 < d) (rest : List O) (η : O)
    (hlt : V (ω ^ ·) ((d :: rest) ++ [η]) 0 < oneInf stdΩ)
    (hcoeff : ∀ x ∈ d :: rest, x < V (ω ^ ·) ((d :: rest) ++ [η]) 0)
    (hη : η < V (ω ^ ·) ((d :: rest) ++ [η]) 0)
    (hzero : ∀ c, lastNonzero (d :: rest) = some c → ω ≤ η ∨ Order.IsSuccLimit c) :
    let a := V (ω ^ ·) ((d :: rest) ++ [η]) 0
    muBase 1 a = (ω:O) ^ (polyAt a (d :: rest) η) := by
  intro a
  obtain ⟨c, hc, _, hmu⟩ := finite_arity_veblen_wilken_mu hd0 rest η hlt hcoeff hη
  have hcond : ¬ (η < ω ∧ ¬ Order.IsSuccLimit c) := by
    rintro ⟨h1, h2⟩
    rcases hzero c hc with hle | hlim
    · exact h1.not_ge hle
    · exact h2 hlim
  rw [if_neg hcond] at hmu
  simp only [add_zero] at hmu
  rw [hmu, polyAt_add_tail, add_assoc, limPart_add_mod, ← polyAt_add_tail]

/-- Clean `χ = 1` specialization: whenever `η < ω` and the last nonzero entry of `d :: rest`
is a successor ordinal, `muBase 1 a = ω ^ (polyAt a (d :: rest) 0 + 1 + η)`. -/
theorem finite_arity_veblen_wilken_mu_chi_one {d : O} (hd0 : 0 < d) (rest : List O) (η : O)
    (hlt : V (ω ^ ·) ((d :: rest) ++ [η]) 0 < oneInf stdΩ)
    (hcoeff : ∀ x ∈ d :: rest, x < V (ω ^ ·) ((d :: rest) ++ [η]) 0)
    (hη : η < V (ω ^ ·) ((d :: rest) ++ [η]) 0)
    (hηω : η < ω)
    (hsucc : ∀ c, lastNonzero (d :: rest) = some c → ¬ Order.IsSuccLimit c) :
    let a := V (ω ^ ·) ((d :: rest) ++ [η]) 0
    muBase 1 a = (ω:O) ^ (polyAt a (d :: rest) 0 + (1 : O) + η) := by
  intro a
  obtain ⟨c, hc, _, hmu⟩ := finite_arity_veblen_wilken_mu hd0 rest η hlt hcoeff hη
  have hcond : η < ω ∧ ¬ Order.IsSuccLimit c := ⟨hηω, hsucc c hc⟩
  rw [if_pos hcond, limPart_eq_zero_of_lt_omega hηω, Ordinal.mod_eq_of_lt hηω] at hmu
  simpa only [Nat.cast_one] using hmu

/-! ### 6. Full ternary Veblen `φ(δ, η, 0) = V (ω ^ ·) [δ, η] 0` -/

/-- Exact `muBase 1` on EVERY ternary Veblen ordinal `a = V (ω ^ ·) [δ, η] 0 < oneInf stdΩ`
with `0 < δ < a` and `η < a`:
- if `η < ω` and `¬ IsSuccLimit δ`, then `muBase 1 a = a^δ * ω^(η + 1)`;
- otherwise, `muBase 1 a = a^δ * ω^η`. -/
theorem ternary_veblen_wilken_mu {δ η : O} (hδ0 : 0 < δ)
    (hlt : V (ω ^ ·) [δ, η] 0 < oneInf stdΩ)
    (hδa : δ < V (ω ^ ·) [δ, η] 0) (hηa : η < V (ω ^ ·) [δ, η] 0) :
    let a := V (ω ^ ·) [δ, η] 0
    argD stdΩ a = poly [δ, η] 0 ∧
    muBase 1 a =
      if η < ω ∧ ¬ Order.IsSuccLimit δ
      then a ^ δ * (ω:O) ^ (η + 1)
      else a ^ δ * (ω:O) ^ η := by
  intro a
  have wn : IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
  have wp : (0:O) < (ω:O)^(0:O) := by simp
  have E : IsEps a := base_fixes wn wp hδ0 [η] 0
  have hcoeff : ∀ x ∈ ([δ] : List O), x < a := by
    intro x hx; simp at hx; subst hx; exact hδa
  obtain ⟨c, hc, harg, hmu⟩ := finite_arity_veblen_wilken_mu hδ0 [] η hlt hcoeff hηa
  have hce : c = δ := by
    simp [lastNonzero, hδ0.ne'] at hc
    exact hc.symm
  rcases hce with rfl
  refine ⟨harg, ?_⟩
  have hpolyAt (y : O) : polyAt a [c] y = a * c + y := by
    simp [polyAt, opow_one]
  change muBase 1 a = (ω:O) ^ (polyAt a [c] (limPart η)
    + ((if η < ω ∧ ¬ Order.IsSuccLimit c then (1 : ℕ) else 0) : O) + η % ω) at hmu
  rw [hpolyAt] at hmu
  by_cases hcond : η < ω ∧ ¬ Order.IsSuccLimit c
  · rw [if_pos hcond] at hmu ⊢
    rw [limPart_eq_zero_of_lt_omega hcond.1, add_zero, Ordinal.mod_eq_of_lt hcond.1] at hmu
    simp only [Nat.cast_one] at hmu
    rw [hmu, add_assoc, opow_add, opow_mul, E]
    have hcomm : (1 : O) + η = η + 1 := by
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hcond.1
      exact (natCast_succ_eq_one_add n).symm
    rw [hcomm]
  · rw [if_neg hcond] at hmu ⊢
    simp only [add_zero] at hmu
    rw [add_assoc, limPart_add_mod] at hmu
    rw [hmu, opow_add, opow_mul, E]

theorem ternary_veblen_wilken_mu_succ_finite {δ η : O} (hδ0 : 0 < δ)
    (hsucc : ¬ Order.IsSuccLimit δ) (hηω : η < ω)
    (hlt : V (ω ^ ·) [δ, η] 0 < oneInf stdΩ)
    (hδa : δ < V (ω ^ ·) [δ, η] 0) (hηa : η < V (ω ^ ·) [δ, η] 0) :
    let a := V (ω ^ ·) [δ, η] 0
    muBase 1 a = a ^ δ * (ω:O) ^ (η + 1) := by
  intro a
  have h := (ternary_veblen_wilken_mu hδ0 hlt hδa hηa).2
  rwa [if_pos ⟨hηω, hsucc⟩] at h

theorem ternary_veblen_wilken_mu_limit_delta {δ η : O}
    (hlim : Order.IsSuccLimit δ)
    (hlt : V (ω ^ ·) [δ, η] 0 < oneInf stdΩ)
    (hδa : δ < V (ω ^ ·) [δ, η] 0) (hηa : η < V (ω ^ ·) [δ, η] 0) :
    let a := V (ω ^ ·) [δ, η] 0
    muBase 1 a = a ^ δ * (ω:O) ^ η := by
  intro a
  have hδ0 : 0 < δ := hlim.pos
  have h := (ternary_veblen_wilken_mu hδ0 hlt hδa hηa).2
  rwa [if_neg (fun hc => hc.2 hlim)] at h

theorem ternary_veblen_wilken_mu_ge_omega {δ η : O} (hδ0 : 0 < δ)
    (hηω : ω ≤ η)
    (hlt : V (ω ^ ·) [δ, η] 0 < oneInf stdΩ)
    (hδa : δ < V (ω ^ ·) [δ, η] 0) (hηa : η < V (ω ^ ·) [δ, η] 0) :
    let a := V (ω ^ ·) [δ, η] 0
    muBase 1 a = a ^ δ * (ω:O) ^ η := by
  intro a
  have h := (ternary_veblen_wilken_mu hδ0 hlt hδa hηa).2
  rwa [if_neg (fun hc => hc.1.not_ge hηω)] at h

/-! ### 7. The `svoStep (k + 1)` spine (including Ackermann's ordinal) and `smallVeblenOrdinal` -/

private theorem lastNonzero_replicate_zero (k : ℕ) :
    lastNonzero (List.replicate k (0 : O)) = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, lastNonzero, ih]

private theorem polyAt_one_replicate_zero (a : O) (k : ℕ) :
    polyAt a (1 :: List.replicate k (0 : O)) 0 = a ^ ((k + 1 : ℕ) : O) := by
  rw [polyAt_cons, polyAt_eq_zero_of_lastNonzero_none a (lastNonzero_replicate_zero k),
    List.length_replicate, mul_one, add_zero, Nat.cast_succ]

private theorem svoStep_succ_eq_V (k : ℕ) :
    svoStep (k + 1) = V (ω ^ ·) ((1 :: List.replicate k (0 : O)) ++ [0]) 0 := by
  have h1 : (1 :: List.replicate k (0 : O)) ++ [(0 : O)] = 1 :: List.replicate (k + 1) (0 : O) := by
    simp [List.replicate_succ']
  rw [h1]
  rfl

private theorem omega_lt_svo : (ω : O) < smallVeblenOrdinal := by
  have E1 : IsEps (svoStep 1) := by
    change (ω:O) ^ V (ω ^ ·) ((1 : O) :: [0]) 0 = V (ω ^ ·) ((1 : O) :: [0]) 0
    exact base_fixes (isNormal_opow one_lt_omega0) (by simp) one_pos [0] 0
  exact (omega_lt_epsilon E1).trans_le (by rw [svo_eq_iSup]; exact Ordinal.le_iSup svoStep 1)

/-- Exact `muBase 1` on the entire `svoStep (k + 1)` spine (`k = 0` is `Γ₀`, `k = 1` is
Ackermann's ordinal `φ(1, 0, 0, 0)`, `k = 2` is `φ(1, 0, 0, 0, 0)`, etc.):
`muBase 1 (svoStep (k + 1)) = ω ^ ((svoStep (k + 1)) ^ (k + 1) + 1)
                            = (svoStep (k + 1)) ^ ((svoStep (k + 1)) ^ k) * ω`. -/
theorem svoStep_succ_wilken_mu (k : ℕ) :
    let a := svoStep (k + 1)
    argD stdΩ a = Ω ^ ((k + 2 : ℕ) : O) ∧
    muBase 1 a = (ω:O) ^ (a ^ ((k + 1 : ℕ) : O) + 1) ∧
    muBase 1 a = a ^ (a ^ (k : O)) * ω := by
  intro a
  have ha_eq : a = V (ω ^ ·) ((1 :: List.replicate k (0 : O)) ++ [0]) 0 := svoStep_succ_eq_V k
  have h1svo : (1 : O) < smallVeblenOrdinal := one_lt_omega0.trans omega_lt_svo
  have h0svo : (0 : O) < smallVeblenOrdinal := zero_lt_one.trans h1svo
  have hsvo : a < smallVeblenOrdinal := by
    rw [ha_eq]
    refine V_lt_svo _ 0 ?_ h0svo
    intro x hx
    rcases List.mem_append.1 hx with h1 | h2
    · rcases List.mem_cons.1 h1 with rfl | hrep
      · exact h1svo
      · rw [List.eq_of_mem_replicate hrep]; exact h0svo
    · simp at h2; subst h2; exact h0svo
  have hlt : a < oneInf stdΩ := hsvo.trans svo_lt_oneInf
  have E : IsEps a := by
    have h1 : a = V (ω ^ ·) ((1 : O) :: (List.replicate k (0 : O) ++ [0])) 0 := ha_eq
    rw [h1]
    exact base_fixes (isNormal_opow one_lt_omega0) (by simp) one_pos _ 0
  have h1a : (1 : O) < a := (admissible_epsilon E).1
  have h0a : (0 : O) < a := h1a.pos
  have hcoeff : ∀ x ∈ (1 :: List.replicate k (0 : O)), x < a := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hrep
    · exact h1a
    · rw [List.eq_of_mem_replicate hrep]; exact h0a
  have hlast : lastNonzero (1 :: List.replicate k (0 : O)) = some (1 : O) := by
    simp [lastNonzero, lastNonzero_replicate_zero]
  have hnotlim : ¬ Order.IsSuccLimit (1 : O) := by
    rw [isSuccLimit_iff_ne_zero_and_add_one_lt]
    rintro ⟨_, h⟩
    have := h 0 zero_lt_one
    rw [zero_add] at this
    exact lt_irrefl _ this
  have harg : argD stdΩ a = Ω ^ ((k + 2 : ℕ) : O) := by
    have hpoly : poly ((1 :: List.replicate k (0 : O)) ++ [0]) 0 = Ω ^ ((k + 2 : ℕ) : O) := by
      have h1 : (1 :: List.replicate k (0 : O)) ++ [(0 : O)] = 1 :: List.replicate (k + 1) (0 : O) := by
        simp [List.replicate_succ']
      rw [h1, ← opow_nat_succ_eq_poly (k + 1)]
    obtain ⟨_, _, harg', _⟩ :=
      finite_arity_veblen_wilken_mu (d := 1) one_pos (List.replicate k 0) 0
        (ha_eq ▸ hlt) (ha_eq ▸ hcoeff) (ha_eq ▸ h0a)
    rw [← ha_eq, hpoly] at harg'
    exact harg'
  have hmu1 : muBase 1 a = (ω:O) ^ (a ^ ((k + 1 : ℕ) : O) + 1) := by
    have h := finite_arity_veblen_wilken_mu_chi_one (d := 1) one_pos (List.replicate k 0) 0
      (ha_eq ▸ hlt) (ha_eq ▸ hcoeff) (ha_eq ▸ h0a) omega0_pos
      (fun c hc => by rw [hlast] at hc; cases hc; exact hnotlim)
    dsimp only at h
    rw [← ha_eq, polyAt_one_replicate_zero, add_zero] at h
    exact h
  have hmu2 : muBase 1 a = a ^ (a ^ (k : O)) * ω := by
    rw [hmu1, opow_add_one]
    have hpow : (ω:O) ^ (a ^ ((k + 1 : ℕ) : O)) = a ^ (a ^ (k : O)) := by
      rw [Nat.cast_succ, natCast_succ_eq_one_add, opow_add, opow_one, opow_mul, E]
    rw [hpow]
  exact ⟨harg, hmu1, hmu2⟩

/-- Explicit specialization to Ackermann's ordinal `svoStep 2 = φ(1, 0, 0, 0)`:
`muBase 1 (svoStep 2) = (svoStep 2) ^ (svoStep 2) * ω`. -/
theorem ackermann_wilken_mu :
    let a := svoStep 2
    argD stdΩ a = Ω ^ (3 : O) ∧
    muBase 1 a = (ω:O) ^ (a ^ (2 : O) + 1) ∧
    muBase 1 a = a ^ a * ω := by
  have h := svoStep_succ_wilken_mu 1
  dsimp only at h
  simpa only [Nat.reduceAdd, Nat.cast_one, opow_one, Nat.cast_ofNat] using h

private theorem svoStep_mono_succ (n : ℕ) : svoStep n ≤ svoStep (n + 1) := by
  have hEn : IsEps (svoStep (n + 1)) := by
    rw [svoStep_succ_eq_V]
    exact base_fixes (isNormal_opow one_lt_omega0) (by simp) one_pos _ 0
  have hpad : svoStep n = V (ω ^ ·) (0 :: 1 :: List.replicate n (0 : O)) 0 :=
    congrFun (V_pad (isNormal_opow one_lt_omega0) (by simp) 1 (1 :: List.replicate n 0)).symm 0
  have hlt_step : svoStep n < svoStep (n + 1) := by
    rw [hpad]
    have hlen : (0 :: 1 :: List.replicate n (0 : O)).length = (1 :: List.replicate (n + 1) (0 : O)).length := by
      simp
    have hlex : LexLt (0 :: 1 :: List.replicate n (0 : O)) (1 :: List.replicate (n + 1) (0 : O)) :=
      Or.inl zero_lt_one
    have h1lt : (1 : O) < svoStep (n + 1) := (admissible_epsilon hEn).1
    have h0lt : (0 : O) < svoStep (n + 1) := h1lt.pos
    exact V_lt_of_lexLt (isNormal_opow one_lt_omega0) (by simp) hlen hlex
      (fun c hc => by
        rcases List.mem_cons.1 hc with rfl | h1
        · exact h0lt
        · rcases List.mem_cons.1 h1 with rfl | h2
          · exact h1lt
          · rw [List.eq_of_mem_replicate h2]; exact h0lt)
      h0lt
  exact hlt_step.le

/-- `smallVeblenOrdinal` is an ε-number (`ω ^ SVO = SVO`). -/
theorem svo_isEps : IsEps smallVeblenOrdinal := by
  have hsup : smallVeblenOrdinal = ⨆ n : ℕ, svoStep n := svo_eq_iSup
  have hle : smallVeblenOrdinal ≤ (ω:O) ^ smallVeblenOrdinal :=
    right_le_opow smallVeblenOrdinal one_lt_omega0
  have hlim_svo : Order.IsSuccLimit smallVeblenOrdinal := by
    rw [isSuccLimit_iff_ne_zero_and_add_one_lt]
    refine ⟨(omega0_pos.trans omega_lt_svo).ne', fun b hb => ?_⟩
    have hb' : b < ⨆ n : ℕ, svoStep n := hsup ▸ hb
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hb'
    have hEn : IsEps (svoStep (n + 1)) := by
      rw [svoStep_succ_eq_V]
      exact base_fixes (isNormal_opow one_lt_omega0) (by simp) one_pos _ 0
    have hbn : b < svoStep (n + 1) := hn.trans_le (svoStep_mono_succ n)
    have h1lt : (1 : O) < svoStep (n + 1) := (admissible_epsilon hEn).1
    exact (principal_of_eps hEn hbn h1lt).trans_le
      (by rw [hsup]; exact Ordinal.le_iSup svoStep (n + 1))
  refine le_antisymm ?_ hle
  rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim_svo]
  refine Ordinal.iSup_le fun x => ?_
  have hx' : x.1 < ⨆ n : ℕ, svoStep n := hsup ▸ x.2
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx'
  have hEn : IsEps (svoStep (n + 1)) := by
    rw [svoStep_succ_eq_V]
    exact base_fixes (isNormal_opow one_lt_omega0) (by simp) one_pos _ 0
  have hx1 : x.1 < svoStep (n + 1) := hn.trans_le (svoStep_mono_succ n)
  exact le_of_lt (calc
    (ω:O) ^ x.1 < (ω:O) ^ (svoStep (n + 1)) := (isNormal_opow one_lt_omega0).strictMono hx1
    _ = svoStep (n + 1) := hEn
    _ ≤ smallVeblenOrdinal := by rw [hsup]; exact Ordinal.le_iSup svoStep (n + 1))

/-- Exact `muBase 1` at the Small Veblen Ordinal `SVO = θ²₀(Ω₁^ω)`:
`argD stdΩ SVO = Ω₁^ω`, `iotaT stdΩ (baseΩ SVO) (Ω₁^ω) = SVO^ω`, `chi (baseΩ SVO) (SVO^ω) = 0`,
and `muBase 1 SVO = ω ^ (SVO^ω) = SVO ^ (SVO^ω)`. -/
theorem svo_wilken_mu :
    let a := smallVeblenOrdinal
    argD stdΩ a = Ω ^ (ω : O) ∧
    muBase 1 a = (ω:O) ^ (a ^ (ω : O)) ∧
    muBase 1 a = a ^ (a ^ (ω : O)) := by
  intro a
  have E : IsEps a := svo_isEps
  have aI : a < oneInf stdΩ := svo_lt_oneInf
  have aΩ : a < Ω := svo_lt_Ω₁
  have hL : Ladder (baseΩ a) := baseLadder (.inr E)
  have harg : argD stdΩ a = Ω ^ (ω : O) := by
    have hlt : Ω ^ (ω : O) < Ω ^ Ω := (isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁
    have hdvd : Ω ∣ Ω ^ (ω : O) := by
      have h1 : (1 : O) + ω = ω := one_add_omega0
      rw [← h1, opow_add, opow_one]
      exact dvd_mul_right Ω _
    exact argD_of_theta_lt_opow_Omega hlt theta_std_two_zero_opow_omega hdvd
  have hdiv : argD stdΩ a / Ω = Ω ^ (ω : O) := by
    rw [harg]
    have h1 : Ω ^ (ω : O) = Ω * Ω ^ (ω : O) := by
      calc
        Ω ^ (ω : O) = Ω ^ ((1 : O) + ω) := by rw [one_add_omega0]
        _ = Ω ^ (1 : O) * Ω ^ (ω : O) := opow_add Ω 1 ω
        _ = Ω * Ω ^ (ω : O) := by rw [opow_one]
    conv_lhs => rw [h1]
    exact Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne'
  have hω_dvd : (ω : O) ∣ Ω ^ (ω : O) := by
    have h1 : Ω ∣ Ω ^ (ω : O) := by
      rw [← one_add_omega0, opow_add, opow_one]; exact dvd_mul_right Ω _
    exact omega_dvd_Omega.trans h1
  have hmod : (argD stdΩ a / Ω) % ω = 0 := by
    rw [hdiv]
    rcases hω_dvd with ⟨q, hq⟩
    rw [hq, Ordinal.mul_mod]
  have hlim : limPart (argD stdΩ a / Ω) = Ω ^ (ω : O) := by
    have h := limPart_add_mod (argD stdΩ a / Ω)
    rw [hmod, add_zero] at h
    exact h.trans hdiv
  -- IT evaluation: `Ω^ω = θ₁(Ω * ω) ↦ θ₀(a * ω) = a^ω`
  have hω_lt_a : (ω : O) < a := omega_lt_epsilon E
  have hIT_mul : ∃ n, IT stdΩ (baseΩ a) n (Ω * ω) (a * ω) := by
    have h := IT_poly E aI omega0_pos [] (by intro x hx; simp at hx; subst hx; exact hω_lt_a)
      (one_lt_of_eps E).pos
    simpa [poly_cons, poly, polyAt_cons, polyAt, opow_one] using h
  have hdom2 : Ω * ω < Wilken2021.dom stdΩ 2 1 := by
    rw [Wilken2021.dom, if_neg (by decide : ¬ 1 + 1 < (2:ℕ))]
    exact (mul_lt_mul_of_pos_left omega0_lt_Ω₁ (stdLadder.pos 1)).trans
      (mul_lt_Ω₂ Ω₁_lt_Ω₂ Ω₁_lt_Ω₂)
  have hsup : Ω * ω < thetaLimSup stdΩ 2 :=
    ((mul_lt_mul_of_pos_left omega0_lt_Ω₁ (stdLadder.pos 1)).trans
      (mul_lt_Ω₂ Ω₁_lt_Ω₂ Ω₁_lt_Ω₂)).trans (Omega_lt_thetaLimSup stdLadder 1)
  have hθ1 : thetaLim stdΩ 1 (Ω * ω) = Ω ^ (ω : O) := by
    rw [thetaLim_eq_of_lt_dom stdLadder (by decide : (1:ℕ) < 2) hdom2,
      theta_std_two_one_mul_omega]
  have hlog : log ω ((baseΩ a) 0) = a := by
    rw [baseΩ_zero]
    have h := log_opow one_lt_omega0 a
    rwa [E] at h
  have hθ0 : thetaLim (baseΩ a) 0 (a * ω) = a ^ (ω : O) := by
    have hlt1 : a * ω < (baseΩ a) 1 := by
      rw [baseΩ_one_eq_Omega aΩ]
      exact mul_lt_Ω₁ aΩ omega0_lt_Ω₁
    rw [thetaLim_zero_eq_opow hL _ hlt1, hlog,
      expoT_of_not_tail (by rw [E]; exact not_epsTail_of_le_mul_omega E le_rfl)]
    have hadd : a + a * ω = a * ω := by
      calc
        a + a * ω = a * 1 + a * ω := by rw [mul_one]
        _ = a * (1 + ω) := (mul_add _ _ _).symm
        _ = a * ω := by rw [one_add_omega0]
    rw [hadd]
    conv_rhs => rw [← E]
    rw [← opow_mul]
  have hIT_opow : ∃ n, IT stdΩ (baseΩ a) n (Ω ^ (ω : O)) (a ^ (ω : O)) := by
    obtain ⟨n, hn⟩ := hIT_mul
    refine ⟨n + 1, ?_⟩
    have hth := IT.theta (Ω := stdΩ) (Ωα := baseΩ a) (k := 0) hsup hn
    rwa [hθ1, hθ0] at hth
  have hiota : iotaT stdΩ (baseΩ a) (limPart (argD stdΩ a / Ω)) = a ^ (ω : O) := by
    obtain ⟨n, hn⟩ := hIT_opow
    rw [hlim]
    exact iotaT_eq stdLadder hL aI hn
  -- `chi (baseΩ a) (a ^ ω) = 0`
  have hchi : chi (baseΩ a) (a ^ (ω : O)) = 0 := by
    have h1 : a ^ (ω : O) = (ω : O) ^ (a * ω) := by
      conv_lhs => rw [← E]; rw [← opow_mul]
    have h2 : a * ω = (ω : O) ^ (a + 1) := by
      rw [opow_add_one, E]
    have hlt1 : a * ω < (baseΩ a) 1 := by
      rw [baseΩ_one_eq_Omega aΩ]
      exact mul_lt_Ω₁ aΩ omega0_lt_Ω₁
    have hlt2 : a + 1 < (baseΩ a) 1 := by
      rw [baseΩ_one_eq_Omega aΩ]
      exact stdLadder.principal 1 aΩ (one_lt_omega0.trans omega0_lt_Ω₁)
    rw [h1, chi_opow hL E hlt1, h2, chi_opow hL E hlt2, chi_add hL _ one_ne_zero, chi_one hL E]
  have hmu1 : muBase 1 a = (ω : O) ^ (a ^ (ω : O)) := by
    unfold muBase
    rw [baseΩ_one, muOp]
    change (ω:O) ^ (iotaT stdΩ (baseΩ a) (limPart (argD stdΩ a / Ω))
      + ↑(chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart (argD stdΩ a / Ω))))
      + (argD stdΩ a / Ω) % ω) = _
    rw [hiota, hchi, hmod, Nat.cast_zero, add_zero, add_zero]
  have hmu2 : muBase 1 a = a ^ (a ^ (ω : O)) := by
    rw [hmu1]
    have hmul : a * a ^ (ω : O) = a ^ (ω : O) := by
      calc
        a * a ^ (ω : O) = a ^ (1 : O) * a ^ (ω : O) := by rw [opow_one]
        _ = a ^ ((1 : O) + ω) := (opow_add a 1 ω).symm
        _ = a ^ (ω : O) := by rw [one_add_omega0]
    calc
      (ω : O) ^ (a ^ (ω : O)) = (ω : O) ^ (a * a ^ (ω : O)) := by rw [hmul]
      _ = ((ω : O) ^ a) ^ (a ^ (ω : O)) := opow_mul ω a (a ^ (ω : O))
      _ = a ^ (a ^ (ω : O)) := by rw [E]
  exact ⟨harg, hmu1, hmu2⟩

end
end LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu

#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.V_exact_theta
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.IT_poly
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.chi_polyAt_pos
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.chi_polyAt_zero
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.finite_arity_veblen_wilken_mu
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.finite_arity_veblen_wilken_mu_chi_zero
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.finite_arity_veblen_wilken_mu_chi_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.ternary_veblen_wilken_mu
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.ternary_veblen_wilken_mu_succ_finite
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.ternary_veblen_wilken_mu_limit_delta
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.ternary_veblen_wilken_mu_ge_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.svoStep_succ_wilken_mu
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.ackermann_wilken_mu
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.svo_isEps
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu.svo_wilken_mu

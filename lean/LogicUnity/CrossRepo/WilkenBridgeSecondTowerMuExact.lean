import LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerMu
import LogicUnity.CrossRepo.WilkenBridgeGeneralRoomClimbing

namespace LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec V LexLt V_pad base_fixes V_lt_svo svoStep svo_eq_iSup)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open HeightStopsTernaryVeblen Wilken2021W22Witness
open NativeMuFirstLevel (nativeChainIndex_one_data)
open DotWilkenHeight (nativeChainIndex)
open RnCarlsonRow2Recurrence (muVal)
open WilkenBridgeGeneralRoomClimbing (veblen_G_eta_second_tower sec_omega_succ_second_tower)

noncomputable section
set_option maxHeartbeats 1500000

abbrev Ω : O := stdΩ 1
abbrev G : O → O := Sec 1 RnTernaryVeblen.F ω

private theorem omega_lt_epsilon {x : O} (E : (ω:O)^x = x) : (ω:O) < x := by
  calc
    (ω:O) = (ω:O)^(1:O) := (opow_one _).symm
    _ < (ω:O)^x := (isNormal_opow one_lt_omega0).strictMono (admissible_epsilon E).1
    _ = x := E

private theorem omega_lt_svo : (ω:O) < smallVeblenOrdinal := by
  have E : (ω:O)^svoStep 0 = svoStep 0 :=
    base_fixes (isNormal_opow one_lt_omega0) (by simp) (show (0:O) < 1 from one_pos) [] 0
  exact (omega_lt_epsilon E).trans_le (by rw [svo_eq_iSup]; exact Ordinal.le_iSup svoStep 0)

/-! ### 1. Exact `theta` for general finite-arity Veblen values below `Ω` -/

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

/-! ### 2. `IT` additive closure for small remainders `< a` and `limPart` helpers -/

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

/-- General `IT` additive closure: adding any remainder `y < a = (baseΩ a) 0` on the right
to a normal-form `IT`-pair `(A, A')` whose trailing principal components are all `≥ y`
maps `A + y` to `A' + y`. -/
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

private theorem IT_Omega_mul_omega {a : O} (E : IsEps a) :
    ∃ n, IT stdΩ (baseΩ a) n (Ω * ω) (a * ω) := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  have a1 := one_lt_of_eps E
  refine ⟨1, ?_⟩
  have x := IT.theta (n := 0) (k := 0) (Ω := stdΩ) (Ωα := baseΩ a)
    ((L.one_lt 0).trans ((L.lt_succ 1).trans (Omega_lt_thetaLimSup L 1)))
    (IT.par (by simpa only [baseΩ_zero] using a1))
  rw [thetaLim_one_general L, thetaLim_one_general M, baseΩ_zero] at x
  exact x

private theorem chi_a_mul_omega {a : O} (E : IsEps a) : chi (baseΩ a) (a * ω) = 0 := by
  let M := baseLadder (.inr E)
  have a1 := one_lt_of_eps E
  have aL : a + 1 < (baseΩ a) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
  have C : (ω:O)^(a + 1) = a * ω := by rw [opow_add_one, E]
  rw [← C, chi_opow M E aL, chi_add M _ one_ne_zero]
  exact chi_of_lt (by simpa only [baseΩ_zero] using a1)

private theorem IT_Omega_mul_omega_add_Omega {a : O} (E : IsEps a) (aI : a < oneInf stdΩ) :
    ∃ n, IT stdΩ (baseΩ a) n (Ω * ω + Ω) (a * ω + a) := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  obtain ⟨n, hn⟩ := IT_Omega_mul_omega E
  have hΩa : IT stdΩ (baseΩ a) 1 Ω a := by
    simpa only [baseΩ_zero] using IT_Omega_shift L M 0
  have am : (baseΩ a) 0 ≤ Ω * ω + Ω := by
    rw [baseΩ_zero]
    exact ((oneInf_lt L : oneInf stdΩ < Ω).le.trans' aI.le).trans le_add_self
  refine ⟨n + 1 + 1, ?_⟩
  exact IT.add am (L.principal 1) (L.pos 1).ne' (dvd_mul_right _ _)
    (mul_pos (L.pos 1) omega0_pos).ne' hn hΩa (dvd_mul_right _ _)

private theorem argD_of_theta_poly {l₀ : List O} {a d : O}
    (hcoeff : ∀ c ∈ l₀, c < Ω)
    (hpoly : d = poly l₀ 0)
    (htheta : theta stdΩ 2 0 d = a)
    (hdvd : Ω ∣ d) :
    argD stdΩ a = d := by
  let L := stdLadder
  have hlt : d < Ω^Ω := by
    have p : d < Ω^ω := by rw [hpoly]; exact poly_lt_opow_omega hcoeff Ω₁_pos
    exact p.trans ((isNormal_opow (L.one_lt 0)).strictMono omega0_lt_Ω₁)
  have A2 : d < thetaSup stdΩ 2 1 :=
    hlt.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n := 2) (j := 1) L (by decide) 3)
  have dD : d < thetaLimSup stdΩ 1 := A2.trans_le
    (Ordinal.le_iSup (fun n => thetaSup stdΩ (n + 2) 1) 0)
  have eval : thetaLim stdΩ 0 d = a := by
    rw [thetaLim_eq L (by decide) A2, htheta]
  rw [← eval]
  have U := theta0_argD L (s := 0) (d := d) (by simpa only [add_zero] using dD) hdvd (L.pos 1)
  simpa only [add_zero] using U

/-! ### 3. Exact `theta` and `muBase 1` across the entire `φ(ω, η, 0)` second tower -/

theorem veblenWith_G_eq_V (η : O) : veblenWith G η 0 = V (ω ^ ·) [ω, η] 0 := by
  simp [G, V, FiniteArityVeblen.sec_zero_len]

theorem second_tower_eps (η : O) : (ω:O)^(veblenWith G η 0) = veblenWith G η 0 := by
  rw [veblenWith_G_eq_V]
  exact base_fixes (isNormal_opow one_lt_omega0) (by simp) omega0_pos [η] 0

theorem second_tower_lt_svo {η : O} (hη : η < smallVeblenOrdinal) :
    veblenWith G η 0 < smallVeblenOrdinal := by
  rw [veblenWith_G_eq_V]
  apply V_lt_svo
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact omega_lt_svo
    · exact hη
  · exact zero_le.trans_lt omega_lt_svo

theorem poly_two_zero (δ η : O) : poly [δ, η] 0 = Ω^(2:O) * δ + Ω * η := by
  simp [poly_cons, poly_allzero, opow_one, add_zero]
  rw [show (2:O) = 1 + 1 by norm_num, opow_add, opow_one]

/-- Exact `theta` evaluation at every `φ(ω, η, 0) = veblenWith G η 0` with `η < a < smallVeblenOrdinal`. -/
theorem second_tower_exact_theta {η : O}
    (hη : η < veblenWith G η 0)
    (hsvo : veblenWith G η 0 < smallVeblenOrdinal) :
    theta stdΩ 2 0 (Ω^(2:O) * ω + Ω * η) = veblenWith G η 0 := by
  rw [← poly_two_zero, veblenWith_G_eq_V]
  have E : (ω:O)^(V (ω ^ ·) [ω, η] 0) = V (ω ^ ·) [ω, η] 0 := by
    rw [← veblenWith_G_eq_V]; exact second_tower_eps η
  refine V_exact_theta [ω, η] E ((veblenWith_G_eq_V η ▸ hsvo).trans svo_lt_Ω₁) ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact omega_lt_epsilon E
  · rwa [← veblenWith_G_eq_V]

/-- Exact Wilken `muBase 1` across the entire second tower `φ(ω, η, 0)` (`η < a < smallVeblenOrdinal`):
`muBase 1 (φ(ω, η, 0)) = φ(ω, η, 0)^ω * ω^η`. -/
theorem second_tower_wilken_mu {η : O}
    (hη : η < veblenWith G η 0)
    (hsvo : veblenWith G η 0 < smallVeblenOrdinal) :
    muBase 1 (veblenWith G η 0) = (veblenWith G η 0)^ω * (ω:O)^η := by
  let a := veblenWith G η 0
  let d : O := Ω^(2:O) * ω + Ω * η
  let L := stdLadder
  have E : IsEps a := second_tower_eps η
  let M := baseLadder (.inr E)
  have aΩ : a < Ω := hsvo.trans svo_lt_Ω₁
  have aI : a < oneInf stdΩ := hsvo.trans svo_lt_oneInf
  have hcoeff : ∀ c ∈ ([ω, η] : List O), c < Ω := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact omega0_lt_Ω₁
    · exact hη.trans aΩ
  have form : d = Ω * (Ω * ω + η) := by
    change Ω^(2:O) * ω + Ω * η = _
    rw [show (2:O) = 1 + 1 by norm_num, opow_add, opow_one, mul_add, mul_assoc]
  have argD_eq : argD stdΩ a = d :=
    argD_of_theta_poly hcoeff (poly_two_zero ω η).symm
      (second_tower_exact_theta hη hsvo) (form ▸ dvd_mul_right Ω _)
  have div : d / Ω = Ω * ω + η := by
    rw [form, Ordinal.mul_div_cancel _ (L.pos 1).ne']
  have hω_dvd : (ω:O) ∣ Ω * ω := dvd_mul_of_dvd_left omega_dvd_Omega _
  have hmd : (Ω * ω + η) % ω = η % ω := mod_add_of_omega_dvd hω_dvd
  have hlp : limPart (Ω * ω + η) = Ω * ω + limPart η := limPart_add_of_omega_dvd hω_dvd
  have hlim_le : limPart η ≤ η := by
    have := limPart_add_mod η
    exact le_self_add.trans this.le
  have hlim_lt : limPart η < a := hlim_le.trans_lt hη
  have hIT : ∃ n, IT stdΩ (baseΩ a) n (Ω * ω + limPart η) (a * ω + limPart η) := by
    refine IT_add_lt_base (limPart η) ?_ (mul_pos (L.pos 1) omega0_pos).ne' ?_
      (IT_Omega_mul_omega E) hlim_lt
    · exact aΩ.le.trans (by
        simpa only [mul_one] using (Ordinal.isNormal_mul_right (L.pos 1)).monotone one_lt_omega0.le)
    · intro q hq hq0 hqlim
      have hqa : q ≤ a := (hqlim.trans_lt hlim_lt).le
      have hqΩ : q ≤ Ω := hqa.trans aΩ.le
      exact ⟨dvd_mul_of_dvd_left (principal_dvd_of_le hq hq0 (L.principal 1) (L.pos 1).ne' hqΩ) _,
        dvd_mul_of_dvd_left (principal_dvd_of_le hq hq0 (principal_of_eps E) (one_lt_of_eps E).pos.ne' hqa) _⟩
  obtain ⟨n, hn⟩ := hIT
  have iota := iotaT_eq L M aI hn
  have ch : chi (baseΩ a) (a * ω + limPart η) = 0 := by
    by_cases h0 : limPart η = 0
    · rw [h0, add_zero]; exact chi_a_mul_omega E
    · rw [chi_add M _ h0]
      exact chi_of_lt (by simpa only [baseΩ_zero] using hlim_lt)
  unfold muBase
  rw [baseΩ_one, muOp, argD_eq, div]
  change (ω:O)^(iotaT stdΩ (baseΩ a) (limPart (Ω * ω + η)) +
    ↑(chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart (Ω * ω + η)))) + (Ω * ω + η) % ω) = _
  rw [hlp, iota, ch, Nat.cast_zero, add_zero, hmd, add_assoc, limPart_add_mod η,
    opow_add, opow_mul, E]

/-! ### 4. Uniform lower-or-earlier-mismatch bridge across the entire second tower -/

/-- Uniform Wilken-to-native lower bridge across the entire second tower `φ(ω, η, 0)`:
for every `η < a < smallVeblenOrdinal` (`a = veblenWith G η 0`), either
`muBase 1 a ≤ muVal R a`, or the first native host `nativeChainIndex 1` already lies
strictly below `a` and strictly exceeds Wilken's `muBase 1`. -/
theorem native_second_tower_lower_or_earlier_mismatch {R : Rows} (hR : presents (· ≤ 2) false R)
    {η : O} (hη : η < veblenWith G η 0) (hsvo : veblenWith G η 0 < smallVeblenOrdinal) :
    muBase 1 (veblenWith G η 0) ≤ muVal R (veblenWith G η 0) ∨
    (nativeChainIndex 1 < veblenWith G η 0 ∧
      muBase 1 (nativeChainIndex 1) < muVal R (nativeChainIndex 1)) := by
  let a := veblenWith G η 0
  by_cases H : a ≤ nativeChainIndex 1
  · left
    rw [second_tower_wilken_mu hη hsvo]
    exact veblen_G_eta_second_tower hR η 0 hη H
  · have J : nativeChainIndex 1 < a := lt_of_not_ge H
    right
    refine ⟨J, ?_⟩
    have T := nativeChainIndex_one_data hR
    have E : (ω:O)^nativeChainIndex 1 = nativeChainIndex 1 :=
      (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
    rw [T.2.1]
    have aBHO : a < DotWilkenHeight.towerID 1 := by
      rw [DotWilkenHeight.towerID_eq_thetaSup]
      exact hsvo.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)
    exact HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E (J.trans aBHO)

/-- Concrete corollary: uniform lower-or-earlier-mismatch at every finite `φ(ω, n, 0)`. -/
theorem native_second_tower_finite_lower_or_earlier_mismatch {R : Rows}
    (hR : presents (· ≤ 2) false R) (n : ℕ) :
    muBase 1 (veblenWith G (n:O) 0) ≤ muVal R (veblenWith G (n:O) 0) ∨
    (nativeChainIndex 1 < veblenWith G (n:O) 0 ∧
      muBase 1 (nativeChainIndex 1) < muVal R (nativeChainIndex 1)) := by
  have hn : (n:O) < veblenWith G (n:O) 0 :=
    (natCast_lt_omega0 n).trans (omega_lt_epsilon (second_tower_eps (n:O)))
  have hsvo : veblenWith G (n:O) 0 < smallVeblenOrdinal :=
    second_tower_lt_svo ((natCast_lt_omega0 n).trans omega_lt_svo)
  exact native_second_tower_lower_or_earlier_mismatch hR hn hsvo

/-- Concrete corollary: uniform lower-or-earlier-mismatch at the limit `φ(ω, ω, 0)`. -/
theorem native_second_tower_omega_lower_or_earlier_mismatch {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    muBase 1 (veblenWith G ω 0) ≤ muVal R (veblenWith G ω 0) ∨
    (nativeChainIndex 1 < veblenWith G ω 0 ∧
      muBase 1 (nativeChainIndex 1) < muVal R (nativeChainIndex 1)) := by
  have hω : (ω:O) < veblenWith G ω 0 := omega_lt_epsilon (second_tower_eps ω)
  have hsvo : veblenWith G ω 0 < smallVeblenOrdinal := second_tower_lt_svo omega_lt_svo
  exact native_second_tower_lower_or_earlier_mismatch hR hω hsvo

/-! ### 5. Exact `theta` and `muBase 1` across the `φ(ω + 1, η, 0)` section (`chi = 1` vs `chi = 0`) -/

def secOmegaSuccZero : O := Sec 1 RnTernaryVeblen.F (ω + 1) 0

theorem secOmegaSucc_eq_V (η : O) :
    veblenWith (Sec 1 RnTernaryVeblen.F (ω + 1)) η 0 = V (ω ^ ·) [ω + 1, η] 0 := by
  simp [V, FiniteArityVeblen.sec_zero_len]

theorem secOmegaSuccZero_eq_V : secOmegaSuccZero = V (ω ^ ·) [ω + 1, 0] 0 := by
  rw [secOmegaSuccZero, ← secOmegaSucc_eq_V 0, veblenWith_zero]

theorem secOmegaSucc_eps (η : O) :
    (ω:O)^(V (ω ^ ·) [ω + 1, η] 0) = V (ω ^ ·) [ω + 1, η] 0 :=
  base_fixes (isNormal_opow one_lt_omega0) (by simp) (omega0_pos.trans (lt_add_one ω)) [η] 0

private theorem omega_succ_lt_svo : (ω:O) + 1 < smallVeblenOrdinal := by
  have E : (ω:O)^svoStep 0 = svoStep 0 :=
    base_fixes (isNormal_opow one_lt_omega0) (by simp) (show (0:O) < 1 from one_pos) [] 0
  have h1 : (ω:O) + 1 < svoStep 0 :=
    (principal_of_eps E) (omega_lt_epsilon E) (admissible_epsilon E).1
  exact h1.trans_le (by rw [svo_eq_iSup]; exact Ordinal.le_iSup svoStep 0)

theorem secOmegaSucc_lt_svo {η : O} (hη : η < smallVeblenOrdinal) :
    V (ω ^ ·) [ω + 1, η] 0 < smallVeblenOrdinal := by
  apply V_lt_svo
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact omega_succ_lt_svo
    · exact hη
  · exact zero_le.trans_lt omega_lt_svo

theorem secOmegaSucc_exact_theta {η : O}
    (hη : η < V (ω ^ ·) [ω + 1, η] 0)
    (hsvo : V (ω ^ ·) [ω + 1, η] 0 < smallVeblenOrdinal) :
    theta stdΩ 2 0 (Ω^(2:O) * (ω + 1) + Ω * η) = V (ω ^ ·) [ω + 1, η] 0 := by
  rw [← poly_two_zero]
  have E := secOmegaSucc_eps η
  refine V_exact_theta [ω + 1, η] E (hsvo.trans svo_lt_Ω₁) ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact (principal_of_eps E) (omega_lt_epsilon E) (admissible_epsilon E).1
  · exact hη

/-- Exact Wilken `muBase 1` at `φ(ω + 1, n, 0)` for every finite `n : ℕ`:
`chi (baseΩ a) (a * (ω + 1)) = 1`, shifting the exponent from `n` to `n + 1`. -/
theorem secOmegaSucc_finite_wilken_mu (n : ℕ) :
    let a := V (ω ^ ·) [ω + 1, (n:O)] 0
    muBase 1 a = a^(ω + 1) * (ω:O)^((n + 1 : ℕ):O) := by
  intro a
  let d : O := Ω^(2:O) * (ω + 1) + Ω * (n:O)
  let L := stdLadder
  have E : IsEps a := secOmegaSucc_eps (n:O)
  let M := baseLadder (.inr E)
  have hn : (n:O) < a := (natCast_lt_omega0 n).trans (omega_lt_epsilon E)
  have hsvo : a < smallVeblenOrdinal :=
    secOmegaSucc_lt_svo ((natCast_lt_omega0 n).trans omega_lt_svo)
  have aΩ : a < Ω := hsvo.trans svo_lt_Ω₁
  have aI : a < oneInf stdΩ := hsvo.trans svo_lt_oneInf
  have hcoeff : ∀ c ∈ ([ω + 1, (n:O)] : List O), c < Ω := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact L.add_one_lt omega0_lt_Ω₁
    · exact hn.trans aΩ
  have form : d = Ω * (Ω * ω + Ω + (n:O)) := by
    change Ω^(2:O) * (ω + 1) + Ω * (n:O) = _
    rw [show (2:O) = 1 + 1 by norm_num, opow_add, opow_one, mul_add_one,
      mul_add, mul_add, mul_assoc]
  have argD_eq : argD stdΩ a = d :=
    argD_of_theta_poly hcoeff (poly_two_zero (ω + 1) (n:O)).symm
      (secOmegaSucc_exact_theta hn hsvo) (form ▸ dvd_mul_right Ω _)
  have div : d / Ω = Ω * ω + Ω + (n:O) := by
    rw [form, Ordinal.mul_div_cancel _ (L.pos 1).ne']
  have hω_dvd : (ω:O) ∣ Ω * ω + Ω :=
    dvd_add_of_dvd (dvd_mul_of_dvd_left omega_dvd_Omega _) omega_dvd_Omega
  have hmd : (Ω * ω + Ω + (n:O)) % ω = (n:O) := by
    rw [mod_add_of_omega_dvd hω_dvd, Ordinal.mod_eq_of_lt (natCast_lt_omega0 n)]
  have hlp : limPart (Ω * ω + Ω + (n:O)) = Ω * ω + Ω := by
    have h1 := limPart_add_of_omega_dvd (η := (n:O)) hω_dvd
    have h0 : limPart (n:O) = 0 := by
      unfold limPart
      rw [Ordinal.div_eq_zero_of_lt (natCast_lt_omega0 n), mul_zero]
    rw [h1, h0, add_zero]
  obtain ⟨j, hj⟩ := IT_Omega_mul_omega_add_Omega E aI
  have iota := iotaT_eq L M aI hj
  have ch : chi (baseΩ a) (a * ω + a) = 1 := by
    rw [chi_add M _ (one_lt_of_eps E).pos.ne']
    exact (baseΩ_zero a) ▸ (chi_Omega0 (Ω := baseΩ a))
  unfold muBase
  rw [baseΩ_one, muOp, argD_eq, div]
  change (ω:O)^(iotaT stdΩ (baseΩ a) (limPart (Ω * ω + Ω + (n:O))) +
    ↑(chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart (Ω * ω + Ω + (n:O))))) +
    (Ω * ω + Ω + (n:O)) % ω) = _
  rw [hlp, iota, ch, Nat.cast_one, hmd, ← mul_add_one, add_assoc,
    show (1:O) + (n:O) = ((n + 1 : ℕ):O) by exact_mod_cast Nat.add_comm 1 n,
    opow_add, opow_mul, E]

/-- Exact Wilken `muBase 1` at `φ(ω + 1, 0, 0) = Sec 1 F (ω + 1) 0`:
`muBase 1 (φ(ω + 1, 0, 0)) = φ(ω + 1, 0, 0)^(ω + 1) * ω`. -/
theorem secOmegaSuccZero_wilken_mu :
    muBase 1 secOmegaSuccZero = secOmegaSuccZero^(ω + 1) * ω := by
  have h := secOmegaSucc_finite_wilken_mu 0
  dsimp only at h
  rw [secOmegaSuccZero_eq_V]
  simpa only [Nat.cast_zero, Nat.zero_add, Nat.cast_one, opow_one] using h

/-- Exact Wilken `muBase 1` at `φ(ω + 1, η, 0)` for `ω ≤ η < a < smallVeblenOrdinal`:
since `limPart η ≥ ω > 0` and `limPart η < a`, `chi (baseΩ a) (a * (ω + 1) + limPart η) = 0`,
so the extra `* ω` carry vanishes: `muBase 1 a = a^(ω + 1) * ω^η`. -/
theorem secOmegaSucc_ge_omega_wilken_mu {η : O} (hω : ω ≤ η)
    (hη : η < V (ω ^ ·) [ω + 1, η] 0)
    (hsvo : V (ω ^ ·) [ω + 1, η] 0 < smallVeblenOrdinal) :
    let a := V (ω ^ ·) [ω + 1, η] 0
    muBase 1 a = a^(ω + 1) * (ω:O)^η := by
  intro a
  let d : O := Ω^(2:O) * (ω + 1) + Ω * η
  let L := stdLadder
  have E : IsEps a := secOmegaSucc_eps η
  let M := baseLadder (.inr E)
  have aΩ : a < Ω := hsvo.trans svo_lt_Ω₁
  have aI : a < oneInf stdΩ := hsvo.trans svo_lt_oneInf
  have hcoeff : ∀ c ∈ ([ω + 1, η] : List O), c < Ω := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact L.add_one_lt omega0_lt_Ω₁
    · exact hη.trans aΩ
  have form : d = Ω * (Ω * ω + Ω + η) := by
    change Ω^(2:O) * (ω + 1) + Ω * η = _
    rw [show (2:O) = 1 + 1 by norm_num, opow_add, opow_one, mul_add_one,
      mul_add, mul_add, mul_assoc]
  have argD_eq : argD stdΩ a = d :=
    argD_of_theta_poly hcoeff (poly_two_zero (ω + 1) η).symm
      (secOmegaSucc_exact_theta hη hsvo) (form ▸ dvd_mul_right Ω _)
  have div : d / Ω = Ω * ω + Ω + η := by
    rw [form, Ordinal.mul_div_cancel _ (L.pos 1).ne']
  have hω_dvd : (ω:O) ∣ Ω * ω + Ω :=
    dvd_add_of_dvd (dvd_mul_of_dvd_left omega_dvd_Omega _) omega_dvd_Omega
  have hmd : (Ω * ω + Ω + η) % ω = η % ω := mod_add_of_omega_dvd hω_dvd
  have hlp : limPart (Ω * ω + Ω + η) = Ω * ω + Ω + limPart η := limPart_add_of_omega_dvd hω_dvd
  have hlim_le : limPart η ≤ η := by
    have := limPart_add_mod η
    exact le_self_add.trans this.le
  have hlim_lt : limPart η < a := hlim_le.trans_lt hη
  have hlim_ne : limPart η ≠ 0 := by
    intro h0
    have h1 := limPart_add_mod η
    rw [h0, zero_add] at h1
    have hlt : η < ω := h1 ▸ Ordinal.mod_lt η omega0_ne_zero
    exact hlt.not_ge hω
  have hIT : ∃ n, IT stdΩ (baseΩ a) n (Ω * ω + Ω + limPart η) (a * ω + a + limPart η) := by
    refine IT_add_lt_base (limPart η) ?_ ?_ ?_ (IT_Omega_mul_omega_add_Omega E aI) hlim_lt
    · exact aΩ.le.trans le_add_self
    · intro h; exact (L.pos 1).ne' ((add_eq_zero_iff.1 h).2)
    · intro q hq hq0 hqlim
      have hqa : q ≤ a := (hqlim.trans_lt hlim_lt).le
      have hqΩ : q ≤ Ω := hqa.trans aΩ.le
      have hq_dvd_Ω : q ∣ Ω := principal_dvd_of_le hq hq0 (L.principal 1) (L.pos 1).ne' hqΩ
      have hq_dvd_a : q ∣ a := principal_dvd_of_le hq hq0 (principal_of_eps E) (one_lt_of_eps E).pos.ne' hqa
      exact ⟨dvd_add_of_dvd (dvd_mul_of_dvd_left hq_dvd_Ω _) hq_dvd_Ω,
        dvd_add_of_dvd (dvd_mul_of_dvd_left hq_dvd_a _) hq_dvd_a⟩
  obtain ⟨j, hj⟩ := hIT
  have iota := iotaT_eq L M aI hj
  have ch : chi (baseΩ a) (a * ω + a + limPart η) = 0 := by
    rw [chi_add M _ hlim_ne]
    exact chi_of_lt (by simpa only [baseΩ_zero] using hlim_lt)
  unfold muBase
  rw [baseΩ_one, muOp, argD_eq, div]
  change (ω:O)^(iotaT stdΩ (baseΩ a) (limPart (Ω * ω + Ω + η)) +
    ↑(chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart (Ω * ω + Ω + η)))) +
    (Ω * ω + Ω + η) % ω) = _
  rw [hlp, iota, ch, Nat.cast_zero, add_zero, hmd, add_assoc, limPart_add_mod η,
    ← mul_add_one, opow_add, opow_mul, E]

/-- Comparison at `φ(ω + 1, 0, 0) = Sec 1 F (ω + 1) 0`:
Wilken's exact value is `a^(ω + 1) * ω` (`chi = 1`), while current native room climbing gives
`a^(ω + 1) ≤ muVal R a` whenever `a ≤ nativeChainIndex 1` (one `* ω` carry short), or else
an earlier strict mismatch at `nativeChainIndex 1 < a`. -/
theorem secOmegaSuccZero_native_or_earlier_mismatch {R : Rows} (hR : presents (· ≤ 2) false R) :
    (secOmegaSuccZero^(ω + 1) ≤ muVal R secOmegaSuccZero ∧
      muBase 1 secOmegaSuccZero = secOmegaSuccZero^(ω + 1) * ω) ∨
    (nativeChainIndex 1 < secOmegaSuccZero ∧
      muBase 1 (nativeChainIndex 1) < muVal R (nativeChainIndex 1)) := by
  by_cases H : secOmegaSuccZero ≤ nativeChainIndex 1
  · left
    exact ⟨sec_omega_succ_second_tower hR 0 H, secOmegaSuccZero_wilken_mu⟩
  · have J : nativeChainIndex 1 < secOmegaSuccZero := lt_of_not_ge H
    right
    refine ⟨J, ?_⟩
    have T := nativeChainIndex_one_data hR
    have E : (ω:O)^nativeChainIndex 1 = nativeChainIndex 1 :=
      (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
    rw [T.2.1]
    have hsvo : secOmegaSuccZero < smallVeblenOrdinal := by
      rw [secOmegaSuccZero_eq_V]
      exact secOmegaSucc_lt_svo (zero_le.trans_lt omega_lt_svo)
    have aBHO : secOmegaSuccZero < DotWilkenHeight.towerID 1 := by
      rw [DotWilkenHeight.towerID_eq_thetaSup]
      exact hsvo.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)
    exact HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E (J.trans aBHO)

#print axioms V_exact_theta
#print axioms IT_add_lt_base
#print axioms second_tower_exact_theta
#print axioms second_tower_wilken_mu
#print axioms native_second_tower_lower_or_earlier_mismatch
#print axioms native_second_tower_finite_lower_or_earlier_mismatch
#print axioms native_second_tower_omega_lower_or_earlier_mismatch
#print axioms secOmegaSucc_exact_theta
#print axioms secOmegaSucc_finite_wilken_mu
#print axioms secOmegaSuccZero_wilken_mu
#print axioms secOmegaSucc_ge_omega_wilken_mu
#print axioms secOmegaSuccZero_native_or_earlier_mismatch

end
end LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact

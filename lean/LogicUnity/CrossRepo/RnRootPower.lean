import LogicUnity.CrossRepo.RnNuShift

/-! Exact shared roots from serial pairs and transfer between open walls. -/
namespace LogicUnity.CrossRepo.RnRootPower
open Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh rows1_trans laws root root_min root_mem root_le)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open scoped Ordinal

variable {rows : Rows}

section Lower
open RnSigmaOmegaOmega

def pairs : ℕ → Tm
  | 0 => .nil
  | n+1 => .gen [] (pairs n)

theorem val_pairs : ∀ k : ℕ, val (pairs k) = ε₀ * (k : Ord)
  | 0 => by simp [pairs, val]
  | k+1 => by rw [pairs, val, idx, val_pairs k, natCast_succ_eq, mul_add, mul_one]

theorem serial (hR : presents (· ≤ 2) false rows) {x : Ord} (ox : OpenWall rows x)
    {k : ℕ} (hr : rows 1 x (x + Bw k)) (j i : ℕ) (e : i+j = k) :
    Cov rows (pairs j) (x + Bw i) (x + Bw k) := by
  induction j generalizing i with
  | zero =>
    rw [Nat.add_zero] at e
    subst i
    exact le_rfl
  | succ j ih =>
    have hi : x + Bw (i+1) ≤ x + Bw k :=
      (add_le_add_iff_left x).2 (Bw_strictMono.monotone (by omega))
    have hp := RnFirstPairWitness.eps_mul_omega_pos
    have r := (RnNu.shift hR (RnNu.open_clean hR ox hr)
      (hp.trans_le le_add_self) (Bw_A_lt i).le (hi.trans le_self_add)).2.2 (pair_Bw hR i)
    exact ⟨_, ⟨_, (add_lt_add_iff_left x).2 (lt_add_pos (Bw i) hp),
      ⟨_, ⟨(add_lt_add_iff_left x).2 (Bw_A_lt i), r⟩, le_rfl⟩, rows2_rows1 hR r⟩,
      ih (i+1) (by omega)⟩

theorem lower (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    (ε₀ : Ord) ^ (k : Ord) ≤ rootMin rows k := by
  have hr := rootMin_reach hR hk
  have hc := serial hR (openWall_rootMin hR hk) hr k 0 (Nat.zero_add k)
  rw [show Bw 0 = 0 from rfl, add_zero] at hc
  have hd := rank hR _ (pairs k) (val_pairs k) _ _ hr hc
  rw [opow_mul, omega0_opow_epsilon] at hd
  exact le_of_dvd (RnFirstPairWitness.eps_pos.trans_le (RnRootK.eps_le_rootMin hR hk)).ne' hd
end Lower

/-- An open principal limit can copy one step further than a smaller open wall. -/
theorem supply (hR : presents (· ≤ 2) false rows) {X Y D : Ord}
    (ox : OpenWall rows X) (px : IsPrincipal (· + ·) X) (lx : Order.IsSuccLimit X)
    (oy : OpenWall rows Y) (hy : 0 < Y) (yx : Y < X) (dx : D < X)
    (ry : rows 1 Y (Y+D)) : rows 1 X (X+(D+1)) := by
  suffices ∀ c ≤ D+1, rows 1 X (X+c) from this _ le_rfl
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro hc
    apply rows1_of_limit_walls hR hy lx.bot_lt
    · intro u hu
      obtain ⟨H,hH,hx,w⟩ := (RnRootK.limitOfWalls_of_min1 (laws hR) (RnKappaIndex.closed hR)
        (fun a ha => ox a ha X le_rfl) lx).2 u hu
      have d : D+1 < X := by rw [← Order.succ_eq_add_one]; exact lx.succ_lt dx
      exact ⟨H,hH,w,(px (px hx yx) (hc.trans_lt d)).le⟩
    · intro a b hab hb
      exact RnNu.iso_roots hR ox oy (ih b hb (hb.le.trans hc))
        (rows1_between hR le_self_add ((add_le_add_iff_left Y).2
          (Order.lt_add_one_iff.1 (hb.trans_le hc))) ry) a b hab (lt_add_one _)


theorem endpoint (hR : presents (· ≤ 2) false rows) {x d : Ord} (hd : 0 < d)
    (hn : ¬ rows 1 x (x+d)) : ∃ H < x+d, IsLh (rows 1) x H := by
  obtain ⟨H,h⟩ := RnKappaIndex.exists_isLh (laws hR) (RnKappaIndex.closed hR)
    ⟨_,lt_add_pos x hd,hn⟩
  exact ⟨H,not_le.1 (fun hle => hn (rows1_between hR le_self_add hle h.1)),h⟩

/-- Starting with a witness of width D below ω^β, gain δ units of reach
by climbing through the powers of ω. A nonminimal power already has a witness. -/
theorem climb (hR : presents (· ≤ 2) false rows) {β D y : Ord}
    (hb : 1 ≤ β) (hd : 0 < D) (oy : OpenWall rows y) (hy : 0 < y)
    (yb : y < ω ^ β) (ry : rows 1 y (y+D)) (δ : Ord) (hs : D+δ < ω ^ β) :
    ∃ x ≤ ω ^ (β+δ), 0 < x ∧ OpenWall rows x ∧ rows 1 x (x+(D+δ)) := by
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    let X := (ω : Ord) ^ (β+δ)
    have px : IsPrincipal (· + ·) X := isPrincipal_add_omega0_opow _
    have bX : ω ^ β ≤ X := opow_le_opow_right omega0_pos le_self_add
    have lx : Order.IsSuccLimit X := Ordinal.isSuccLimit_iff.2
      ⟨(opow_pos _ omega0_pos).ne', isSuccPrelimit_iff_omega0_dvd.2 (by
        simpa only [opow_one] using opow_dvd_opow (ω : Ord) (hb.trans (le_self_add (b := δ))))⟩
    have o := RnNu.root_open hR (root_min (laws hR) X)
    rcases (root_le (laws hR) X).lt_or_eq with h | h
    · have r := root_mem (laws hR) X
      have h0 : 0 < root (rows 1) X :=
        lt_of_not_ge (fun hle => hardWall_zero hR _ hle _ lx.bot_lt r)
      exact ⟨_,h.le,h0,o,rows1_between hR le_self_add (px h (hs.trans_le bX)).le r⟩
    rw [h] at o
    refine ⟨X,le_rfl,lx.bot_lt,o,?_⟩
    by_contra hn
    obtain ⟨H,hH,e⟩ := endpoint hR (hd.trans_le le_self_add) hn
    have r := supply hR o px lx oy hy (yb.trans_le bX)
      (le_self_add.trans_lt (hs.trans_le bX)) ry
    rw [← add_assoc] at hH
    rcases RnDepthTwo.lt_add_cases hH with bad | ⟨γ,hγ,eq⟩
    · rw [← add_assoc] at r
      exact bad.not_ge (le_self_add.trans (e.2 r))
    have t := ((add_lt_add_iff_left D).2 hγ).trans hs
    obtain ⟨z,hz,h0,oz,rz⟩ := ih γ hγ t
    have zX : z < X :=
      hz.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 ((add_lt_add_iff_left β).2 hγ))
    have rr := supply hR o px lx oz h0 zX (t.trans_le bX) rz
    rw [← add_assoc, ← add_assoc, ← eq] at rr
    exact (lt_add_one H).not_ge (e.2 rr)

theorem complete (hR : presents (· ≤ 2) false rows) {k : ℕ} {x : Ord}
    (ox : OpenWall rows x) (r : rows 1 x (x+(Bw k+ε₀))) :
    rows 1 x (x+Bw (k+1)) := by
  by_contra hn
  obtain ⟨H,hH,e⟩ := endpoint hR (P_pos.trans_le le_add_self) hn
  have se : x + (H+1-x) = H+1 := Ordinal.add_sub_cancel_of_le
    (le_self_add.trans ((e.2 r).trans le_self_add))
  have sl : Bw k + ε₀ ≤ H+1-x := by
    rw [← add_le_add_iff_left x, se]
    exact (e.2 r).trans le_self_add
  have su : H+1-x ≤ Bw (k+1) := Ordinal.sub_le.2 (Order.add_one_le_of_lt hH)
  have sh := (RnNu.shift hR (RnNu.open_clean hR ox e.1)
    (RnFirstPairWitness.eps_pos.trans_le le_add_self) sl se.le).1
  rw [se] at sh
  have r' : rows 1 (Bw k+ε₀) (Bw (k+1)) :=
    (shift_row hR (hardWall_Bw hR k) (Or.inl rfl) (e_lt_w.trans w_lt_P).le).2
      (rows1_e_P hR)
  exact (lt_add_one H).not_ge (e.2 (rows1_trans hR r
    (sh.2 (rows1_between hR sl su r'))))


theorem upper (hR : presents (· ≤ 2) false rows) : ∀ {k : ℕ}, 0 < k →
    rootMin rows k ≤ (ε₀ : Ord) ^ (k : Ord)
  | 1, _ => by rw [Nat.cast_one, opow_one, rootMin_one hR]
  | k+2, _ => by
    have hk := Nat.succ_pos k
    let a := (ε₀ : Ord) * ((k+1 : ℕ) : Ord)
    have ha : ω ^ a = (ε₀ : Ord) ^ ((k+1 : ℕ) : Ord) := by
      rw [show a = _ from rfl, opow_mul, omega0_opow_epsilon]
    have h1 : (ε₀ : Ord) ≤ ω ^ a :=
      (RnRootK.eps_le_rootMin hR hk).trans ((upper hR hk).trans ha.ge)
    have h2 : (1 : Ord) < 2 := one_lt_two
    have hy : rootMin rows (k+1) < ω ^ (a+2) :=
      ((upper hR hk).trans ha.ge).trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2
        (lt_add_pos _ (zero_lt_one.trans h2)))
    have hs : Bw (k+1)+ε₀ < ω ^ (a+2) := by
      rw [opow_add, show (2:Ord) = ↑(2:ℕ) by norm_cast, opow_natCast]
      exact ((add_lt_add_iff_left _).2 (e_lt_w.trans w_lt_P)).trans
        ((Bw_lt_top (k+1+1)).trans_le (mul_le_mul_of_nonneg_right h1 bot_le))
    have hd : 0 < Bw (k+1) := by simpa [Bw] using Bw_strictMono hk
    obtain ⟨x,hx,_,ox,r⟩ := climb hR (h2.le.trans le_add_self) hd
      (openWall_rootMin hR hk) (RnFirstPairWitness.eps_pos.trans_le (RnRootK.eps_le_rootMin hR hk))
      hy (rootMin_reach hR hk) ε₀ hs
    have p : IsPrincipal (· + ·) (ε₀ : Ord) := by
      simpa only [omega0_opow_epsilon] using isPrincipal_add_omega0_opow (ε₀ : Ord)
    have ht : (2 : Ord) < ε₀ :=
      (show (2:Ord) < ω by simpa using natCast_lt_omega0 2).trans (omega0_lt_epsilon 0)
    rw [add_assoc, p.add_eq_right ht, opow_add, ha, omega0_opow_epsilon] at hx
    rw [show k+2 = (k+1)+1 from rfl, Nat.cast_succ, opow_add, opow_one]
    exact ((rootMin_isLeast hR (Nat.succ_pos (k+1))).2 (complete hR ox r)).trans hx

theorem exact_root (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    rootMin rows k = (ε₀ : Ord) ^ (k : Ord) :=
  le_antisymm (upper hR hk) (lower hR hk)

#print axioms exact_root
end LogicUnity.CrossRepo.RnRootPower

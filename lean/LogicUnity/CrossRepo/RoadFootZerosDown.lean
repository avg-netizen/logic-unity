import LogicUnity.CrossRepo.RoadFootZerosTop

/-!
# Bounds 0 above the last kind without a bound: the lower half

* `bs`: the last leaf of kind K + i + 1, behind a word that realizes p + D_K τ, reaches p + D_K (τ + Ω^(i+1)).
* `sums`: all sums of terms of level ≤ K whose lower points have realizers have realizers.
* `step`, `lev_all`: so every term of level 0 has one, by going down from level K with `RoadFootZerosGame.coll`.
* `start_eq`: **no bound on the kinds 1, …, K (or bounds of at least 2), K > 0, the bound 0 above: the word 0 (K + e + 2) has exactly the size of
  the terms D_0 τ, τ < Ω^(1+e)**, Ω = D_(K+1) 0, in Buchholz's notation with D_0, …, D_(K+1).
-/

namespace LogicUnity.CrossRepo.RoadFootZerosDown
open RoadFootReachMono RoadFootReachMono.F RoadFootReachCount Relation Ordinal
open RnDilatorIteratedCollapse (CNF cnf_lt_iff)
open RoadFootBuchholz RoadFootBuchholz.Bz RoadFootZerosUp RoadFootZerosGame RoadFootZerosTop
open RoadFootRankLow (rk rk_lt rk_le_of)
open RoadFootRankAll (rk_type)

section top
variable {X : Type} [LinearOrder X] [WellFoundedLT X] {K : ℕ} {B : Bz (K + 1) X} {hB : ∀ x, B.lv x ≤ K + 1}
omit [WellFoundedLT X] in
theorem eq_of {x y : X} (h : B.lv x = B.lv y) (h' : B.arg x = B.arg y) : x = y := by
  rcases lt_trichotomy x y with q | q | q
  · rcases (B.lt_iff _ _).1 q with q | q
    · omega
    · rw [h'] at q; exact absurd q.2 (lt_irrefl _)
  · exact q
  · rcases (B.lt_iff _ _).1 q with q | q
    · omega
    · rw [h'] at q; exact absurd q.2 (lt_irrefl _)
theorem pl_nl (a : CNF X) : pl a nl = a := os_mono.injective (by rw [os_pl]; exact add_zero _)
theorem nl_pl (a : CNF X) : pl nl a = a := os_mono.injective (by rw [os_pl]; exact zero_add _)
theorem om_s (i) : om B hB (i + 1) = pl (om B hB i) (sg (B.tp hB nl)) := os_mono.injective (by rw [om_succ, os_pl, os_sg])
theorem ex_tm' {i s} (ls : B.lv s = K + 1) (h1 : om B hB i ≤ B.arg s) (h2 : B.arg s < om B hB (i + 1)) :
    ∃ y1 : CNF X, Lw B y1 ∧ s = tm B hB i y1 ∧ (B.arg s).1 = (om B hB i).1 ++ y1.1 := by
  obtain ⟨σ0, σ1, e, g0, g1⟩ := ex_split B hB (B.arg s)
  have e' := os_split e
  have : σ0 = om B hB i := by
    rcases lt_trichotomy σ0 (om B hB i) with q | q | q
    · exact absurd (gap B (tp_om i) g1 q e) (not_lt.2 h1)
    · exact q
    · refine absurd (h2.trans_le ?_) (not_lt.2 (show σ0 ≤ B.arg s by rw [e']; exact le_pl' _ _))
      rw [om_s]; exact tp_step B hB g0 q
  subst this
  exact ⟨σ1, g1, eq_of (by rw [ls, lv_tm]) (by rw [tm, arg_tp]; exact e'), e⟩
/-- The terms of level K + 1 in an argument below Ω^(1+e). -/
theorem ex_tms {e : ℕ} {x t : X} (ht : t ∈ (B.arg x).1) (lt' : B.lv t = K + 1) (h : B.arg x < sg (B.tp hB (om B hB e))) :
    ∃ i < e, ∃ y : CNF X, Lw B y ∧ t = tm B hB i y ∧ (B.arg t).1 = (om B hB i).1 ++ y.1 := by
  have h1 : t < B.tp hB (om B hB e) := sg_mono.lt_iff_lt.1 ((sg_le ht).trans_lt h)
  have h2 : B.arg t < om B hB e := by
    have := (((B.lt_iff _ _).1 h1).resolve_left (by rw [lv_tp]; omega)).2
    rwa [arg_tp] at this
  suffices ∀ e, B.arg t < om B hB e → ∃ i < e, om B hB i ≤ B.arg t ∧ B.arg t < om B hB (i + 1) by
    obtain ⟨i, hi, a, b⟩ := this e h2
    exact ⟨i, hi, ex_tm' lt' a b⟩
  intro e
  induction e with
  | zero => exact fun h => absurd h (not_lt.2 (nl_le _))
  | succ e ih =>
    intro h
    rcases lt_or_ge (B.arg t) (om B hB e) with q | q
    · obtain ⟨i, hi, h⟩ := ih q; exact ⟨i, by omega, h⟩
    · exact ⟨e, Nat.lt_succ_self e, q, h⟩

variable {Θ : CNF X} {g : (ℕ → F) → X → Prop} {A : F → X → Prop}
/-! ### The last leaf -/
theorem reach (L : Lower B Θ g A) (i : ℕ) (hi : ∀ j < i, Bs B hB Θ g j) {P p τ} (hτ : Tp B τ) (r : Real K K (KT B Θ g) P (p + ω ^ dl B τ)) (x : X) :
    B.lv x = K → Hz B Θ x → B.arg x < pl τ (sg (tm B hB i nl)) → ∃ n, Real K K (KT B Θ g) (it P (K + i) [] n) (p + ω ^ (rk x + 1)) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro lx hz hx
    by_cases c : B.arg x < τ
    · exact ⟨0, r.le (add_le_add_right (opow_le ((dl_lt B hB lx.le).2 fun _ => c)) p)⟩
    have c := not_lt.1 c
    have aux : ∀ ρ : CNF X, (∀ w ∈ ρ.1, B.lv w ≤ K ∧ Hz B Θ w ∧ (B.lv w = K → B.arg w < B.arg x)) →
        ∃ n c, dl B τ ≤ c ∧ os ρ < ω ^ c ∧ Real K K (KT B Θ g) (it P (K + i) [] n) (p + ω ^ c) := by
      rintro ⟨l, hl⟩ h
      cases l with
      | nil => exact ⟨0, _, le_rfl, opow_pos _ omega0_pos, r⟩
      | cons w0 l =>
        have o : os ⟨w0 :: l, hl⟩ < ω ^ (rk w0 + 1) := osl_lt' _ fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact le_rfl
          · exact (List.pairwise_cons.1 hl).1 y hy
        obtain ⟨h1, h2, h3⟩ := h w0 List.mem_cons_self
        by_cases q : rk w0 < dl B τ
        · exact ⟨0, _, le_rfl, o.trans_le (opow_le q), r⟩
        · have lw : B.lv w0 = K := by
            by_contra c; exact q ((dl_lt B hB h1).2 fun e => absurd e c)
          have h3 := h3 lw
          obtain ⟨n, hn⟩ := ih w0 ((B.lt_iff _ _).2 (.inr ⟨by omega, h3⟩)) lw h2 (h3.trans hx)
          exact ⟨n, _, (not_lt.1 q).trans le_self_add, o, hn⟩
    cases i with
    | zero =>
      have t0 : tm B hB 0 nl = B.tp hB nl := by rw [tm, pl_nl]; rfl
      rw [t0] at hx
      obtain ⟨z, σ1, lz, tz, lw, e, hz'⟩ := dec (hB := hB) lx hz
      have e' := os_split e
      have : B.arg z = τ := by
        rcases lt_trichotomy (B.arg z) τ with q | q | q
        · exact absurd (gap B hτ lw q e) (not_lt.2 c)
        · exact q
        · exact absurd (hx.trans_le (tp_step B hB tz q)) (not_lt.2 (by rw [e']; exact le_pl' _ _))
      have rz : pw z = ω ^ dl B τ := by rw [← this, dl_arg B hB lz]; rfl
      have put : ∀ n a, Real K K (KT B Θ g) (it P (K + 0) [] n) a → ∀ ρ, Lw B ρ → pw z + os ρ ≤ a →
          Real K K (KT B Θ g) (it P (K + 0) [] (n + 1)) (p + ω ^ dl B τ + ω ^ dl B (pl τ ρ)) := fun n a ha ρ hρ h => by
        have := s0 (hB := hB) L ha z ρ lz tz hρ (fun V i _ hi => hi.trans_le h) P _ r
        rwa [‹B.arg z = τ›] at this
      obtain ⟨n, a, ha, hl⟩ : ∃ n a, Real K K (KT B Θ g) (it P (K + 0) [] n) a ∧ pw z + os σ1 < a := by
        obtain ⟨n, c, h1, h2, h3⟩ := aux σ1 fun w hw => by
          have m : w ∈ (B.arg x).1 := by rw [e]; exact List.mem_append_right _ hw
          exact ⟨lw w hw, hz.mem m, fun q => B.nf x _ (.mk m (by omega))⟩
        rcases h1.lt_or_eq with q | rfl
        · refine ⟨n, _, h3, lt_of_lt_of_le ?_ le_add_self⟩
          rw [rz]; exact isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).2 q) h2
        · refine ⟨1, _, put 0 _ r nl (fun y h => (nomatch h)) ?_, ?_⟩
          · rw [rz]; change _ + 0 ≤ _; rw [add_zero]; exact le_add_self
          · rw [rz, pl_nl, add_assoc]; exact (add_lt_add_right h2 _).trans_le le_add_self
      refine ⟨n + 1, (put n a ha (sc B σ1) (lw_sc B lw) (by rw [os_sc, ← add_assoc]; exact Order.add_one_le_of_lt hl)).le ?_⟩
      rw [add_assoc]
      refine add_le_add_right ((opow_le ((dl_lt B hB lx.le).2 fun _ => ?_)).trans le_add_self) p
      rw [e', this]; exact pl_lt.2 (lt_sc B σ1)
    | succ j =>
      obtain ⟨r', er⟩ := exists_add_of_le (os_mono.monotone c)
      have l := os_mono hx
      rw [os_pl, os_sg, er] at l
      have l := lt_of_add_lt_add_left l
      suffices ∃ n a y, Real K K (KT B Θ g) (it P (K + (j + 1)) [] n) a ∧ Lw B y ∧ os y ≤ a ∧ r' < pw (tm B hB j y) by
        obtain ⟨n, a, y, ha, hy, h1, h2⟩ := this
        have := sp (hi j (Nat.lt_succ_self j)) ha y hy (fun V i _ hi => hi.trans_le h1) P p τ hτ r
        refine ⟨n + 1, this.le (add_le_add_right (opow_le ((dl_lt B hB lx.le).2 fun _ => os_mono.lt_iff_lt.1 ?_)) p)⟩
        rw [er, os_pl, os_sg]; exact (add_lt_add_iff_left _).2 h2
      have triv : r' < pw (tm B hB j nl) → ∃ n a y, Real K K (KT B Θ g) (it P (K + (j + 1)) [] n) a ∧ Lw B y ∧ os y ≤ a ∧ r' < pw (tm B hB j y) :=
        fun h => ⟨0, _, nl, r, fun y h => (nomatch h), zero_le, h⟩
      rcases lead_o er with rfl | ⟨s, hs, g1, g2⟩
      · exact triv (pw_pos _)
      by_cases q : s < tm B hB j nl
      · exact triv (g2.trans_le (opow_le (rk_lt.2 q)))
      have q := not_lt.1 q
      have s2 : s < tm B hB (j + 1) nl := rk_lt.1 ((opow_lt_opow_iff_right one_lt_omega0).1 (g1.trans_lt l))
      have ls : B.lv s = K + 1 := by
        have := hB s
        rcases q.lt_or_eq with h | h
        · have := (B.lt_iff _ _).1 h; rw [lv_tm] at this; omega
        · rw [← h, lv_tm]
      have a1 : om B hB j ≤ B.arg s := by
        rcases q.lt_or_eq with h | h
        · have := (((B.lt_iff _ _).1 h).resolve_left (by rw [lv_tm]; omega)).2
          rw [tm, arg_tp, pl_nl] at this; exact this.le
        · rw [← h, tm, arg_tp, pl_nl]
      have a2 : B.arg s < om B hB (j + 1) := by
        have := (((B.lt_iff _ _).1 s2).resolve_left (by rw [lv_tm]; omega)).2
        rwa [tm, arg_tp, pl_nl] at this
      obtain ⟨y0, k1, k2, k3⟩ := ex_tm' ls a1 a2
      obtain ⟨n, c, h1, h2, h3⟩ := aux y0 fun w hw => by
        have m : w ∈ (B.arg s).1 := by rw [k3]; exact List.mem_append_right _ hw
        exact ⟨k1 w hw, (hz.mem hs).mem m, fun q => B.nf x _ (.go hs (by omega) (.mk m (by omega)))⟩
      refine ⟨n, _, sc B y0, h3, lw_sc B k1, ?_, g2.trans_le (opow_le (rk_lt.2 ?_))⟩
      · rw [os_sc]; exact (Order.add_one_le_of_lt h2).trans le_add_self
      · rw [k2]; exact tm_lt.2 (lt_sc B y0)
theorem bs (L : Lower B Θ g A) (i : ℕ) : Bs B hB Θ g i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro P p τ hτ r
    refine .lim' fun i' hi' V hV => ?_
    suffices ∃ n, Real K K (KT B Θ g) (it P (K + i) [] n) (i' + 1) from this.imp' (fun n => it P (K + i) [] n) fun n h => ⟨.inn (.st [] P (K + i) n (by omega)), h⟩
    rcases lt_or_ge i' p with q | q
    · exact ⟨0, r.le ((Order.add_one_le_of_lt q).trans le_self_add)⟩
    obtain ⟨d, rfl⟩ := exists_add_of_le q
    have hi' := lt_of_add_lt_add_left hi'
    simp only [add_assoc]
    rcases lead hV rfl with rfl | ⟨x, h1, h2, _, h4, h5⟩
    · exact ⟨0, r.le (add_le_add_right (by rw [zero_add]; exact Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)) p)⟩
    · by_cases lx : B.lv x = K
      · have l := (dl_lt B hB h1).1 ((opow_lt_opow_iff_right one_lt_omega0).1 (h4.trans_lt hi')) lx
        exact (reach (hB := hB) L i ih hτ r x lx h2 l).imp fun n h => h.le (add_le_add_right (Order.add_one_le_of_lt h5) p)
      · exact ⟨0, r.le (add_le_add_right ((Order.add_one_le_of_lt h5).trans (opow_le ((dl_lt B hB h1).2 fun e => absurd e lx))) p)⟩

/-! ### All sums -/
/-- The points of lower level in w have realizers. -/
def Good (B : Bz (K + 1) X) (Θ : CNF X) (A : F → X → Prop) (n : ℕ) (w : X) : Prop :=
  B.lv w ≤ K ∧ Hz B Θ w ∧ ∀ e, B.lv e < K → B.Vis (K - 1) e (sg w) → ∃ Y, Kd n Y ∧ A Y e
theorem sums (L : Lower B Θ g A) {e n} (hn : K + e ≤ n) (hΘ : Θ = sg (B.tp hB (om B hB e))) {sz : X → ℕ} (hsz : ∀ x, sz x = 1 + 2 * ((B.arg x).1.map sz).sum) :
    ∀ N (l : List X), (l.map sz).sum < N → (∀ w ∈ l, Good B Θ A n w) → ∃ Z, Kd n Z ∧ Real K K (KT B Θ g) Z (osl l) := by
  intro N
  induction N with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro l hl hg
    rcases List.eq_nil_or_concat l with rfl | ⟨l, x, e0⟩
    · exact ⟨nil, trivial, .zero _⟩
    try rw [List.concat_eq_append] at e0
    subst e0
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hl
    have sx := hsz x
    obtain ⟨P, kP, r⟩ := ih l (by omega) fun w hw => hg w (List.mem_append_left _ hw)
    have ox : osl (l ++ [x]) = osl l + pw x := by rw [osl_append]; exact congrArg _ (add_zero _)
    rw [ox]
    obtain ⟨g1, g2, g3⟩ := hg x (List.mem_append_right _ (List.mem_singleton_self x))
    rcases g1.lt_or_eq with lx | lx
    · obtain ⟨Y, kY, hY⟩ := g3 x lx ((vis_low (by omega)).2 rfl)
      exact ⟨pt P (K - 1) Y, ⟨kP, by omega, kY⟩, (L.had P _ Y x lx hY r).le (add_le_add_right (opow_le_opow_right omega0_pos le_self_add) _)⟩
    have good : ∀ w ∈ (B.arg x).1, B.lv w ≤ K → Good B Θ A n w := fun w hw h => ⟨h, g2.mem hw, fun e' he hv => g3 e' he (by
      by_cases k0 : K = 0
      · omega
      · rw [vis_high (by omega)]; exact vis_iff.2 ⟨w, hw, hv⟩)⟩
    obtain ⟨z, σ1, lz, tz, lw, e1, hz⟩ := dec (hB := hB) lx g2
    have rx := dl_arg B hB lx
    have se : ((B.arg x).1.map sz).sum = ((B.arg z).1.map sz).sum + (σ1.1.map sz).sum := by rw [e1, List.map_append, List.sum_append]
    have sz' := hsz z
    by_cases h1 : σ1 = nl
    · subst h1
      have tx : B.arg x = B.arg z := Subtype.ext (by rw [e1]; exact List.append_nil _)
      have chain : ∀ l0 : List X, (∀ t ∈ l0, t ∈ (B.arg x).1 ∧ B.lv t = K + 1) → ∃ W, Kd n W ∧ ∀ τ : CNF X, τ.1 = l0 → Real K K (KT B Θ g) W (osl l + ω ^ dl B τ) := by
        intro l0
        induction l0 using List.reverseRecOn with
        | nil => exact fun _ => ⟨pt P K nil, ⟨kP, by omega, trivial⟩, fun τ h => by rw [show τ = nl from Subtype.ext h]; exact base (hB := hB) L nil r⟩
        | append_singleton l0 t ihl =>
          intro h
          obtain ⟨W, kW, hW⟩ := ihl fun s hs => h s (List.mem_append_left _ hs)
          obtain ⟨t1, t2⟩ := h t (List.mem_append_right _ (List.mem_singleton_self t))
          obtain ⟨i, hi, y, y1, y2, y3⟩ := ex_tms (hB := hB) (e := e) t1 t2 (hΘ ▸ g2.1)
          have my : ∀ w ∈ y.1, w ∈ (B.arg t).1 := fun w hw => by rw [y3]; exact List.mem_append_right _ hw
          have s1 : sz t ≤ ((B.arg x).1.map sz).sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem t1)
          have s2 := hsz t
          have s3 : ((B.arg t).1.map sz).sum = ((om B hB i).1.map sz).sum + (y.1.map sz).sum := by rw [y3, List.map_append, List.sum_append]
          obtain ⟨Y, kY, hY⟩ := ih y.1 (by omega) fun w hw => ⟨y1 w hw, (g2.mem t1).mem (my w hw), fun e' he hv => g3 e' he (by
            rw [vis_high (by omega)]
            exact .go t1 (by omega) (vis_iff.2 ⟨w, my w hw, hv⟩))⟩
          refine ⟨pt W (K + i + 1) Y, ⟨kW, by omega, kY⟩, fun τ hτ => ?_⟩
          have pr : l0.Pairwise (· ≥ ·) := (List.pairwise_append.1 (hτ ▸ τ.2)).1
          have := sp (bs (hB := hB) L i) hY y y1 (fun V i _ hi => hi) W _ ⟨l0, pr⟩ (fun s hs => (h s (List.mem_append_left _ hs)).2) (hW _ rfl)
          rwa [← y2, ← os_split (σ := τ) (σ0 := ⟨l0, pr⟩) (σ1 := sg t) hτ] at this
      obtain ⟨W, kW, hW⟩ := chain (B.arg x).1 fun t ht => ⟨ht, tz t (tx ▸ ht)⟩
      refine ⟨W, kW, ?_⟩
      have := hW _ rfl
      rwa [rx] at this
    · have sp' : 0 < (σ1.1.map sz).sum := by
        obtain ⟨l1, hl1⟩ := σ1
        cases l1 with
        | nil => exact absurd rfl h1
        | cons a l1 => have := hsz a; rw [List.map_cons, List.sum_cons]; omega
      obtain ⟨Y, kY, hY⟩ := ih (z :: σ1.1) (by rw [List.map_cons, List.sum_cons]; omega) fun w hw => by
        rcases List.mem_cons.1 hw with rfl | hw
        · refine ⟨lz.le, hz, fun e' he hv => g3 e' he ?_⟩
          rw [vis_high (by omega)] at hv ⊢
          exact hv.sub fun w hw => by rw [e1]; exact List.mem_append_left _ hw
        · exact good w (by rw [e1]; exact List.mem_append_right _ hw) (lw w hw)
      refine ⟨pt P K Y, ⟨kP, by omega, kY⟩, ?_⟩
      have := s0 (hB := hB) L hY z σ1 lz tz lw (fun V i _ hi => hi) P _ r
      rwa [← os_split e1, rx] at this
end top
end LogicUnity.CrossRepo.RoadFootZerosDown

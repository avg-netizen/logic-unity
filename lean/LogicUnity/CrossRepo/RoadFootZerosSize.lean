import LogicUnity.CrossRepo.RoadFootZerosDown

/-!
# Bounds 0 above the last kind without a bound: the exact size

A general system, one row of letters, changed at the end only. The kinds 1, …, K have no bound, or bounds of at least 2, K > 0; the kinds above K
have the bound 0. **`start_eq`: the word 0 (K + e + 2) has exactly the size of the terms D_0 τ, τ < Ω^(1+e)**, Ω = D_(K+1) 0, in Buchholz's
notation with D_0, …, D_(K+1). `start_psi`: the same for the collapse of Freund and Rathjen in the repository.

The upper half is `RoadFootZerosUp.start_le`. The lower half: `RoadFootZerosDown.sums` for the top level K, then down to level 0 with
`RoadFootZerosGame.coll` (`step`, `lev_all`, `ground`), and `below_start` as without zeros.
-/

namespace LogicUnity.CrossRepo.RoadFootZerosSize
open RoadFootReachMono RoadFootReachMono.F RoadFootReachCount Relation Ordinal
open RoadFootReachEnds
open RoadFootTwoAll (start start_step)
open RoadFootRankNest (kd_plug)
open RnDilatorIteratedCollapse (CNF cnf_lt_iff Psi NuCollapse omegaDilator)
open RoadFootBuchholz RoadFootBuchholz.Bz RoadFootZerosUp RoadFootZerosGame RoadFootZerosTop RoadFootZerosDown
open RoadFootRankLow (rk rk_lt rk_le_of sz)
open RoadFootRankAll (rk_type cp U emb_U rep_cp)

theorem upr {β k cl X X' a} (h : ReflTransGen (Mv β k) X X') (r : Real β k cl X' a) : Real β k cl X a := by
  rcases reflTransGen_iff_eq_or_transGen.1 h with rfl | h
  · exact r
  · exact r.ups h

section lev
variable {X : Type} [LinearOrder X] [WellFoundedLT X] {K : ℕ} (B : Bz (K + 1) X) (Θ : CNF X)
/-- What is allowed on level k: `V j` must be above the points of level j, for all j < k. -/
def gg : ℕ → (ℕ → F) → X → Prop
  | 0 => fun _ _ => True
  | k + 1 => Up B (Hz B Θ) (gg k) k
abbrev Ck (k : ℕ) := Cl B (Hz B Θ) k (gg B Θ k)
/-- x has a realizer on level k. -/
def RR (n k : ℕ) (x : X) : Prop := ∃ Y, Kd n Y ∧ Real K k (Ck B Θ k) Y (rk x + 1)
theorem gg_loc : ∀ k V V' x, (∀ j < k, V j = V' j) → gg B Θ k V x → gg B Θ k V' x
  | 0, _, _, _, _, _ => trivial
  | k + 1, V, V', x, h, h' => ⟨by rw [← h k (Nat.lt_succ_self k)]; exact h'.1, fun y hy => gg_loc k V V' y (fun j hj => h j (by omega)) (h'.2 y hy)⟩
variable {B Θ}
omit [WellFoundedLT X] in
theorem vis_anti {j k x q} (h : B.Vis k x q) (hj : j ≤ k) (hx : B.lv x ≤ j) : B.Vis j x q := by
  induction h with
  | pt a _ => exact .pt a hx
  | go a b _ ih => exact .go a (by omega) ih
omit [WellFoundedLT X] in
theorem hz_vis {k x q} (h : B.Vis k x q) : (∀ w ∈ q.1, Hz B Θ w) → Hz B Θ x := by
  induction h with
  | pt a _ => exact fun h => h _ a
  | go a _ _ ih => exact fun h => ih fun w hw => (h _ a).mem hw
omit [WellFoundedLT X] in
theorem lv_mono {x y : X} (h : x ≤ y) : B.lv x ≤ B.lv y := by
  rcases h.lt_or_eq with h | rfl
  · rcases (B.lt_iff _ _).1 h with h | h <;> omega
  · exact le_rfl
theorem le_of_rk {x y : X} (h : rk x < rk y + 1) : x ≤ y := by
  have := Order.lt_add_one_iff.1 h
  rwa [← not_lt, rk_lt, not_lt] at this

/-- From level k to level k + 1. -/
theorem lift {k Y a} (hY : Real K k (Ck B Θ k) Y a) : ∀ P b, b ≤ a → (∀ e : X, rk e < b → B.lv e ≤ k) → Real K (k + 1) (Ck B Θ (k + 1)) (pt P k Y) b := by
  have el : ∀ {i b V}, i < b → (∀ e : X, rk e < b → B.lv e ≤ k) → Ck B Θ (k + 1) V i → Ck B Θ k V i := fun {i b V} hi hb hV => by
    obtain ⟨e, _, hz, rfl, h⟩ := hV
    have le := hb e hi
    exact ⟨e, le, hz, rfl, (h e ((vis_low le).2 rfl)).2⟩
  induction hY with
  | @top S a hS ih =>
    refine fun P b hb hl => .lim' fun i hi V hV => ?_
    have r := ih P i (Order.lt_add_one_iff.1 (hi.trans_le hb)) fun e he => hl e (he.trans hi)
    exact ⟨rep P k S 1, .inn (.zero P k [] S 1), r.succ _ _ _ (eraS _ [] _ k S)⟩
  | @gap Y a b _ h ih =>
    refine fun P c hc hl => (ih P (min c a) (min_le_right _ _) fun e he => hl e (he.trans_le (min_le_left _ _))).gap fun V i hV hi => ?_
    exact lt_min hi (h V _ (el hi hl hV) (hi.trans_le hc))
  | @lim _ a f h h' ih =>
    refine fun P b hb hl => .lim' fun i hi V hV => ?_
    have h1 := el hi hl hV
    have h2 := hi.trans_le hb
    exact ⟨_, ts_pt (h _ h2 V h1) P (Nat.le_succ k), ih _ h2 V h1 P _ le_rfl fun e he => hl e ((Order.lt_add_one_iff.1 he).trans_lt hi)⟩

variable {n : ℕ}
theorem RR.up {k x} (h : RR B Θ n k x) (hk : k ≤ n) (hx : B.lv x ≤ k) : RR B Θ n (k + 1) x := by
  obtain ⟨Y, h1, h2⟩ := h
  exact ⟨pt nil k Y, ⟨trivial, hk, h1⟩, lift h2 nil _ le_rfl fun e he => (lv_mono (le_of_rk he)).trans hx⟩
/-- **One level down.** -/
theorem step {k v' cl'} (hk : k + 1 ≤ K) (hn : k + 1 ≤ n) (hv : StrictMono (v' : X → Ordinal.{0}))
    (hcl : ∀ V q, B.lv q = k + 1 → Hz B Θ q → (∀ e, B.Vis k e (B.arg q) → Up B (Hz B Θ) (gg B Θ k) k V e) → cl' V (v' q))
    (HT : ∀ q, B.lv q = k + 1 → Hz B Θ q → (∀ e, B.Vis k e (B.arg q) → RR B Θ n k e) → ∃ X', Kd n X' ∧ Real K (k + 1) cl' X' (v' q + 1)) (x : X) :
    B.lv x = k → Hz B Θ x → (∀ e, B.lv e < k → B.Vis (k - 1) e (B.arg x) → RR B Θ n (k - 1) e) → RR B Θ n k x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro lx hz hl
    have hq : ∀ e, B.Vis k e (B.arg x) → RR B Θ n k e := fun e he => by
      rcases he.lev.lt_or_eq with le | le
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact (hl e le (vis_anti he (Nat.le_succ k) (Nat.lt_succ_iff.1 le))).up (by omega) (Nat.lt_succ_iff.1 le)
      · refine ih e (vis_lt B lx he) le (hz_vis he fun w hw => hz.mem hw) fun e' h1 h2 => hl e' h1 ?_
        exact Vis.of_gi (he.gi le) (by omega) h2
    obtain ⟨P, kP, hP⟩ : ∃ P, Kd n P ∧ ∀ e, B.Vis k e (B.arg x) → Real K k (Ck B Θ k) P (rk e + 1) := by
      rcases Set.eq_empty_or_nonempty {e | B.Vis k e (B.arg x)} with h | h
      · exact ⟨nil, trivial, fun e he => absurd (show e ∈ {e | B.Vis k e (B.arg x)} from he) (by rw [h]; simp)⟩
      · obtain ⟨m, hm, hm'⟩ := Set.exists_max_image _ id (vis_fin B k (B.arg x)) h
        obtain ⟨V, k1, l⟩ := hq m hm
        exact ⟨V, k1, fun e he => l.le (add_le_add_left (rk_mono (hm' e he)) 1)⟩
    obtain ⟨q, lq, aq⟩ := B.ex (k + 1) (by omega) (B.arg x) fun σ h => B.nf x σ (h.anti (by omega))
    obtain ⟨X', kX, hX⟩ := HT q lq (by unfold Hz; rw [aq]; exact hz) (by rw [aq]; exact hq)
    refine ⟨pt P (k + 1) X', ⟨kP, hn, kX⟩, coll hk (gg_loc B Θ k) hv hcl (fun x q h hx => by unfold Hz; rw [← h]; exact hx)
      (fun x b _ hb hx => hz_vis hb fun w hw => hx.mem hw) (fun V x b lx hb hg y hy => ?_) (fun P X' x hx => ?_) _ P X' rfl x q lx lq aq.symm hX
      fun e he => (hP e he).ups (eraS _ [] P (k + 1) X')⟩
    · cases k with
      | zero => trivial
      | succ k =>
        refine hg y ((vis_high (by omega)).2 ?_)
        rcases hb.lev.lt_or_eq with le | le
        · rw [(vis_low (by omega)).1 hy]; exact vis_anti hb (by omega) (by omega)
        · exact Vis.of_gi (hb.gi le) (by omega) ((vis_high (by omega)).1 hy)
    · cases k with
      | zero => exact absurd hx (Nat.not_lt_zero _)
      | succ k =>
        have h1 : Real K (k + 1) (Ck B Θ (k + 1)) (pt P (k + 1) nil) (rk x + 1) := .lim' fun i hi V hV => by
          obtain ⟨e, _, _, rfl, he⟩ := hV
          have le : B.lv e ≤ k := (lv_mono (le_of_rk hi)).trans (Nat.lt_succ_iff.1 hx)
          refine ⟨pt P k (V k), .sup [] P k (Nat.lt_succ_self k) (by simp), lift (he e ((vis_low le).2 rfl)).1 P _ le_rfl fun e' he' => ?_⟩
          exact (lv_mono (le_of_rk he')).trans le
        have s : Mv K (k + 1) (pt P (k + 1 + 1) nil) (it P (k + 1) [] 1) := .go [] [] P (k + 1) 1 hk (by simp) (by simp) fun _ => le_rfl
        exact upr (era (k + 1) X' [(P, k + 1 + 1)]) ((upr (era (k + 1) P [(P, k + 1)]) h1).up s)
end lev

section all
variable {X : Type} [LinearOrder X] [WellFoundedLT X] {κ : ℕ} {B : Bz (κ + 1 + 1) X} {hB : ∀ x, B.lv x ≤ κ + 1 + 1} {Θ : CNF X}
include hB in
theorem add0 {Y a} (hY : Real (κ + 1) κ (Ck B Θ κ) Y a) : ∀ {P j}, Real (κ + 1) (κ + 1) (KT B Θ (gg B Θ (κ + 1))) P j →
    Real (κ + 1) (κ + 1) (KT B Θ (gg B Θ (κ + 1))) (pt P κ Y) (j + ω ^ min a (dl B nl)) := by
  have r1 : ∀ {P j} Y, Real (κ + 1) (κ + 1) (KT B Θ (gg B Θ (κ + 1))) P j → Real (κ + 1) (κ + 1) (KT B Θ (gg B Θ (κ + 1))) (pt P κ Y) (j + 1) :=
    fun Y r => r.succ _ _ _ (eraS _ [] _ κ Y)
  have low : ∀ {x d a}, B.lv x ≤ κ + 1 → pw x ≤ d → d < ω ^ min a (dl B nl) → rk x < a ∧ rk x < dl B nl ∧ B.lv x ≤ κ := fun {x d a} h1 h2 h3 => by
    have h := lt_min_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 (h2.trans_lt h3))
    refine ⟨h.1, h.2, ?_⟩
    by_contra c
    exact absurd ((dl_lt B hB h1).1 h.2 (by omega)) (not_lt.2 (nl_le _))
  have ask : ∀ {V x}, B.lv x ≤ κ → Hz B Θ x → (∀ y, B.lv y < κ + 1 → B.Vis κ y (sg x) → gg B Θ (κ + 1) V y) → Ck B Θ κ V (rk x) :=
    fun {V x} h1 h2 h3 => ⟨x, h1, h2, rfl, (h3 x (by omega) ((vis_low h1).2 rfl)).2⟩
  have step : ∀ {Y a P j}, Y ≠ F.nil → Real (κ + 1) (κ + 1) (KT B Θ (gg B Θ (κ + 1))) P j → (∀ V (x : X), Ck B Θ κ V (rk x) → rk x < a → rk x < dl B nl → ∀ d < ω ^ (rk x + 1),
      ∃ Z, TS (κ + 1) (κ + 1) V (pt P κ Y) Z ∧ Real (κ + 1) (κ + 1) (KT B Θ (gg B Θ (κ + 1))) Z (j + d + 1)) →
      Real (κ + 1) (κ + 1) (KT B Θ (gg B Θ (κ + 1))) (pt P κ Y) (j + ω ^ min a (dl B nl)) := by
    intro Y a P j hY r H
    refine .lim' fun i hi V hV => ?_
    have old : i ≤ j → ∃ X', TS (κ + 1) (κ + 1) V (pt P κ Y) X' ∧ Real (κ + 1) (κ + 1) (KT B Θ (gg B Θ (κ + 1))) X' (i + 1) := fun q =>
      ((r1 Y r).inv i (Order.lt_add_one_iff.2 q) V hV).resolve_left fun ⟨S, h, _⟩ => by injection h with _ _ h; exact hY h
    rcases lt_or_ge i j with q | q
    · exact old q.le
    · obtain ⟨d, rfl⟩ := exists_add_of_le q
      have hi := lt_of_add_lt_add_left hi
      rcases lead hV rfl with rfl | ⟨x, h1, h2, h3, h4, h5⟩
      · exact old (by rw [add_zero])
      · obtain ⟨k1, k2, k3⟩ := low h1 h4 hi
        exact H V x (ask k3 h2 h3) k1 k2 d h5
  induction hY with
  | @top S a hS ih =>
    intro P j r
    refine step (by simp) r fun V x _ l l2 d hd => ?_
    have l' : rk x ≤ min a (dl B nl) := le_min (Order.lt_add_one_iff.1 l) l2.le
    have l' : ω ^ rk x ≤ ω ^ min a (dl B nl) := opow_le_opow_right omega0_pos l'
    have run : ∀ n : ℕ, Real (κ + 1) (κ + 1) (KT B Θ (gg B Θ (κ + 1))) (rep P κ S n) (j + ω ^ rk x * ((n + 1 : ℕ) : Ordinal.{0})) := fun n => by
      induction n with
      | zero => simpa [rep] using (ih r).le (add_le_add_right l' j)
      | succ n ihn => rw [Nat.cast_succ (n + 1), mul_add_one, ← add_assoc]; exact (ih ihn).le (add_le_add_right l' _)
    rw [opow_add_one] at hd
    obtain ⟨n, hn, hd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hd
    obtain ⟨n, rfl⟩ := lt_omega0.1 hn
    refine ⟨_, .inn (.zero P κ [] S n), (run n).le (Order.add_one_le_of_lt (add_lt_add_right (hd.trans_le ?_) j))⟩
    gcongr; exact Nat.le_succ n
  | @gap Y a b _ h ih =>
    intro P j r
    refine (ih r).gap fun V i hV hi => ?_
    rcases lt_or_ge i j with q | q
    · exact q.trans_le le_self_add
    · obtain ⟨d, rfl⟩ := exists_add_of_le q
      have hi := lt_of_add_lt_add_left hi
      refine add_lt_add_right ?_ j
      rcases lead hV rfl with rfl | ⟨x, h1, h2, h3, h4, h5⟩
      · exact opow_pos _ omega0_pos
      · obtain ⟨k1, k2, k3⟩ := low h1 h4 hi
        exact h5.trans_le (opow_le (lt_min (h V _ (ask k3 h2 h3) k1) k2))
  | @lim Y a f h h' ih =>
    intro P j r
    by_cases hY : Y = F.nil
    · subst hY
      refine (r1 F.nil r).gap fun V i hV hi => ?_
      rcases lt_or_ge i j with q | q
      · exact q.trans (lt_add_one _)
      · obtain ⟨d, rfl⟩ := exists_add_of_le q
        have hi := lt_of_add_lt_add_left hi
        rcases lead hV rfl with rfl | ⟨x, h1, h2, h3, h4, h5⟩
        · rw [add_zero]; exact lt_add_one _
        · obtain ⟨k1, k2, k3⟩ := low h1 h4 hi
          exact absurd k1 ((Real.lim f h h').nil (ask k3 h2 h3))
    refine step hY r fun V x hx l l2 d hd => ?_
    refine ⟨_, ts_pt (h (rk x) l V hx) P (Nat.le_succ κ), (ih (rk x) l V hx r).le ?_⟩
    rw [add_assoc, min_eq_left (Order.add_one_le_of_lt l2)]
    exact add_le_add_right (Order.add_one_le_of_lt hd) j
include hB in
theorem low_real : Lower B Θ (gg B Θ (κ + 1)) (fun Y x => Real (κ + 1) κ (Ck B Θ κ) Y (rk x + 1)) where
  hA _ _ _ h := h.1
  had P j Y x hx h r := by
    have := add0 (hB := hB) h r
    rwa [min_eq_left (Order.add_one_le_of_lt ((dl_lt B hB hx.le).2 fun e => by omega))] at this

variable {e n : ℕ}
/-- **Every term of level ≤ K whose lower points have realizers has one.** -/
theorem lev_all (hn : κ + 1 + e ≤ n) (hΘ : Θ = sg (B.tp hB (om B hB e))) : ∀ j k, k + j = κ → ∀ x, B.lv x = k → Hz B Θ x →
    (∀ e, B.lv e < k → B.Vis (k - 1) e (B.arg x) → RR B Θ n (k - 1) e) → RR B Θ n k x := by
  intro j
  induction j with
  | zero =>
    rintro k rfl
    refine step (v' := pw) (cl' := KT B Θ (gg B Θ (k + 1))) le_rfl (by omega) (fun _ _ h => pw_lt h) (fun V q lq hz h => ?_) fun q lq hz h => ?_
    · refine ⟨sg q, fun y hy => by rw [List.mem_singleton.1 hy]; exact ⟨lq.le, hz⟩, os_sg q, fun y hy hv => ?_⟩
      exact h y ((vis_high (by omega)).1 hv)
    · obtain ⟨sz, hsz⟩ := B.ex_rec (β := ℕ) fun _ l => 1 + 2 * l.sum
      obtain ⟨Z, k1, r⟩ := sums (hB := hB) (low_real (hB := hB) (Θ := Θ)) hn hΘ hsz _ [q] (Nat.lt_succ_self _) fun w hw => by
        rw [List.mem_singleton.1 hw]
        exact ⟨lq.le, hz, fun e' he hv => h e' ((vis_high (by omega)).1 hv)⟩
      have r : Real (k + 1) (k + 1) (KT B Θ (gg B Θ (k + 1))) Z (pw q) := by have := r; rwa [show osl [q] = pw q from add_zero _] at this
      exact ⟨pt Z 0 nil, ⟨k1, Nat.zero_le _, trivial⟩, r.top⟩
  | succ j ih =>
    intro k hk
    refine step (v' := rk) (cl' := Ck B Θ (k + 1)) (by omega) (by omega) (fun _ _ h => rk_lt.2 h) (fun V q lq hz h => ?_) fun q lq hz h => ?_
    · exact ⟨q, lq.le, hz, rfl, fun x hx => h x ((vis_high (by omega)).1 hx)⟩
    · exact ih (k + 1) (by omega) q lq hz fun e' _ h' => h e' h'

/-! ### On the ground -/
abbrev T (K : ℕ) : F → F → Prop := Step (Max (Set.Iic K))
theorem ends0 (K : ℕ) (w : F) : Acc (Dn (Max (Set.Iic K))) w := by
  have : Bd (fun i => if i ≤ K then ⊤ else 0) = RoadFootReachMono.Max (Set.Iic K) := by
    funext i A C; exact propext (bd_max (fun i h => if_neg h) (fun i h => if_pos h) i A C)
  rw [← this]; exact ends_bd _ w
noncomputable def Rz (K : ℕ) (w : F) : Ordinal.{0} := (ends0 K w).rank
theorem Rz_lt {K w v} (h : T K w v) : Rz K v < Rz K w := Acc.rank_lt_of_rel (ends0 K w) (r := Dn (Max (Set.Iic K))) h
theorem Rz_le {K w a} (h : ∀ v, T K w v → Rz K v < a) : Rz K w ≤ a := by
  unfold Rz; rw [Acc.rank_eq]; exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (h v s)
theorem Rz_refl {K w v} (h : ReflTransGen (T K) w v) : Rz K v ≤ Rz K w := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact (Rz_lt h).le.trans ih
theorem Rz_emb {K w w'} (e : Emb (some 0) w w') : Rz K w ≤ Rz K w' := (rank_mono (Ok := Max (Set.Iic K)) (fun _ _ _ h => max_free h) (ends0 K w') e).2
theorem st_of_mv {K X X'} (h : Mv K 0 X X') : T K X X' := by
  cases h with
  | rm C S i => exact rem C S i
  | zero P j B S n => exact .zero P j B S n
  | go A B S i n hb h h' _ => exact .go A B S i n ⟨fun q => absurd hb q, fun _ => ⟨h, fun f B' e => Nat.lt_succ_of_le (h' f B' e)⟩⟩
  | st C S i n hb => exact .go [] C S i n ⟨fun _ => rfl, fun q => absurd (show i + 1 ≤ K from q) (by omega)⟩
theorem lift0 {K V V'} (h : T K V V') (P) : T K (pt P 0 V) (pt P 0 V') := by
  cases h with
  | top => exact .zero P 0 [] V' 0
  | zero Q j B S k =>
    change T K (plug [(P, 0)] (plug ((Q, j) :: B) _)) (plug [(P, 0)] (plug B _))
    rw [← plug_app, ← plug_app]; exact .zero Q j (B ++ [(P, 0)]) S k
  | go A B S i k h =>
    change T K (plug [(P, 0)] (plug (A ++ B) _)) (plug [(P, 0)] (plug (A ++ B) _))
    rw [← plug_app, ← plug_app, List.append_assoc]
    refine .go A (B ++ [(P, 0)]) S i k ⟨h.1, fun q => ⟨(h.2 q).1, fun f B' e => ?_⟩⟩
    cases B with
    | nil => cases e; exact Nat.succ_pos i
    | cons g B => cases e; exact (h.2 q).2 _ _ rfl
theorem Rz_in {K} (P V) : Rz K V ≤ Rz K (pt P 0 V) := by
  induction V using (InvImage.wf (Rz K) wellFounded_lt).induction with
  | h V ih => exact Rz_le fun V' s => (ih V' (Rz_lt s)).trans_lt (Rz_lt (lift0 s P))
/-- On the ground, to realize is to have at least that rank. -/
theorem real_R {Y a} (h : Real (κ + 1) 0 (Ck B Θ 0) Y a) : ∀ x, B.lv x = 0 → B.arg x < Θ → rk x < a → rk x < Rz (κ + 1) Y := by
  have hzz : ∀ {x}, B.lv x = 0 → B.arg x < Θ → Hz B Θ x := fun {x} h h' => ⟨h', fun σ g => (B.nf x σ (by rw [h]; exact g)).trans h'⟩
  have ask : ∀ {x}, B.lv x = 0 → B.arg x < Θ → Ck B Θ 0 (fun _ => F.nil) (rk x) := fun {x} h h' => ⟨x, h.le, hzz h h', rfl, fun _ _ => trivial⟩
  induction h with
  | @top S a _ ih =>
    intro x h1 h2 h3
    refine lt_of_le_of_lt (rk_le_of fun y l => ?_) (Rz_lt (.top S))
    have q := (B.lt_iff _ _).1 l
    have ly : B.lv y = 0 := by omega
    exact ih y ly ((q.resolve_left (by omega)).2.trans h2) ((rk_lt.2 l).trans_le (Order.lt_add_one_iff.1 h3))
  | @gap Y a b _ h ih => exact fun x h1 h2 h3 => ih x h1 h2 (h _ _ (ask h1 h2) h3)
  | @lim _ a f h h' ih =>
    intro x h1 h2 h3
    have l := ih _ h3 _ (ask h1 h2) x h1 h2 (lt_add_one _)
    have s := h _ h3 _ (ask h1 h2)
    generalize f _ h3 _ (ask h1 h2) = Z at s l
    cases s with
    | inn s => exact l.trans (Rz_lt (st_of_mv s))
    | sup C S i hi => exact absurd hi (Nat.not_lt_zero _)

/-! ### The word 0 (n + 2) is above all words with jumps at most n + 1 -/
theorem tower {K} (m b) : ∀ C, ReflTransGen (T K) (plug C (it nil n [] (b + 1))) (plug C (pt (U n m b) 0 nil)) := by
  induction b with
  | zero => exact fun C => low C nil (Nat.zero_le n)
  | succ b ih =>
    intro C
    refine (ih ((nil, n) :: C)).trans ((ReflTransGen.single (.zero nil n C (U n m b) m)).trans ?_)
    rw [rep_cp]
    exact (RoadFootReachMono.era' C (cp n (U n m b) m) n (U n m b)).trans (low C _ (Nat.zero_le n))
theorem below_start {K V} (h : Kd n V) : Rz K V < Rz K (start n) := by
  have h1 : Rz K V ≤ Rz K (U n (sz V) (sz V + 1)) := Rz_emb (.of _ (emb_U V h _ _ _ le_rfl le_rfl le_rfl))
  have h2 := h1.trans_lt (Rz_lt (.top _))
  have h3 := h2.trans_le (Rz_refl (tower (sz V) (sz V + 1) []))
  refine (h3.trans_le (Rz_in nil _)).trans (Rz_lt ?_)
  by_cases q : n + 1 ≤ K
  · exact .go [] [(nil, 0)] nil n _ ⟨fun h => absurd q h, fun _ => ⟨by simp, fun f B e => by cases e; exact Nat.zero_lt_succ _⟩⟩
  · exact .go [] [(nil, 0)] nil n _ ⟨fun _ => rfl, fun h => absurd h q⟩

theorem Rz_eq (e : ℕ) : Rz (κ + 1) (start (κ + 1 + e)) = typeLT (Ze B hB e) := by
  refine le_antisymm ?_ (not_lt.1 fun c => ?_)
  · have := RoadFootZerosUp.start_le B hB e (m := fun i => if i ≤ κ + 1 then ⊤ else 0) fun i h => if_neg (by omega)
    refine le_trans (le_of_eq ?_) this
    have q : Bd (fun i => if i ≤ κ + 1 then ⊤ else 0) = RoadFootReachMono.Max (Set.Iic (κ + 1)) := by
      funext i A C; exact propext (bd_max (fun i h => if_neg h) (fun i h => if_pos h) i A C)
    unfold Rz; congr 1; rw [q]
  · obtain ⟨⟨x, h1, h2⟩, he⟩ := typein_surj (α := Ze B hB e) (· < ·) c
    obtain ⟨Y, kY, r⟩ := lev_all (hB := hB) (Θ := sg (B.tp hB (om B hB e))) (n := κ + 1 + e) le_rfl rfl κ 0 (Nat.zero_add κ) x h1
      ⟨h2, fun σ g => (B.nf x σ (by rw [h1]; exact g)).trans h2⟩ fun _ h => absurd h (Nat.not_lt_zero _)
    have l := (real_R r x h1 h2 (lt_add_one _)).trans (below_start (K := κ + 1) kY)
    have : typein (α := Ze B hB e) (· < ·) ⟨x, h1, h2⟩ ≤ rk x := by
      have : ∀ z : Ze B hB e, typein (α := Ze B hB e) (· < ·) z ≤ rk z.1 := fun z => by
        induction z using WellFoundedLT.induction with
        | ind z ihz =>
          refine le_of_forall_lt fun o ho => ?_
          obtain ⟨y, hy⟩ := typein_surj (α := Ze B hB e) (· < ·) (ho.trans (typein_lt_type _ z))
          have hy : typein (α := Ze B hB e) (· < ·) y = o := hy
          subst hy
          have l : y < z := (typein_lt_typein _).1 ho
          exact (ihz y l).trans_lt (rk_lt.2 l)
      exact this _
    rw [show typein (α := Ze B hB e) (· < ·) ⟨x, h1, h2⟩ = Rz (κ + 1) (start (κ + 1 + e)) from he] at this
    exact absurd (this.trans_lt l) (lt_irrefl _)

/-- **Bounds of at least 2 for the kinds 1, …, K = κ + 1, finite or not, the bound 0 above: the word 0 (K + e + 2) has exactly the size of the terms
D_0 τ, τ < Ω^(1+e).** -/
theorem start_eq (e : ℕ) {m : ℕ → ℕ∞} (h2 : ∀ i, 0 < i → i ≤ κ + 1 → 2 ≤ m i) (h0 : ∀ i, κ + 1 < i → m i = 0) :
    (ends_bd m (start (κ + 1 + e))).rank = typeLT (Ze B hB e) := by
  refine le_antisymm (RoadFootZerosUp.start_le B hB e h0) ?_
  rw [← Rz_eq (hB := hB) e]
  obtain ⟨a, l⟩ := RoadFootTwoAll.start_ge (I := {i | 0 < i ∧ i ≤ κ + 1}) (m := m) (fun i hi => h2 i hi.1 hi.2) (κ + 1 + e) (ends_bd m _)
  refine le_trans ?_ l
  have q : ∀ w v, T (κ + 1) w v → Step (Max {i | 0 < i ∧ i ≤ κ + 1}) w v := fun w v h => by
    cases h with
    | top => exact .top _
    | zero P j B S k => exact .zero P j B S k
    | go A B S i k h => exact .go A B S i k ⟨fun q => h.1 fun q' => q ⟨Nat.succ_pos i, q'⟩, fun q => h.2 q.2⟩
  have key : ∀ {w} (b : Acc (Dn (Max {i | 0 < i ∧ i ≤ κ + 1})) w), Rz (κ + 1) w ≤ b.rank := by
    intro w b
    induction b with
    | intro w b ih => exact Rz_le fun v s => (ih v (q _ _ s)).trans_lt (Acc.rank_lt_of_rel (Acc.intro w b) (q _ _ s))
  exact key a
end all

section psi
/-- **The same in the notation of Freund and Rathjen**: the (κ + 3)-collapse of X ↦ ω^X, that is Buchholz's notation with D_0, …, D_(K+1), K = κ + 1. -/
theorem start_nu {X : Type} [LinearOrder X] [WellFoundedLT X] {κ : ℕ} (C : NuCollapse (Fin (κ + 1 + 1 + 1)) omegaDilator.toPredilator X) (e : ℕ) :
    ∃ Ω : X, C.piFst Ω = Fin.last _ ∧ (C.piSnd Ω : CNF X).1 = [] ∧ ∃ Θ : X, C.piFst Θ = Fin.last _ ∧ (C.piSnd Θ : CNF X).1 = List.replicate e Ω ∧
      ∀ m : ℕ → ℕ∞, (∀ i, 0 < i → i ≤ κ + 1 → 2 ≤ m i) → (∀ i, κ + 1 < i → m i = 0) →
        (ends_bd m (start (κ + 1 + e))).rank = typeLT {x : X // C.piFst x = 0 ∧ (C.piSnd x : CNF X) < sg Θ} := by
  let B := ofNu C (κ + 1 + 1) Fin.val Fin.val_strictMono fun k hk => ⟨⟨k, by omega⟩, rfl⟩
  have hB : ∀ x, B.lv x ≤ κ + 1 + 1 := fun x => Nat.le_of_lt_succ (C.piFst x).2
  have h1 : ∀ q, C.piFst (B.tp hB q) = Fin.last _ := fun q => Fin.ext (lv_tp B hB q)
  have h2 : ∀ q, (C.piSnd (B.tp hB q) : CNF X) = q := fun q => arg_tp B hB q
  refine ⟨B.tp hB nl, h1 _, by rw [h2]; rfl, B.tp hB (om B hB e), h1 _, by rw [h2]; rfl, fun m a b => ?_⟩
  rw [start_eq (B := B) (hB := hB) e a b]
  have h : ∀ x, B.lv x = 0 ↔ C.piFst x = 0 := fun x => Fin.val_eq_zero_iff
  exact type_eq.2 ⟨⟨Equiv.subtypeEquivRight fun x => and_congr (h x) Iff.rfl, Iff.rfl⟩⟩
end psi
end LogicUnity.CrossRepo.RoadFootZerosSize

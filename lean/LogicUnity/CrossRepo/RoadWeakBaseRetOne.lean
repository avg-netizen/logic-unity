import LogicUnity.CrossRepo.RoadWeakBaseRetWo

/-!
# WEAK BASE: the restriction theorem without named maps for one number m of points, in every model of RCA₀

* `good_wom`: WO(ω^(ω·m)) gives good pairs for m-tuples of names below ω^ω. The measure of a box is ω·u + s, u the number of places without a condition; only the first box has u = m, and it is one more greatest point (`top_wo`).
* `LowB m`: what the lower bounds use: the restriction theorem for m points in the world ω. `low_core`: a sequence of canonical tuples in which each later one is smaller at some place refutes it.
* `Prt m d z`: the m parts of a name d below ω^(ω·m), where the part number 0 is raised (`Pad`), so that the tuple uses each exponent below N, for a number N above all exponents. N depends only on the parts u > 0 and on the first exponent of the part 0; so a smaller name has a smaller part (`prt_lt`).
* **`ret_iff`**: for each number m of the model, `ResB 𝔐 m` is WO(ω^(ω·m)).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ret
open LogicUnity.CrossRepo.WeakBase Res Rea Reb
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Good pairs -/

/-- **WO(ω^(ω·m)) gives good pairs for m-tuples of names below ω^ω.** -/
theorem good_wom {m : 𝔐.N} (W : WOm 𝔐 m) : GoodP Set.univ (NLt 𝔐) m := by
  classical
  intro κ hκ h
  by_contra bad
  have bad (n k : 𝔐.N) (nk : n < k) : ∃ c, c < m ∧ LexS (NLt 𝔐) (ent (κ k) c) (ent (κ n) c) := by
    by_contra q; exact bad ⟨n, k, nk, fun c hc r => q ⟨c, hc, r⟩⟩
  -- the measure
  obtain ⟨U, hU, eU⟩ := sum_fn (𝔐 := 𝔐) (g := fun b c => if fst (ent b c) = 0 then 1 else 0) (by rdd)
  obtain ⟨S, hS, eS⟩ := sum_fn (𝔐 := 𝔐) (g := fun b c => if fst (ent b c) = 0 then 0 else bo (ent b c)) (by rdd [fn_bo.app1])
  let ch (b x j : 𝔐.N) : 𝔐.N := mkS m fun c => if c = fst j then pair 1 (pair (ent x (fst j)) (snd j)) else ent b c
  have hch : Fn fun v : Fin 3 → 𝔐.N => ch (v 0) (v 1) (v 2) := Fn.mkS (B := fun _ : Fin 3 → 𝔐.N => m) (g := fun v c => if c = fst (v 2) then pair 1 (pair (ent (v 1) (fst (v 2))) (snd (v 2))) else ent (v 0) c) (.const _) (by rdd)
  have chs (b x j : 𝔐.N) := mkS_spec (g := fun c => if c = fst j then pair 1 (pair (ent x (fst j)) (snd j)) else ent b c) (by rdd) m
  have ch1 (b x j : 𝔐.N) (hj : fst j < m) : ent (ch b x j) (fst j) = pair 1 (pair (ent x (fst j)) (snd j)) := by
    have := (chs b x j).2.2 _ hj; beta_reduce at this; rwa [if_pos rfl] at this
  have ch2 (b x j c : 𝔐.N) (hc : c < m) (n : ¬ c = fst j) : ent (ch b x j) c = ent b c := by
    have := (chs b x j).2.2 _ hc; beta_reduce at this; rwa [if_neg n] at this
  have one0 : ¬ (1 : 𝔐.N) = 0 := zero_lt_one'.ne'
  obtain ⟨a, a1, a2, a3⟩ := seq_fn (g := fun _ : 𝔐.N => (0 : 𝔐.N)) (.const _) m
  have f0 : fst (0 : 𝔐.N) = 0 := len_zero
  have a4 {c : 𝔐.N} (hc : c < m) : fst (ent a c) = 0 := by rw [a3 c hc]; exact f0
  -- the first box has the measure (m, 0)
  have Ua : U a m = m := by
    have key : ∀ n, n ≤ m → U a n = n := by
      refine indF (P := fun n => n ≤ m → U a n = n) (by rdd [hU.app2]) (fun _ => (eU a).1) fun n ih hn => ?_
      have hn := (succ_le _ _).mp hn
      rw [(eU a).2, ih hn.le, if_pos (a4 hn)]
    exact key m le_rfl
  have Sa : S a m = 0 := by
    have key : ∀ n, n ≤ m → S a n = 0 := by
      refine indF (P := fun n => n ≤ m → S a n = 0) (by rdd [hS.app2]) (fun _ => (eS a).1) fun n ih hn => ?_
      have hn := (succ_le _ _).mp hn
      rw [(eS a).2, ih hn.le, if_pos (a4 hn), _root_.add_zero]
    exact key m le_rfl
  -- the measures
  have hE : {p : 𝔐.N | (p = pair (fst p) (snd p) ∧ fst p < m) ∨ p = pair m 0} ∈ 𝔐.sets := set0 (by bdd [Fn0.fst, Fn0.snd])
  have lE : Lin {p : 𝔐.N | (p = pair (fst p) (snd p) ∧ fst p < m) ∨ p = pair m 0} (L2 𝔐) := e2_lin.sub hE fun x hx => by
    rcases hx with q | rfl
    exacts [em_e2 q, e2_pair _ _]
  have W' := top_wo (t := pair m 0) lE (em_mem m) (fun _ q => .inl q) (.inr rfl) (fun _ q => q) (fun x q => l2.mpr (.inl (by rw [fst_pair]; exact q.2))) W
  refine box_no (𝔐 := 𝔐) lE (B := fun b => (IsSeq b ∧ len b = m) ∧ (U b m < m ∨ b = a)) (by rdd [hU.app2]) (In := fun b x => ∀ c, c < m → Cd (ent b c) (ent x c)) (by rdd [cd_sig.ap2])
    (μ := fun b => pair (U b m) (S b m)) (by rdd [hU.app2, hS.app2]) (fun b hb => ?_) (J := fun x => pair m x + 1) (by rdd)
    (Ok := fun b x j => (fst j < m ∧ snd j < len (ent x (fst j))) ∧ (fst (ent b (fst j)) = 0 ∨ ent (ent x (fst j)) (snd j) < bo (ent b (fst j)))) (by rdd [fn_bo.app1])
    (ch := ch) hch (fun b x j hb ⟨⟨h1, h2⟩, h3⟩ => ?_) W' hκ (a := a) ⟨⟨a1, a2⟩, .inr rfl⟩ (fun n c hc => .inl (a4 hc)) fun n k b nk hb hn hk => ?_
  · rcases hb.2 with q | rfl
    · exact .inl (em_pair q)
    · exact .inr (by rw [Ua, Sa])
  · -- the measure descends
    have b1 : bo (pair 1 (pair (ent x (fst j)) (snd j))) = ent (ent x (fst j)) (snd j) := by unfold bo; rw [snd_pair, fst_pair, snd_pair]
    have le1 (b : 𝔐.N) (c : 𝔐.N) (hc : c < m) : (if fst (ent (ch b x j) c) = 0 then (1 : 𝔐.N) else 0) ≤ if fst (ent b c) = 0 then 1 else 0 := by
      by_cases e : c = fst j
      · subst e; rw [ch1 b x j h1, fst_pair, if_neg one0]; exact _root_.zero_le
      · rw [ch2 b x j c hc e]
    have U1 : U (ch b x j) m ≤ U b m := sum_le hU eU (le1 b)
    have lt : Less (L2 𝔐) (pair (U (ch b x j) m) (S (ch b x j) m)) (pair (U b m) (S b m)) := by
      refine l2_pair.mpr ?_
      by_cases f : fst (ent b (fst j)) = 0
      · refine .inl (sum_lt hU eU (c := fst j) (le1 b) h1 ?_)
        rw [ch1 b x j h1, fst_pair, if_neg one0, if_pos f]; exact zero_lt_one'
      · have h3 := h3.resolve_left f
        refine .inr ⟨le_antisymm U1 (sum_le hU eU fun c hc => ?_), sum_lt hS eS (c := fst j) (fun c hc => ?_) h1 ?_⟩
        · by_cases e : c = fst j
          · subst e; rw [if_neg f]; exact _root_.zero_le
          · rw [ch2 b x j c hc e]
        · by_cases e : c = fst j
          · subst e; rw [ch1 b x j h1, fst_pair, if_neg one0, if_neg f, b1]; exact h3.le
          · rw [ch2 b x j c hc e]
        · rw [ch1 b x j h1, fst_pair, if_neg one0, if_neg f, b1]; exact h3
    refine ⟨⟨⟨(chs b x j).1, (chs b x j).2.1⟩, .inl ?_⟩, lt⟩
    rcases hb.2 with q | rfl
    · exact U1.trans_lt q
    · refine (l2_pair.mp lt).elim (fun q => q.trans_eq Ua) fun q => ?_
      rw [Sa] at q; exact absurd q.2 (not_lt_zero _)
  · -- the later tuple is in one of the new boxes
    obtain ⟨c, hc, q⟩ := bad n k nk
    obtain ⟨i, i1, i2, i3⟩ := cd_step ((h k).2.2 c hc) (hn c hc) (hk c hc) q
    refine ⟨pair c i, (lt_succ_le _ _).mpr (pair_mono hc.le ?_), ⟨by rw [fst_pair, snd_pair]; exact ⟨hc, i1⟩, by rw [fst_pair, snd_pair]; exact i2⟩, fun d hd => ?_⟩
    · exact i1.le.trans ((len_le _).trans (ent_le _ _))
    · by_cases e : d = c
      · subst e
        have := ch1 b (κ n) (pair d i) (by rwa [fst_pair])
        rw [fst_pair, snd_pair] at this
        rw [this]; exact i3
      · rw [ch2 b (κ n) (pair c i) d hd (by rwa [fst_pair])]; exact hk d hd

/-! ### What the lower bounds use -/

variable (𝔐) in
/-- Below each tuple over ω with a type in Θ there is one with a type in a finite list T of elements of Θ. -/
def LowB (m : 𝔐.N) : Prop := ∀ Θ : Set 𝔐.N, Θ ∈ 𝔐.sets → ∃ T : 𝔐.N, (∀ a, a < len T → ent T a ∈ Θ) ∧
  ∀ s, Pts Set.univ (NLt 𝔐) m s → TypIn Set.univ (NLt 𝔐) Θ s → ∃ a, a < len T ∧ ∃ ρ, (Pts Set.univ (NLt 𝔐) m ρ ∧ Typ Set.univ (NLt 𝔐) ρ (ent T a)) ∧ Abv (NLt 𝔐) m ρ s
theorem lowB_res {m : 𝔐.N} (R : ResB 𝔐 m) : LowB 𝔐 m := fun Θ hΘ => by
  obtain ⟨T, T1, T2⟩ := R Θ hΘ
  refine ⟨T, T1, fun s hs h => ?_⟩
  obtain ⟨a, ha, ρ, r1, r2⟩ := (T2 _ _ nat_wo).2 s hs h
  exact ⟨a, ha, ρ, r1.1, r2⟩
theorem lowB_reb {m : 𝔐.N} (R : RebAt Set.univ (NLt 𝔐) 0 m) : LowB 𝔐 m := fun Θ hΘ => by
  obtain ⟨T, T1, -, T3⟩ := R Θ hΘ
  refine ⟨T, T1, fun s hs h => ?_⟩
  obtain ⟨a, ha, ρ, r1, r2⟩ := T3 s hs h
  exact ⟨a, ha, ρ, ⟨r1.1.1, typB_zero.mp r1.1.2⟩, r2⟩

/-- **Canonical tuples, each later one smaller at some place, refute the restriction theorem.** -/
theorem low_core {m : 𝔐.N} (R : LowB 𝔐 m) {κ : 𝔐.N → 𝔐.N} (hκ : Fn fun w : Fin 1 → 𝔐.N => κ (w 0)) (κc : ∀ n, ∃ r, Res.Can m r (κ n)) (drop : ∀ i j, i < j → ∃ u, u < m ∧ LexS (NLt 𝔐) (ent (κ j) u) (ent (κ i) u)) : False := by
  have l := nlt_lin (𝔐 := 𝔐)
  have κp (n : 𝔐.N) : Pts Set.univ (NLt 𝔐) m (κ n) := (κc n).elim fun _ h => h.1
  obtain ⟨τ, hτ, τs⟩ := tau_ex m
  have ts (n : 𝔐.N) := τs (κ n) ((κc n).elim fun _ h => h.cn)
  have inj (i j : 𝔐.N) (q : i < j) : ¬ τ (κ j) = τ (κ i) := fun e => by
    obtain ⟨_, a⟩ := κc j; obtain ⟨_, b⟩ := κc i
    have := Res.can_uniq a b (ts j) (e ▸ ts i)
    obtain ⟨u, hu, k⟩ := drop i j q
    rw [this] at k
    exact (pw_lin l).irr _ ((κp i).2.2 u hu) (lexL.mpr k)
  have hσ : Fn fun w : Fin 1 → 𝔐.N => τ (κ (w 0)) := hτ.app1 hκ
  obtain ⟨h, hhm, big, hΘ⟩ := thin hσ inj
  obtain ⟨T, T1, T3⟩ := R _ hΘ
  obtain ⟨a, ha, ρ, r1, r2⟩ := T3 (κ (h (T + 1))) (κp _) ⟨_, ⟨T + 1, (lt_succ_le _ _).mpr (big _), rfl⟩, ts _⟩
  obtain ⟨x, hx, e⟩ := T1 a ha
  have xT : x < T + 1 := hx.trans_le ((succ_le _ _).mpr ((lt_succ_le _ _).mpr (ent_le _ _)))
  obtain ⟨_, c⟩ := κc (h x)
  have low := self_least c (ts _) r1.1 (e ▸ r1.2)
  obtain ⟨u, hu, k⟩ := drop _ _ (hhm _ _ xT)
  exact abv_tr l (κp _) r1.1 (κp _) low r2 u hu k

/-! ### The parts, with the last one raised -/

/-- A name with an entry above all entries of another one is larger. -/
theorem lead_lt {x y n : 𝔐.N} (hy : y ∈ Pw Set.univ (NLt 𝔐)) (a : ∀ i, i < len x → ent x i < n) (b : ∃ i, i < len y ∧ n ≤ ent y i) : LexS (NLt 𝔐) x y := by
  obtain ⟨i, hi, h⟩ := b
  have p : 0 < len y := _root_.zero_le.trans_lt hi
  have h0 : n ≤ ent y 0 := by
    rcases (_root_.zero_le (a := i)).eq_or_lt with e | e
    · exact e ▸ h
    · exact h.trans (not_lt.mp fun q => hy.2.2 i hi 0 e (nlt.mpr q))
  refine ⟨0, p, _root_.zero_le, fun j hj => absurd hj (not_lt_zero j), ?_⟩
  rcases (_root_.zero_le (a := len x)).eq_or_lt with e | e
  exacts [.inl e, .inr ⟨e, nlt.mpr ((a 0 e).trans_le h0)⟩]

/-- **The first difference of two names lies in one part**, with the place k of the first difference given (compare `Rea.blk_lt`). -/
theorem blk_at {d d' k : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) (k1 : k < len d) (k2 : k ≤ len d') (k3 : ∀ i, i < k → ent d' i = ent d i) (k4 : k = len d' ∨ k < len d' ∧ Less (L2 𝔐) (ent d' k) (ent d k)) :
    ∀ y y', Rea.Blk d (fst (ent d k)) y → Rea.Blk d' (fst (ent d k)) y' → LexS (NLt 𝔐) y' y := by
  rintro y y' ⟨-, a, -, h1, h2, h3, h4⟩ ⟨-, a', a0', h1', h2', h3', h4'⟩
  generalize hu : fst (ent d k) = u at *
  have a0' := (lt_succ_le _ _).mp a0'
  have ak : a ≤ k := not_lt.mp fun c => RCA0.irrefl _ (hu ▸ h1 k c)
  obtain ⟨i, rfl⟩ := le_iff_exists_add.mp ak
  have hi : i < len y := not_le.mp fun c => by
    have c := add_le_add_right c a
    rcases h4 with e | e
    · exact absurd (c.trans_lt k1) (e ▸ RCA0.irrefl _)
    · exact absurd (hu ▸ fst_anti hd k1 c) (not_le.mpr e)
  have at' {j : 𝔐.N} (h : a ≤ j) (h' : j ≤ a + i) : fst (ent d j) = u := by
    obtain ⟨j, rfl⟩ := le_iff_exists_add.mp h
    rw [h3 j (((add_le_add_iff_left a).mp h').trans_lt hi), fst_pair]
  have le4 (h : a + i < len d') : fst (ent d' (a + i)) ≤ u := by
    rcases k4 with e | ⟨-, e⟩
    · exact absurd h (e ▸ RCA0.irrefl _)
    · rcases l2.mp e with e | e
      exacts [hu ▸ e.le, (e.1.trans hu).le]
  -- the parts begin at the same place
  obtain rfl : a' = a := by
    rcases lt_trichotomy a' a with c | c | c
    · exfalso
      have ck := c.trans_le ak
      have big := h1 a' c
      rw [← k3 a' ck] at big
      rcases (_root_.zero_le (a := len y')).eq_or_lt with z | z
      · rw [← z, _root_.add_zero] at h4'
        rcases h4' with e | e
        · exact absurd (ck.trans_le k2) (e ▸ RCA0.irrefl _)
        · exact RCA0.irrefl _ (big.trans e)
      · have := h3' 0 z
        rw [_root_.add_zero] at this
        rw [this, fst_pair] at big; exact RCA0.irrefl _ big
    · exact c
    · exfalso
      have big := h1' a c
      rcases ak.eq_or_lt with e | e
      · have := le4 (e ▸ c.trans_le a0')
        rw [← e] at this; exact absurd big (not_lt.mpr this)
      · rw [k3 a e, at' le_rfl ak] at big; exact RCA0.irrefl _ big
  have iy : i ≤ len y' := not_lt.mp fun c => by
    have c := add_lt_add_right c a'
    rcases h4' with e | e
    · exact absurd (c.trans_le k2) (e ▸ RCA0.irrefl _)
    · rw [k3 _ c, at' le_self_add c.le] at e; exact RCA0.irrefl _ e
  refine ⟨i, hi, iy, fun j hj => ?_, ?_⟩
  · have := k3 (a' + j) (add_lt_add_right hj a')
    rw [h3 j (hj.trans hi), h3' j (hj.trans_le iy)] at this; exact (pair_inj this).2
  · rcases iy.eq_or_lt with e | e
    · exact .inl e
    · refine .inr ⟨e, nlt.mpr ?_⟩
      have h := (k4.resolve_left ((add_lt_add_right e a').trans_le h2').ne).2
      rw [h3 i hi, h3' i e] at h
      exact ((l2_pair.mp h).resolve_left (RCA0.irrefl _)).2

/-- N is above all second places of d, and N is 1 or it is the next number after an exponent of a part u > 0 or after the first exponent of the part 0. -/
def Bnd (d N : 𝔐.N) : Prop := (¬ N = 0 ∧ ∀ i, i < len d → snd (ent d i) < N) ∧ (N = 1 ∨ ∃ i, i < len d ∧ (snd (ent d i) + 1 = N ∧ (¬ fst (ent d i) = 0 ∨ ∀ j, j < i → ¬ fst (ent d j) = 0)))
theorem bnd_ex {d : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) : ∃ N, Bnd d N := by
  obtain ⟨N, ⟨N0, N1⟩, N2⟩ := sig_least (P := fun N => ¬ N = 0 ∧ ∀ i, i < len d → snd (ent d i) < N) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent, Fn0.snd])) (a := d + 1) ⟨succ_ne_zero _, fun i _ => (lt_succ_le _ _).mpr ((snd_le _).trans (ent_le _ _))⟩
  refine ⟨N, ⟨N0, N1⟩, ?_⟩
  obtain ⟨K, rfl⟩ := (zero_or_succ N).resolve_left N0
  by_cases K0 : K = 0
  · exact .inl (by rw [K0, zero_add])
  obtain ⟨i, hi, e⟩ : ∃ i, i < len d ∧ snd (ent d i) = K := by
    by_contra c
    refine N2 K (lt_succ_self K) ⟨K0, fun i hi => ?_⟩
    rcases (lt_succ _ _).mp (N1 i hi) with q | q
    exacts [q, absurd ⟨i, hi, q⟩ c]
  right
  by_cases f : fst (ent d i) = 0
  · obtain ⟨j, ⟨j1, j2⟩, j3⟩ := sig_least (P := fun j => j ≤ i ∧ fst (ent d j) = 0) (Sig0.sig1 (by bdd [Fn0.ent, Fn0.fst])) ⟨le_rfl, f⟩
    have hj := j1.trans_lt hi
    refine ⟨j, hj, ?_, .inr fun k hk q => j3 k hk ⟨hk.le.trans j1, q⟩⟩
    refine congrArg (· + 1) (le_antisymm ((lt_succ_le _ _).mp (N1 j hj)) (not_lt.mp fun q => ?_))
    rcases j1.eq_or_lt with c | c
    · rw [c, e] at q; exact RCA0.irrefl _ q
    · exact hd.2.2 i hi j c (l2.mpr (.inr ⟨j2.trans f.symm, e ▸ q⟩))
  · exact ⟨i, hi, congrArg (· + 1) e, .inl f⟩

/-- If the first difference lies in the part 0, the bound does not increase. -/
theorem bnd_le {d d' N N' k : 𝔐.N} (hd' : d' ∈ Pw (E2 𝔐) (L2 𝔐)) (h : Bnd d N) (h' : Bnd d' N') (k1 : k < len d) (k3 : ∀ i, i < k → ent d' i = ent d i) (k4 : k = len d' ∨ k < len d' ∧ Less (L2 𝔐) (ent d' k) (ent d k)) (z : fst (ent d k) = 0) : N' ≤ N := by
  rcases h'.2 with e | ⟨i, hi, e, f⟩
  · rw [e, ← zero_add (1 : 𝔐.N)]; exact (succ_le _ _).mpr (pos_iff_ne_zero.mpr h.1.1)
  rw [← e]; refine (succ_le _ _).mpr ?_
  rcases lt_or_ge i k with c | c
  · rw [k3 i c]; exact h.1.2 i (c.trans k1)
  · have kl := c.trans_lt hi
    have lt := (k4.resolve_left kl.ne).2
    have z' : fst (ent d' k) = 0 := by
      rcases l2.mp lt with q | q
      · rw [z] at q; exact absurd q (not_lt_zero _)
      · exact q.1.trans z
    have zi : fst (ent d' i) = 0 := le_antisymm (z' ▸ fst_anti hd' hi c) _root_.zero_le
    have ki : i = k := le_antisymm (not_lt.mp fun q => (f.resolve_left fun g => g zi) k q z') c
    subst ki
    refine lt_trans ?_ (h.1.2 i k1)
    rcases l2.mp lt with q | q
    · rw [z] at q; exact absurd q (not_lt_zero _)
    · exact q.2

/-- z = ((N, y), s): the entries of s are the parts of d, only the part y with number 0 is raised to N. -/
def Prt (m d z : 𝔐.N) : Prop := ((IsSeq (snd z) ∧ len (snd z) = m) ∧ Bnd d (fst (fst z))) ∧ (Rea.Blk d 0 (snd (fst z)) ∧ (∀ u, u < m → 0 < u → Rea.Blk d u (ent (snd z) u)) ∧ Pad (fst (fst z)) (snd (fst z)) (ent (snd z) 0))
theorem prt_sig (m : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Prt m (v 0) (v 1) := by unfold Prt Bnd Pad Up; rdd [blk_sig.ap3, fn_cnt.app2, fn_sb.app2]
theorem prt_ex {m d : 𝔐.N} (m0 : 0 < m) (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) : ∃ z, Prt m d z := by
  obtain ⟨N, hN⟩ := bnd_ex hd
  obtain ⟨y, hy⟩ := Rea.blk_ex hd 0
  obtain ⟨p, hp⟩ := pad_ex hN.1.1 y
  obtain ⟨s, h1, h2, h3⟩ := exists_seq (R := fun u x => (u = 0 ∧ x = p) ∨ (0 < u ∧ Rea.Blk d u x)) (by rdd [blk_sig.ap3]) m fun u _ => by
    rcases (_root_.zero_le (a := u)).eq_or_lt with q | q
    · exact ⟨p, .inl ⟨q.symm, rfl⟩⟩
    · obtain ⟨x, h⟩ := Rea.blk_ex hd u; exact ⟨x, .inr ⟨q, h⟩⟩
  refine ⟨pair (pair N y) s, ?_⟩
  unfold Prt; rw [fst_pair, snd_pair, fst_pair, snd_pair]
  refine ⟨⟨⟨h1, h2⟩, hN⟩, hy, fun u hu q => ((h3 u hu).resolve_left fun h => q.ne' h.1).2, ?_⟩
  rw [((h3 0 m0).resolve_right fun h => RCA0.irrefl _ h.1).2]; exact hp

theorem Prt.lt {d u y N : 𝔐.N} (b : Bnd d N) (h : Rea.Blk d u y) : ∀ j, j < len y → ent y j < N := fun j hj => by
  obtain ⟨-, a, -, -, h3, h4, -⟩ := h
  have := b.1.2 (a + j) ((add_lt_add_right hj a).trans_le h3)
  rwa [h4 j hj, snd_pair] at this

/-- **The parts are a canonical tuple.** -/
theorem Prt.can {m d z : 𝔐.N} (m0 : 0 < m) (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) (h : Prt m d z) : Res.Can m (fst (fst z)) (snd z) := by
  obtain ⟨⟨⟨h1, h2⟩, b⟩, h3, h4, h5⟩ := h
  refine ⟨⟨h1, h2, fun u hu => ?_⟩, fun u hu j hj => ?_, fun v hv => ⟨0, m0, h5.use hv⟩⟩ <;> rcases (_root_.zero_le (a := u)).eq_or_lt with rfl | q
  · exact h5.pw
  · exact (h4 u hu q).pw hd
  · exact ((h5.2.2 j (h5.2.1 ▸ hj)).1).1
  · exact Prt.lt b (h4 u hu q) j hj

/-- **A smaller name has a smaller part.** -/
theorem prt_lt {m d d' z z' : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) (hd' : d' ∈ Pw (E2 𝔐) (L2 𝔐)) (bd : ∀ i, i < len d → fst (ent d i) < m) (h : Prt m d z) (h' : Prt m d' z') (q : LexS (L2 𝔐) d' d) :
    ∃ u, u < m ∧ LexS (NLt 𝔐) (ent (snd z') u) (ent (snd z) u) := by
  obtain ⟨k, k1, k2, k3, k4⟩ := q
  have B := blk_at hd k1 k2 k3 k4
  obtain ⟨⟨-, b⟩, h3, h4, h5⟩ := h; obtain ⟨⟨-, b'⟩, h3', h4', h5'⟩ := h'
  have um := bd k k1
  refine ⟨_, um, ?_⟩
  rcases (_root_.zero_le (a := fst (ent d k))).eq_or_lt with z | z
  · rw [← z] at B ⊢
    have lt := B _ _ h3 h3'
    rcases (bnd_le hd' b b' k1 k3 k4 z.symm).eq_or_lt with e | e
    · rw [e] at h5'; exact pad_lt (h3.pw hd) (Prt.lt b h3) h5 h5' lt
    · obtain ⟨j, hj, a⟩ := h5.use e
      exact lead_lt h5.pw (fun i hi => ((h5'.2.2 i (h5'.2.1 ▸ hi)).1).1) ⟨j, hj, a.ge⟩
  · exact B _ _ (h4 _ um z) (h4' _ um z)

/-- **The restriction theorem in the world ω gives WO(ω^(ω·m)).** -/
theorem wom_of_low {m : 𝔐.N} (R : LowB 𝔐 m) : WOm 𝔐 m := by
  refine ⟨pw_lin (em_lin m), ?_⟩
  rintro ⟨F, f, fd, fs⟩
  have hf := val_fn f
  have fE (n : 𝔐.N) : f.val n ∈ Pw (E2 𝔐) (L2 𝔐) := ⟨(fd n).1, fun i hi => em_e2 ((fd n).2.1 i hi), (fd n).2.2⟩
  have fb (n i : 𝔐.N) (hi : i < len (f.val n)) := ((fd n).2.1 i hi).2
  have fm := Ref.desc e2_lin hf fE fun n => lexL.mp (fs n)
  have m0 : 0 < m := by obtain ⟨k, k1, -⟩ := lexL.mp (fs 0); exact _root_.zero_le.trans_lt (fb 0 k k1)
  obtain ⟨z, hz, zs⟩ := fn_ch (R := fun n y => Prt m (f.val n) y) (by rdd [(prt_sig m).ap2, hf.app1]) fun n => prt_ex m0 (fE n)
  exact low_core R (κ := fun n => snd (z n)) (by rdd [hz.app1]) (fun n => ⟨_, (zs n).can m0 (fE n)⟩) fun i j q => prt_lt (fE i) (fE j) (fb i) (zs i) (zs j) (fm j i q)

/-- **The restriction theorem without named maps, for one number m of points of the model, is WO(ω^(ω·m))**, in every model of RCA₀. -/
theorem ret_iff {m : 𝔐.N} : ResB 𝔐 m ↔ WOm 𝔐 m := ⟨fun R => wom_of_low (lowB_res R), fun W => res_of_good (good_wom W)⟩

end LogicUnity.CrossRepo.WeakBase.Ret

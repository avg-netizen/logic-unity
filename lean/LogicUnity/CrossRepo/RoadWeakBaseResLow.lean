import LogicUnity.CrossRepo.RoadWeakBaseResUp
import LogicUnity.CrossRepo.RoadWeakBaseCltOrd

/-!
# WEAK BASE: the restriction theorem without named maps gives WO(ω^ω), in every model of RCA₀

* `pad_ex`: for a name z below ω^N there is the name z⁺ in which each exponent below N is used once more than in z. z ↦ z⁺ keeps the strict order (`pad_lt`), and z⁺ uses each exponent below N, so it is the least point of its type over the numbers (`self_least`).
* **`res_low`**: `ResB 𝔐 m` for some m ≠ 0 of the model gives WO(ω^ω). A descending sequence below ω^ω is raised to z⁺ and thinned out so that the codes of the types increase; then the types of the constant m-tuples form a set of the model.
  A finite list of these types comes from finitely many terms, and a later term is not above any of them.
* **`res_iff`**: for each standard m ≠ 0, `ResB 𝔐 m` holds iff WO(ω^ω) holds in the model.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Res
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Raising a name -/

/-- The number of places of z⁺ with exponent at least e. -/
noncomputable def Up (N z e : 𝔐.N) : 𝔐.N := cnt z e + sb N e
/-- y is z⁺: at the place j the greatest exponent e < N with more than j places. -/
def Pad (N z y : 𝔐.N) : Prop := IsSeq y ∧ len y = len z + N ∧ ∀ j, j < len z + N → (ent y j < N ∧ j < Up N z (ent y j)) ∧ ∀ e, e < N → j < Up N z e → e ≤ ent y j

theorem cnt_anti {z e e' : 𝔐.N} (h : e ≤ e') : cnt z e' ≤ cnt z e := by
  by_contra q
  have q := not_le.mp q
  rcases (cnt_spec z e).2.1 with k | k
  · exact absurd (q.trans_le (cnt_spec z e').1) (k ▸ RCA0.irrefl _)
  · exact absurd (h.trans ((cnt_spec z e').2.2 _ q)) (not_le.mpr k)
theorem sb_anti {N e e' : 𝔐.N} (h : e < e') (h' : e' ≤ N) : sb N e' < sb N e := by
  by_contra q
  have := add_lt_add_of_lt_of_le h (not_lt.mp q)
  rw [sb_add h', sb_add (h.le.trans h')] at this
  exact RCA0.irrefl _ this
theorem up_anti {N z e e' : 𝔐.N} (h : e < e') (h' : e' ≤ N) : Up N z e' < Up N z e := add_lt_add_of_le_of_lt (cnt_anti h.le) (sb_anti h h')
theorem up_zero (N z : 𝔐.N) : Up N z 0 = len z + N := by
  have a : cnt z 0 = len z := (cnt_spec z 0).2.1.resolve_right (not_lt_zero _)
  have b := sb_add (_root_.zero_le (a := N))
  rw [_root_.zero_add] at b
  rw [Up, a, b]
theorem up_sig (N : 𝔐.N) : Fn fun v : Fin 2 → 𝔐.N => Up N (v 0) (v 1) := by unfold Up; rdd [fn_cnt.app2, fn_sb.app2]
theorem pad_sig (N : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Pad N (v 0) (v 1) := by
  have h := up_sig N
  unfold Pad; rdd [h.app2]

theorem pad_ex {N : 𝔐.N} (hN : N ≠ 0) (z : 𝔐.N) : ∃ y, Pad N z y := by
  have h := up_sig N
  obtain ⟨K, rfl⟩ := (zero_or_succ N).resolve_left hN
  have ex (j : 𝔐.N) (hj : j < len z + (K + 1)) : ∃ x, (x < K + 1 ∧ j < Up (K + 1) z x) ∧ ∀ e, e < K + 1 → j < Up (K + 1) z e → e ≤ x := by
    -- count down from K
    obtain ⟨d, ⟨x, x0, x1, x2⟩, dm⟩ := sig_least (P := fun d => ∃ x, x < K + 1 ∧ (x + d = K ∧ j < Up (K + 1) z x)) (Sig0.sig1 (by rdd [h.app2])) (a := K) ⟨0, pos_iff_ne_zero.mpr (succ_ne_zero _), zero_add _, up_zero (K + 1) z ▸ hj⟩
    refine ⟨x, ⟨x0, x2⟩, fun e he q => not_lt.mp fun k => ?_⟩
    obtain ⟨d', hd'⟩ := le_iff_exists_add.mp ((lt_succ_le _ _).mp he)
    refine dm d' ?_ ⟨e, he, hd'.symm, q⟩
    by_contra c
    have := add_lt_add_of_lt_of_le k (not_lt.mp c)
    rw [x1, ← hd'] at this
    exact RCA0.irrefl _ this
  obtain ⟨y, h1, h2, h3⟩ := exists_seq (R := fun j x => (x < K + 1 ∧ j < Up (K + 1) z x) ∧ ∀ e, e < K + 1 → j < Up (K + 1) z e → e ≤ x) (by rdd [h.app2]) (len z + (K + 1)) ex
  exact ⟨y, h1, h2, h3⟩

theorem Pad.pw {N z y : 𝔐.N} (h : Pad N z y) : y ∈ Pw Set.univ (NLt 𝔐) := by
  refine ⟨h.1, fun _ _ => Set.mem_univ _, fun j hj i hi q => ?_⟩
  have hj := h.2.1 ▸ hj
  obtain ⟨⟨a, b⟩, -⟩ := h.2.2 j hj
  exact absurd (nlt.mp q) (not_lt.mpr ((h.2.2 i (hi.trans hj)).2 _ a (hi.trans b)))
/-- Each exponent below N is used. -/
theorem Pad.use {N z y e : 𝔐.N} (h : Pad N z y) (he : e < N) : ∃ j, j < len y ∧ ent y j = e := by
  have p : Up N z e ≠ 0 := fun k => not_lt_zero _ (k ▸ up_anti (z := z) he le_rfl)
  obtain ⟨j, hj⟩ := (zero_or_succ _).resolve_left p
  have j1 : j < Up N z e := hj ▸ lt_succ_self j
  have j2 : j < len z + N := by
    refine j1.trans_le ?_
    rw [← up_zero]
    rcases (_root_.zero_le (a := e)).eq_or_lt with q | q
    · rw [← q]
    · exact (up_anti q he.le).le
  obtain ⟨⟨a, b⟩, c⟩ := h.2.2 j j2
  refine ⟨j, h.2.1.symm ▸ j2, le_antisymm (not_lt.mp fun q => ?_) (c e he j1)⟩
  have := up_anti (z := z) q a.le
  rw [hj] at this
  exact absurd b (not_lt.mpr ((lt_succ_le _ _).mp this))

/-- **z ↦ z⁺ keeps the strict order** of names below ω^N. -/
theorem pad_lt {N z z' y y' : 𝔐.N} (hz : z ∈ Pw Set.univ (NLt 𝔐)) (b : ∀ i, i < len z → ent z i < N) (h : Pad N z y) (h' : Pad N z' y') (q : LexS (NLt 𝔐) z' z) : LexS (NLt 𝔐) y' y := by
  obtain ⟨k, k1, k2, k3, k4⟩ := q
  obtain ⟨a, ha⟩ : ∃ a, a = ent z k := ⟨_, rfl⟩
  have aN : a < N := ha ▸ b k k1
  have ka : k < cnt z a := ha ▸ cnt_lt hz k1
  -- more than a: the same places
  have same {e : 𝔐.N} (he : a < e) : cnt z' e = cnt z e := by
    have c1 : cnt z e ≤ k := by
      by_contra c; exact absurd (ha ▸ (cnt_spec z e).2.2 k (not_le.mp c)) (not_le.mpr he)
    have c2 : cnt z' e ≤ k := by
      by_contra c
      have c := not_le.mp c
      rcases k4 with e' | ⟨-, e'⟩
      · exact absurd (c.trans_le (cnt_spec z' e).1) (e' ▸ RCA0.irrefl _)
      · exact absurd ((nlt.mp e').trans (ha ▸ he)) (not_lt.mpr ((cnt_spec z' e).2.2 k c))
    rcases lt_trichotomy (cnt z' e) (cnt z e) with q | q | q
    · have x := (cnt_spec z e).2.2 _ q
      have p := q.trans_le c1
      rcases (cnt_spec z' e).2.1 with r | r
      · exact absurd (p.trans_le k2) (r ▸ RCA0.irrefl _)
      · rw [k3 _ p] at r; exact absurd x (not_le.mpr r)
    · exact q
    · have x := (cnt_spec z' e).2.2 _ q
      have p := q.trans_le c2
      rcases (cnt_spec z e).2.1 with r | r
      · exact absurd (p.trans k1) (r ▸ RCA0.irrefl _)
      · rw [k3 _ p] at x; exact absurd x (not_le.mpr r)
  have less : cnt z' a ≤ k := by
    by_contra c
    have c := not_le.mp c
    rcases k4 with e' | ⟨-, e'⟩
    · exact absurd (c.trans_le (cnt_spec z' a).1) (e' ▸ RCA0.irrefl _)
    · exact absurd (nlt.mp e') (not_lt.mpr (ha ▸ (cnt_spec z' a).2.2 k c))
  have Ua : Up N z' a < Up N z a := add_lt_add_of_lt_of_le (less.trans_lt ka) le_rfl
  have Ue {e : 𝔐.N} (he : a < e) : Up N z' e = Up N z e := by unfold Up; rw [same he]
  have top (z : 𝔐.N) : Up N z a ≤ len z + N := by
    rw [← up_zero]
    rcases (_root_.zero_le (a := a)).eq_or_lt with q | q
    · rw [← q]
    · exact (up_anti q aN.le).le
  have j1 := Ua.trans_le (top z)
  refine ⟨Up N z' a, h.2.1.symm ▸ j1, h'.2.1.symm ▸ top z', fun j hj => ?_, ?_⟩
  · obtain ⟨⟨p1, p2⟩, p3⟩ := h.2.2 j (hj.trans j1)
    obtain ⟨⟨q1, q2⟩, q3⟩ := h'.2.2 j (hj.trans_le (top z'))
    have p4 := p3 a aN (hj.trans Ua)
    have q4 := q3 a aN hj
    refine le_antisymm ?_ ?_
    · rcases q4.eq_or_lt with e | e
      · exact e ▸ p4
      · exact p3 _ q1 (Ue e ▸ q2)
    · rcases p4.eq_or_lt with e | e
      · exact e ▸ q4
      · exact q3 _ p1 ((Ue e).symm ▸ p2)
  · rcases (top z').eq_or_lt with e | e
    · exact .inl (h'.2.1.trans e.symm).symm
    · refine .inr ⟨h'.2.1.symm ▸ e, nlt.mpr ?_⟩
      obtain ⟨⟨p1, p2⟩, p3⟩ := h.2.2 _ j1
      obtain ⟨⟨q1, q2⟩, q3⟩ := h'.2.2 _ e
      refine lt_of_lt_of_le (not_le.mp fun c => ?_) (p3 a aN Ua)
      rcases c.eq_or_lt with c | c
      · rw [← c] at q2; exact RCA0.irrefl _ q2
      · exact RCA0.irrefl _ (q2.trans (up_anti c q1.le))

/-! ### Over the numbers, a canonical tuple is the least one of its type -/

theorem tup_ge {e : 𝔐.N} (h : Tup Set.univ (NLt 𝔐) (len e) e) : ∀ i, i < len e → i ≤ ent e i := by
  refine induction _ (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) (fun _ => _root_.zero_le) fun i ih hi => ?_
  exact (succ_le _ _).mpr ((ih ((lt_succ_self i).trans hi)).trans_lt (nlt.mp (h.inc _ hi i (lt_succ_self i))))

theorem self_least {m r κ t s : 𝔐.N} (h : Can m r κ) (k : Typ Set.univ (NLt 𝔐) κ t) (hs : Pts Set.univ (NLt 𝔐) m s) (ts : Typ Set.univ (NLt 𝔐) s t) : Abv (NLt 𝔐) m κ s := by
  have l := nlt_lin (𝔐 := 𝔐)
  obtain ⟨e, κ', e1, e2, e3⟩ := can_ex l hs
  obtain rfl := can_uniq e2 h ((can_typ l hs e1 e2.1 e3).mp ts) k
  intro i hi
  have a := e3 i hi
  refine lexL.not.mp (seq_le (R := fun x y => x = y) (fun x u v hu hv q => ?_) (s := ent κ' i) ⟨a.1, a.1, rfl, fun _ _ => rfl⟩ a)
  subst hu
  exact absurd (nlt.mp q) (not_lt.mpr (hv.2 ▸ tup_ge e1 x hv.1))

/-! ### The lower bound -/

/-- **The restriction theorem for some number m ≠ 0 of points gives WO(ω^ω).** -/
theorem res_low {m : 𝔐.N} (hm : m ≠ 0) (R : ResB 𝔐 m) : WOo 𝔐 := by
  have l := nlt_lin (𝔐 := 𝔐)
  have L := pw_lin l
  refine ⟨L, ?_⟩
  rintro ⟨F, f, fd, fs⟩
  have hf := val_fn f
  have hl : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => LexS (NLt 𝔐) (w 0) (w 1) := Fn0.lexS l.graph (.var 0) (.var 1)
  -- a bound for the exponents
  obtain ⟨N, hN⟩ : ∃ N, N = ent (f.val 0) 0 + 1 := ⟨_, rfl⟩
  have N0 : N ≠ 0 := hN ▸ succ_ne_zero _
  have dn : ∀ n, n = 0 ∨ LexS (NLt 𝔐) (f.val n) (f.val 0) := by
    refine induction _ (Sig0.sig1 (by rdd [hl.ap2, hf.app1])) (.inl rfl) fun n ih => .inr ?_
    rcases ih with rfl | ih
    · exact lexL.mp (fs 0)
    · exact lexL.mp (L.tr _ _ _ (fd _) (fd _) (fd _) (fs n) (lexL.mpr ih))
  have fb (n i : 𝔐.N) (hi : i < len (f.val n)) : ent (f.val n) i < N := by
    have p : 0 < len (f.val n) := _root_.zero_le.trans_lt hi
    have i0 : ent (f.val n) i ≤ ent (f.val n) 0 := by
      rcases zero_or_succ i with rfl | ⟨i, rfl⟩
      · exact le_rfl
      · exact not_lt.mp fun q => (fd n).2.2 _ hi 0 (pos_iff_ne_zero.mpr (succ_ne_zero _)) (nlt.mpr q)
    refine hN ▸ (lt_succ_le _ _).mpr (i0.trans ?_)
    rcases dn n with rfl | ⟨k, k1, k2, k3, k4⟩
    · exact le_rfl
    · rcases zero_or_succ k with rfl | ⟨k, rfl⟩
      · rcases k4 with e | ⟨-, e⟩
        · exact absurd p (e ▸ RCA0.irrefl _)
        · exact (nlt.mp e).le
      · exact (k3 0 (pos_iff_ne_zero.mpr (succ_ne_zero _))).le
  -- the raised names and the constant tuples
  have hp := pad_sig N
  obtain ⟨g, hg, gs⟩ := fn_ch (R := fun n y => Pad N (f.val n) y) (by rdd [hp.ap2, hf.app1]) fun n => pad_ex N0 _
  have gd (n : 𝔐.N) : LexS (NLt 𝔐) (g (n + 1)) (g n) := pad_lt (fd n) (fb n) (gs n) (gs (n + 1)) (lexL.mp (fs n))
  let κ (n : 𝔐.N) : 𝔐.N := mkS m fun _ => g n
  have hκ : Fn fun w : Fin 1 → 𝔐.N => κ (w 0) := Fn.mkS (B := fun _ : Fin 1 → 𝔐.N => m) (g := fun w _ => g (w 0)) (.const _) (by rdd [hg.app1])
  have κs (n : 𝔐.N) := mkS_spec (g := fun _ => g n) (.const _) m
  have κe (n i : 𝔐.N) (hi : i < m) : ent (κ n) i = g n := (κs n).2.2 i hi
  have m0 : 0 < m := pos_iff_ne_zero.mpr hm
  have κc (n : 𝔐.N) : Can m N (κ n) := by
    refine ⟨⟨(κs n).1, (κs n).2.1, fun i hi => by rw [κe n i hi]; exact (gs n).pw⟩, fun i hi j hj => ?_, fun v hv => ⟨0, m0, ?_⟩⟩
    · rw [κe n i hi] at hj ⊢; exact ((gs n).2.2 j ((gs n).2.1 ▸ hj)).1.1
    · rw [κe n 0 m0]; exact (gs n).use hv
  have gm : ∀ j i, i < j → LexS (NLt 𝔐) (g j) (g i) := by
    refine indF (P := fun j => ∀ i, i < j → LexS (NLt 𝔐) (g j) (g i)) (by rdd [hl.ap2, hg.app1]) (fun i hi => absurd hi (not_lt_zero i)) fun j ih i hi => ?_
    rcases (lt_succ _ _).mp hi with q | rfl
    · exact lexL.mp (L.tr _ _ _ (gs _).pw (gs _).pw (gs _).pw (lexL.mpr (gd j)) (lexL.mpr (ih i q)))
    · exact gd i
  -- their types are different
  obtain ⟨τ, hτ, τs⟩ := tau_ex m
  have ts (n : 𝔐.N) := τs (κ n) (κc n).cn
  have inj {i j : 𝔐.N} (q : i < j) : ¬ τ (κ j) = τ (κ i) := fun e => by
    have := can_uniq (κc j) (κc i) (ts j) (e ▸ ts i)
    have : g j = g i := by rw [← κe j 0 m0, this, κe i 0 m0]
    exact L.irr _ (gs i).pw (lexL.mpr (this ▸ gm j i q))
  have hσ : Fn fun w : Fin 1 → 𝔐.N => τ (κ (w 0)) := hτ.app1 hκ
  have hσ' {n : ℕ} {a : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn a) : Fn fun v => τ (κ (a v)) := Fn.app1 (F := fun x => τ (κ x)) hσ ha
  -- later types with larger codes
  have late (n b : 𝔐.N) : ∃ n', n < n' ∧ b < τ (κ n') := by
    by_contra c
    have c (i : 𝔐.N) : τ (κ (n + 1 + i)) < b + 1 := (lt_succ_le _ _).mpr (not_lt.mp fun q => c ⟨n + 1 + i, (lt_succ_self n).trans_le le_self_add, q⟩)
    obtain ⟨-, -, s⟩ := mkS_spec (g := fun i => τ (κ (n + 1 + i))) (by rdd [hσ']) (b + 1 + 1)
    have := inj_le (r := mkS (b + 1 + 1) fun i => τ (κ (n + 1 + i))) (a := b + 1 + 1) (b := b + 1) (fun i hi => by rw [s i hi]; exact c i) fun i hi j hj e => by
      rw [s i hi, s j hj] at e
      rcases lt_trichotomy i j with q | q | q
      exacts [absurd e.symm (inj (add_lt_add_right q _)), q, absurd e (inj (add_lt_add_right q _))]
    exact RCA0.irrefl _ ((lt_succ_self _).trans_le this)
  obtain ⟨h, hh, -, hs⟩ := rec_fn (R := fun _ y y' => y < y' ∧ τ (κ y) < τ (κ y')) (by rdd [hσ']) (P := fun y => y = y) (by rdd) (a := 0) rfl fun _ y _ => by
    obtain ⟨y', a, b⟩ := late y (τ (κ y)); exact ⟨y', rfl, a, b⟩
  have hhm := mono hh fun n => (hs n).2.1
  have hu : Fn fun w : Fin 1 → 𝔐.N => τ (κ (h (w 0))) := hσ' hh
  have hu' {n : ℕ} {a : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn a) : Fn fun v => τ (κ (h (a v))) := Fn.app1 (F := fun x => τ (κ (h x))) hu ha
  have big : ∀ x, x ≤ τ (κ (h x)) := induction _ (Sig0.sig1 (by rdd [hu'])) _root_.zero_le fun x ih => (succ_le _ _).mpr (ih.trans_lt (hs x).2.2)
  -- the set of the types
  have hΘ : {t | ∃ x, x < t + 1 ∧ t = τ (κ (h x))} ∈ 𝔐.sets := set0 (by rdd [hu'])
  obtain ⟨T, T1, T2⟩ := R _ hΘ
  obtain ⟨-, T3⟩ := T2 Set.univ (NLt 𝔐) nat_wo
  obtain ⟨a, ha, ρ, r1, r2⟩ := T3 (κ (h (T + 1))) (κc _).1 ⟨_, ⟨T + 1, (lt_succ_le _ _).mpr (big _), rfl⟩, ts _⟩
  obtain ⟨x, hx, e⟩ := T1 a ha
  have xT : x < T + 1 := hx.trans_le ((succ_le _ _).mpr ((lt_succ_le _ _).mpr (ent_le _ _)))
  have low := self_least (κc (h x)) (ts _) r1.1.1 (e ▸ r1.1.2)
  refine abv_tr l (κc _).1 r1.1.1 (κc _).1 low r2 0 m0 ?_
  rw [κe _ 0 m0, κe _ 0 m0]
  exact gm _ _ (hhm _ _ xT)

/-- **The restriction theorem for a standard number m ≠ 0 of points, without named maps, is WO(ω^ω)**, in every model of RCA₀. -/
theorem res_iff {m : ℕ} (hm : m ≠ 0) : ResB 𝔐 (m : 𝔐.N) ↔ WO (Pw Set.univ (NLt 𝔐)) (LexL (NLt 𝔐)) := by
  refine ⟨res_low ?_, fun W => res_up W m⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Nat.cast_succ]; exact succ_ne_zero _

end LogicUnity.CrossRepo.WeakBase.Res

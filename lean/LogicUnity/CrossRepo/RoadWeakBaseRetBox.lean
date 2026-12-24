import LogicUnity.CrossRepo.RoadWeakBaseRetNam

/-!
# WEAK BASE: a well-order of names with marks gives good pairs for tuples of names, in every model of RCA₀

* `WOc 𝔐 m`: the names with sums and marks over the exponents ω·u + s, u < m, are a well-order: this is WO(N(ω·m)), for one number m of the model.
* `Cts g y`: the nonincreasing list y in which g e entries are at least e. `cts_ex`, `cts_lt`. So finitely many lists can be put together into one, and this is strictly increasing in each of them (`cnt_dec`).
* **`goodC`**: `WOc 𝔐 m` gives good pairs for m-tuples of names over ω. A bound of a box is a term, that is, a seed or none with a list of marks. The measure of a box is a term over ω·m: its seed is ω·u + s, u the number of places without a condition and s the sum of the seeds of the bounds; its list is made of all lists of the bounds.
* **`resC_up`**: `WOc 𝔐 m` gives `ResC 𝔐 m`, m ≥ 1.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ret
open LogicUnity.CrossRepo.WeakBase Res Rea
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable (𝔐) in
/-- **WO(N(ω·m)) in the model**, for one number m of the model. -/
def WOc (m : 𝔐.N) : Prop := WO (NmD (EM 𝔐 m) (L2 𝔐)) (NmL (L2 𝔐))

/-! ### Lists with given numbers of entries -/

/-- y is the nonincreasing list with g e entries that are at least e. -/
def Cts (g : 𝔐.N → 𝔐.N) (y : 𝔐.N) : Prop := IsSeq y ∧ len y = g 0 ∧ ∀ j, j < len y → j < g (ent y j) ∧ ∀ e, j < g e → e ≤ ent y j

theorem cts_ex {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (anti : ∀ e e', e ≤ e' → g e' ≤ g e) {n : 𝔐.N} (z : g n = 0) :
    ∃ y, Cts g y ∧ ∀ j, j < len y → ent y j < n := by
  obtain ⟨y, h1, h2, h3⟩ := exists_seq (R := fun j x => j < g x ∧ ¬ j < g (x + 1)) (by rdd [hg.app1]) (g 0) fun j hj => by
    obtain ⟨e, e1, e2⟩ := sig_least (P := fun e => ¬ j < g e) (Sig0.sig1 (by rdd [hg.app1])) (a := n) (z ▸ not_lt_zero j)
    obtain ⟨x, rfl⟩ := (zero_or_succ e).resolve_left fun q => e1 (q ▸ hj)
    exact ⟨x, not_not.mp (e2 x (lt_succ_self x)), e1⟩
  refine ⟨y, ⟨h1, h2, fun j hj => ?_⟩, fun j hj => ?_⟩ <;> obtain ⟨a, b⟩ := h3 j (h2 ▸ hj)
  · exact ⟨a, fun e he => not_lt.mp fun q => b (he.trans_le (anti _ _ ((succ_le _ _).mpr q)))⟩
  · exact not_le.mp fun q => not_lt_zero j (z ▸ a.trans_le (anti _ _ q))

theorem Cts.pw {g : 𝔐.N → 𝔐.N} {y : 𝔐.N} (h : Cts g y) : y ∈ Pw Set.univ (NLt 𝔐) :=
  ⟨h.1, fun _ _ => Set.mem_univ _, fun j hj i hi q => absurd (nlt.mp q) (not_lt.mpr ((h.2.2 i (hi.trans hj)).2 _ (hi.trans (h.2.2 j hj).1)))⟩

/-- **If the numbers agree above a and decrease at a, the list decreases.** -/
theorem cts_lt {g g' : 𝔐.N → 𝔐.N} {y y' a : 𝔐.N} (h : Cts g y) (h' : Cts g' y') (an : ∀ e e', e ≤ e' → g e' ≤ g e) (an' : ∀ e e', e ≤ e' → g' e' ≤ g' e) (same : ∀ e, a < e → g' e = g e) (less : g' a < g a) : LexS (NLt 𝔐) y' y := by
  have k1 : g' a < len y := h.2.1 ▸ less.trans_le (an _ _ _root_.zero_le)
  have k2 : g' a ≤ len y' := h'.2.1 ▸ an' _ _ _root_.zero_le
  refine ⟨g' a, k1, k2, fun i hi => ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := h.2.2 i (hi.trans k1); obtain ⟨q1, q2⟩ := h'.2.2 i (hi.trans_le k2)
    refine le_antisymm ?_ ?_
    · rcases (q2 a hi).eq_or_lt with e | e
      · exact e ▸ p2 a (hi.trans less)
      · exact p2 _ (same _ e ▸ q1)
    · rcases (p2 a (hi.trans less)).eq_or_lt with e | e
      · exact e ▸ q2 a hi
      · exact q2 _ ((same _ e).symm ▸ p1)
  · rcases k2.eq_or_lt with e | e
    · exact .inl e
    · refine .inr ⟨e, nlt.mpr (lt_of_lt_of_le (not_le.mp fun c => ?_) ((h.2.2 _ k1).2 a less))⟩
      exact RCA0.irrefl _ ((h'.2.2 _ e).1.trans_le (an' _ _ c))

/-- **A smaller list has at some a fewer entries that are at least a, and the same numbers above a.** -/
theorem cnt_dec {z z' : 𝔐.N} (hz : z ∈ Pw Set.univ (NLt 𝔐)) (q : LexS (NLt 𝔐) z' z) : ∃ a, (∀ e, a < e → cnt z' e = cnt z e) ∧ cnt z' a < cnt z a := by
  obtain ⟨k, k1, k2, k3, k4⟩ := q
  obtain ⟨a, ha⟩ : ∃ a, a = ent z k := ⟨_, rfl⟩
  have ka : k < cnt z a := ha ▸ cnt_lt hz k1
  refine ⟨a, fun e he => ?_, ?_⟩
  · have c1 : cnt z e ≤ k := by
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
  · refine lt_of_le_of_lt ?_ ka
    by_contra c
    have c := not_le.mp c
    rcases k4 with e' | ⟨-, e'⟩
    · exact absurd (c.trans_le (cnt_spec z' a).1) (e' ▸ RCA0.irrefl _)
    · exact absurd (nlt.mp e') (not_lt.mpr (ha ▸ (cnt_spec z' a).2.2 k c))

/-- Above all entries the number is 0. -/
theorem cnt_big {z e : 𝔐.N} (h : z < e) : cnt z e = 0 := by
  by_contra c
  exact absurd ((cnt_spec z e).2.2 0 (pos_iff_ne_zero.mpr c)) (not_le.mpr ((ent_le _ _).trans_lt h))

theorem sum_zero {g S : 𝔐.N → 𝔐.N → 𝔐.N} (hS : Fn fun v : Fin 2 → 𝔐.N => S (v 0) (v 1)) (eS : ∀ b, S b 0 = 0 ∧ ∀ c, S b (c + 1) = S b c + g b c) {b m : 𝔐.N} (h : ∀ c, c < m → g b c = 0) : S b m = 0 := by
  have key : ∀ n, n ≤ m → S b n = 0 := by
    refine indF (P := fun n => n ≤ m → S b n = 0) (by rdd [hS.app2]) (fun _ => (eS b).1) fun n ih hn => ?_
    have hn := (succ_le _ _).mp hn
    rw [(eS b).2, ih hn.le, h n hn, _root_.add_zero]
  exact key m le_rfl

/-! ### Conditions on one name -/

/-- The condition f on the name x: none if fst f = 0; else, for f = (_, (z, k)): x begins with z↾k, and all later terms are below the term z_k. -/
def Cdt (f x : 𝔐.N) : Prop := fst f = 0 ∨ (snd (snd f) ≤ len x ∧ (∀ i, i < snd (snd f) → ent x i = ent (fst (snd f)) i) ∧ ∀ i, i < len x → snd (snd f) ≤ i → Less (TL (NLt 𝔐)) (ent x i) (bo f))
theorem cdt_sig : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Cdt (v 0) (v 1) := by
  have h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Less (TL (NLt 𝔐)) (v 0) (v 1) := Fn0.less (td_lin (nlt_lin (𝔐 := 𝔐))).graph (.var 0) (.var 1)
  unfold Cdt; rdd [h.ap2, fn_bo.app1]

/-- **If y < x, both with the condition f, then y has a condition with a smaller bound, made from x.** -/
theorem cdt_step {f x y : 𝔐.N} (hx : x ∈ NmD Set.univ (NLt 𝔐)) (hy : y ∈ NmD Set.univ (NLt 𝔐)) (cx : Cdt f x) (cy : Cdt f y) (q : LexS (TL (NLt 𝔐)) y x) :
    ∃ k, k < len x ∧ (fst f = 0 ∨ Less (TL (NLt 𝔐)) (ent x k) (bo f)) ∧ Cdt (pair 1 (pair x k)) y := by
  have l := td_lin (nlt_lin (𝔐 := 𝔐))
  obtain ⟨k, k1, k2, k3, k4⟩ := q
  refine ⟨k, k1, ?_, .inr ?_⟩
  · by_cases f0 : fst f = 0
    · exact .inl f0
    obtain ⟨h1, h2, h3⟩ := cx.resolve_left f0
    obtain ⟨h1', h2', -⟩ := cy.resolve_left f0
    refine .inr (h3 k k1 (not_lt.mp fun c => ?_))
    rcases k4 with e | ⟨-, e⟩
    · exact absurd (c.trans_le h1') (e ▸ RCA0.irrefl _)
    · rw [h2 k c, ← h2' k c] at e
      exact l.irr _ (hy.2.1 k (c.trans_le h1')) e
  · rw [snd_pair, fst_pair, snd_pair]
    refine ⟨k2, k3, fun i hi ki => ?_⟩
    have eb : bo (pair 1 (pair x k)) = ent x k := by unfold bo; rw [snd_pair, fst_pair, snd_pair]
    rw [eb]
    rcases k4 with e | ⟨h, e⟩
    · exact absurd (ki.trans_lt hi) (e ▸ RCA0.irrefl _)
    · rcases ki.eq_or_lt with rfl | ki
      · exact e
      · rcases l.tot _ _ (hy.2.1 i hi) (hy.2.1 k h) with r | r | r
        · exact l.tr _ _ _ (hy.2.1 i hi) (hy.2.1 k h) (hx.2.1 k k1) r e
        · exact r ▸ e
        · exact absurd r (hy.2.2 i hi k ki)

/-! ### Good pairs -/

/-- **WO(N(ω·m)) gives good pairs for m-tuples of names over ω.** -/
theorem goodC {m : 𝔐.N} (W : WOc 𝔐 m) : GoodP (TD Set.univ) (TL (NLt 𝔐)) m := by
  classical
  intro κ hκ h
  by_contra bad
  have bad (n k : 𝔐.N) (nk : n < k) : ∃ c, c < m ∧ LexS (TL (NLt 𝔐)) (ent (κ k) c) (ent (κ n) c) := by
    by_contra q; exact bad ⟨n, k, nk, fun c hc r => q ⟨c, hc, r⟩⟩
  have lT := td_lin (nlt_lin (𝔐 := 𝔐))
  have hT : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 ∈ TD (Set.univ : Set 𝔐.N) := Fn0.memF lT.dom (.var 0)
  have hTL : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Less (TL (NLt 𝔐)) (v 0) (v 1) := Fn0.less lT.graph (.var 0) (.var 1)
  -- the measure
  obtain ⟨U, hU, eU⟩ := sum_fn (𝔐 := 𝔐) (g := fun b c => if fst (ent b c) = 0 then 1 else 0) (by rdd)
  obtain ⟨S, hS, eS⟩ := sum_fn (𝔐 := 𝔐) (g := fun b c => if fst (ent b c) = 0 then 0 else fst (bo (ent b c))) (by rdd [fn_bo.app1])
  obtain ⟨G, hG, eG⟩ := sum_fn (𝔐 := 𝔐) (g := fun p c => if fst (ent (fst p) c) = 0 then 0 else cnt (snd (bo (ent (fst p) c))) (snd p)) (by rdd [fn_bo.app1, fn_cnt.app2])
  have G1 (b e c : 𝔐.N) : (if fst (ent (fst (pair b e)) c) = 0 then 0 else cnt (snd (bo (ent (fst (pair b e)) c))) (snd (pair b e))) = if fst (ent b c) = 0 then 0 else cnt (snd (bo (ent b c))) e := by rw [fst_pair, snd_pair]
  have Ga (b e e' : 𝔐.N) (q : e ≤ e') : G (pair b e') m ≤ G (pair b e) m := sum_le hG eG fun c _ => by
    rw [G1, G1]
    split_ifs
    exacts [le_rfl, cnt_anti q]
  have Gz (b : 𝔐.N) : G (pair b (b + 1)) m = 0 := sum_zero hG eG fun c _ => by
    rw [G1]
    split_ifs
    · rfl
    · refine cnt_big ((lt_succ_le _ _).mpr ((snd_le _).trans ?_))
      unfold bo; exact (ent_le _ _).trans ((fst_le _).trans ((snd_le _).trans (ent_le _ _)))
  -- all lists put together
  obtain ⟨M, hM, Ms⟩ := fn_ch (R := fun b y => (IsSeq y ∧ len y = G (pair b 0) m) ∧ ∀ j, j < len y → (ent y j < b + 1 ∧ j < G (pair b (ent y j)) m) ∧ ∀ e, e < b + 1 → j < G (pair b e) m → e ≤ ent y j) (by rdd [hG.app2]) fun b => by
    obtain ⟨y, h1, h2⟩ := cts_ex (g := fun e => G (pair b e) m) (by rdd [hG.app2]) (Ga b) (Gz b)
    exact ⟨y, ⟨h1.1, h1.2.1⟩, fun j hj => ⟨⟨h2 j hj, (h1.2.2 j hj).1⟩, fun e _ => (h1.2.2 j hj).2 e⟩⟩
  have Mc (b : 𝔐.N) : Cts (fun e => G (pair b e) m) (M b) := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := Ms b
    refine ⟨h1, h2, fun j hj => ⟨(h3 j hj).1.2, fun e he => (h3 j hj).2 e (not_le.mp fun q => ?_) he⟩⟩
    exact not_lt_zero j (Gz b ▸ he.trans_le (Ga b _ _ q))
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
  -- the first box has the measure (m, 0) with the empty list
  have Ua : U a m = m := by
    have key : ∀ n, n ≤ m → U a n = n := by
      refine indF (P := fun n => n ≤ m → U a n = n) (by rdd [hU.app2]) (fun _ => (eU a).1) fun n ih hn => ?_
      have hn := (succ_le _ _).mp hn
      rw [(eU a).2, ih hn.le, if_pos (a4 hn)]
    exact key m le_rfl
  have Sa : S a m = 0 := sum_zero hS eS fun c hc => by rw [if_pos (a4 hc)]
  have Ma : M a = 0 := eq_nil (Mc a).1 ((Mc a).2.1.trans (sum_zero hG eG fun c hc => by rw [G1, if_pos (a4 hc)]))
  -- the measures
  let t0 : 𝔐.N := pair (pair m 0 + 1) 0
  have tE {u s z : 𝔐.N} (hz : z ∈ Pw Set.univ (NLt 𝔐)) {E : Set 𝔐.N} (hu : pair u s ∈ E) : pair (pair u s + 1) z ∈ TD E :=
    ⟨by rw [fst_pair, snd_pair], .inr ⟨pair u s, by rw [fst_pair]; exact lt_succ_self _, fst_pair _ _, hu⟩, by rw [snd_pair]; exact hz⟩
  have lW := td_lin (em_lin (𝔐 := 𝔐) m)
  have l2T := td_lin (e2_lin (𝔐 := 𝔐))
  have sT (x : 𝔐.N) (hx : x ∈ TD (EM 𝔐 m)) : x ∈ TD (E2 𝔐) := ⟨hx.1, hx.2.1.imp id fun ⟨y, h1, h2, h3⟩ => ⟨y, h1, h2, em_e2 h3⟩, hx.2.2⟩
  have hE : {p : 𝔐.N | p ∈ TD (EM 𝔐 m) ∨ p = t0} ∈ 𝔐.sets := set0 (by bdd [Fn0.memF lW.dom])
  have lE : Lin {p : 𝔐.N | p ∈ TD (EM 𝔐 m) ∨ p = t0} (TL (L2 𝔐)) := l2T.sub hE fun x hx => by
    rcases hx with q | rfl
    exacts [sT x q, tE pw_nil (e2_pair _ _)]
  have W' := top_wo (t := t0) lE lW.dom (fun _ q => .inl q) (.inr rfl) (fun _ q => q) (fun x q => tl_iff.mpr (.inl ?_)) W
  swap
  · show OLt _ _ (fst (pair _ _)); rw [fst_pair]
    rcases q.2.1 with e | ⟨y, -, e, hy⟩
    · rw [e]; exact zero_olt _
    · rw [e]; exact olt_succ.mpr (l2.mpr (.inl (by rw [fst_pair]; exact hy.2)))
  refine box_no (𝔐 := 𝔐) lE (B := fun b => ((IsSeq b ∧ len b = m) ∧ ∀ c, c < m → fst (ent b c) = 0 ∨ bo (ent b c) ∈ TD (Set.univ : Set 𝔐.N)) ∧ (U b m < m ∨ b = a)) (by rdd [hU.app2, hT.ap1, fn_bo.app1])
    (In := fun b x => ∀ c, c < m → Cdt (ent b c) (ent x c)) (by rdd [cdt_sig.ap2])
    (μ := fun b => pair (pair (U b m) (S b m) + 1) (M b)) (by rdd [hU.app2, hS.app2, hM.app1]) (fun b hb => ?_) (J := fun x => pair m x + 1) (by rdd)
    (Ok := fun b x j => ((fst j < m ∧ snd j < len (ent x (fst j))) ∧ ent (ent x (fst j)) (snd j) ∈ TD (Set.univ : Set 𝔐.N)) ∧ (fst (ent b (fst j)) = 0 ∨ Less (TL (NLt 𝔐)) (ent (ent x (fst j)) (snd j)) (bo (ent b (fst j))))) (by rdd [fn_bo.app1, hT.ap1, hTL.ap2])
    (ch := ch) hch (fun b x j hb ⟨⟨⟨h1, h2⟩, h2'⟩, h3⟩ => ?_) W' hκ (a := a) ⟨⟨⟨a1, a2⟩, fun c hc => .inl (a4 hc)⟩, .inr rfl⟩ (fun n c hc => .inl (a4 hc)) fun n k b nk hb hn hk => ?_
  · rcases hb.2 with q | rfl
    · exact .inl (tE (Mc b).pw (em_pair q))
    · right; show pair _ _ = t0; rw [Ua, Sa, Ma]
  · -- the measure descends
    have b1 : bo (pair 1 (pair (ent x (fst j)) (snd j))) = ent (ent x (fst j)) (snd j) := by unfold bo; rw [snd_pair, fst_pair, snd_pair]
    have le1 (b : 𝔐.N) (c : 𝔐.N) (hc : c < m) : (if fst (ent (ch b x j) c) = 0 then (1 : 𝔐.N) else 0) ≤ if fst (ent b c) = 0 then 1 else 0 := by
      by_cases e : c = fst j
      · subst e; rw [ch1 b x j h1, fst_pair, if_neg one0]; exact _root_.zero_le
      · rw [ch2 b x j c hc e]
    have U1 : U (ch b x j) m ≤ U b m := sum_le hU eU (le1 b)
    have lt : Less (L2 𝔐) (pair (U (ch b x j) m) (S (ch b x j) m)) (pair (U b m) (S b m)) ∨ (pair (U (ch b x j) m) (S (ch b x j) m) = pair (U b m) (S b m) ∧ LexS (NLt 𝔐) (M (ch b x j)) (M b)) := by
      by_cases f : fst (ent b (fst j)) = 0
      · refine .inl (l2_pair.mpr (.inl (sum_lt hU eU (c := fst j) (le1 b) h1 ?_)))
        rw [ch1 b x j h1, fst_pair, if_neg one0, if_pos f]; exact zero_lt_one'
      · have h3 := h3.resolve_left f
        have U2 : U (ch b x j) m = U b m := le_antisymm U1 (sum_le hU eU fun c hc => by
          by_cases e : c = fst j
          · subst e; rw [if_neg f]; exact _root_.zero_le
          · rw [ch2 b x j c hc e])
        rcases tl_iff.mp h3 with h3 | ⟨h3, h4⟩
        · refine .inl (l2_pair.mpr (.inr ⟨U2, sum_lt hS eS (c := fst j) (fun c hc => ?_) h1 ?_⟩))
          · by_cases e : c = fst j
            · subst e; rw [ch1 b x j h1, fst_pair, if_neg one0, if_neg f, b1]; exact (olt_nat.mp h3).le
            · rw [ch2 b x j c hc e]
          · rw [ch1 b x j h1, fst_pair, if_neg one0, if_neg f, b1]; exact olt_nat.mp h3
        · have S2 : S (ch b x j) m = S b m := by
            refine le_antisymm (sum_le hS eS fun c hc => ?_) (sum_le hS eS fun c hc => ?_) <;>
            · by_cases e : c = fst j
              · subst e; rw [ch1 b x j h1, fst_pair, if_neg one0, if_neg f, b1, h3]
              · rw [ch2 b x j c hc e]
          have pz : snd (bo (ent b (fst j))) ∈ Pw Set.univ (NLt 𝔐) := ((hb.1.2 _ h1).resolve_left f).2.2
          obtain ⟨e0, s1, s2⟩ := cnt_dec pz (lexL.mp h4)
          have g1 (e : 𝔐.N) (he : cnt (snd (ent (ent x (fst j)) (snd j))) e ≤ cnt (snd (bo (ent b (fst j)))) e) : ∀ c, c < m → (if fst (ent (fst (pair (ch b x j) e)) c) = 0 then 0 else cnt (snd (bo (ent (fst (pair (ch b x j) e)) c))) (snd (pair (ch b x j) e))) ≤
              if fst (ent (fst (pair b e)) c) = 0 then 0 else cnt (snd (bo (ent (fst (pair b e)) c))) (snd (pair b e)) := fun c hc => by
            rw [G1, G1]
            by_cases q : c = fst j
            · subst q; rw [ch1 b x j h1, fst_pair, if_neg one0, if_neg f, b1]; exact he
            · rw [ch2 b x j c hc q]
          have g2 (e : 𝔐.N) (he : cnt (snd (bo (ent b (fst j)))) e ≤ cnt (snd (ent (ent x (fst j)) (snd j))) e) : ∀ c, c < m → (if fst (ent (fst (pair b e)) c) = 0 then 0 else cnt (snd (bo (ent (fst (pair b e)) c))) (snd (pair b e))) ≤
              if fst (ent (fst (pair (ch b x j) e)) c) = 0 then 0 else cnt (snd (bo (ent (fst (pair (ch b x j) e)) c))) (snd (pair (ch b x j) e)) := fun c hc => by
            rw [G1, G1]
            by_cases q : c = fst j
            · subst q; rw [ch1 b x j h1, fst_pair, if_neg one0, if_neg f, b1]; exact he
            · rw [ch2 b x j c hc q]
          refine .inr ⟨by rw [U2, S2], cts_lt (a := e0) (Mc b) (Mc (ch b x j)) (Ga b) (Ga _) (fun e he => ?_) ?_⟩
          · exact le_antisymm (sum_le hG eG (g1 e (s1 e he).le)) (sum_le hG eG (g2 e (s1 e he).ge))
          · refine sum_lt hG eG (c := fst j) (g1 e0 s2.le) h1 ?_
            rw [G1, G1, ch1 b x j h1, fst_pair, if_neg one0, if_neg f, b1]; exact s2
    refine ⟨⟨⟨⟨(chs b x j).1, (chs b x j).2.1⟩, fun c hc => ?_⟩, .inl ?_⟩, tl_iff.mpr ?_⟩
    · by_cases e : c = fst j
      · subst e; rw [ch1 b x j h1, b1]; exact .inr h2'
      · rw [ch2 b x j c hc e]; exact hb.1.2 c hc
    · rcases hb.2 with q | rfl
      · exact U1.trans_lt q
      · refine lt_of_lt_of_eq (sum_lt hU eU (c := fst j) (le1 b) h1 ?_) Ua
        rw [ch1 b x j h1, fst_pair, if_neg one0, if_pos (a4 h1)]; exact zero_lt_one'
    · unfold TLt; rw [fst_pair, fst_pair, snd_pair, snd_pair]
      exact lt.imp olt_succ.mpr fun q => ⟨by rw [q.1], lexL.mpr q.2⟩
  · -- the later tuple is in one of the new boxes
    obtain ⟨c, hc, q⟩ := bad n k nk
    obtain ⟨i, i1, i2, i3⟩ := cdt_step ((h n).2.2 c hc) ((h k).2.2 c hc) (hn c hc) (hk c hc) q
    refine ⟨pair c i, (lt_succ_le _ _).mpr (pair_mono hc.le ?_), ⟨by rw [fst_pair, snd_pair]; exact ⟨⟨hc, i1⟩, ((h n).2.2 c hc).2.1 i i1⟩, by rw [fst_pair, snd_pair]; exact i2⟩, fun d hd => ?_⟩
    · exact i1.le.trans ((len_le _).trans (ent_le _ _))
    · by_cases e : d = c
      · subst e
        have := ch1 b (κ n) (pair d i) (by rwa [fst_pair])
        rw [fst_pair, snd_pair] at this
        rw [this]; exact i3
      · rw [ch2 b (κ n) (pair c i) d hd (by rwa [fst_pair])]; exact hk d hd

/-- **WO(N(ω·m)) gives the restriction theorem for m points at the level of the closed sets**, m ≥ 1. -/
theorem resC_up {m : 𝔐.N} (m0 : 0 < m) (W : WOc 𝔐 m) : ResC 𝔐 m := resC_of_good m0 (goodC W)

end LogicUnity.CrossRepo.WeakBase.Ret

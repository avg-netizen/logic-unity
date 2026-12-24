import LogicUnity.CrossRepo.RoadWeakBaseRetMrg

/-!
# WEAK BASE: canonical tuples of names with marks, and the raised parts of a name over ω·m, in every model of RCA₀

* `Cnc m κ`: a tuple κ of names over ω is canonical: in its closed set the seeds have no gap, and the marks leave out at most one number at a time. `cnc_of`: this holds if the seeds of its terms are 0, …, N − 1 and each list of marks has no gap.
* `self_leastC`: over ω a canonical tuple is the least one of its type. **`lowC_core`**: a sequence of canonical tuples in which each later one is smaller at some place refutes the restriction theorem.
* `st`: the list β raised to a list without gap that is not empty; `st_lt`: this is strictly increasing. `PM m`: the pairs (u, t), u < m, t a term over ω with such a list. `cv`: a term over ω·m as such a pair; `cv_lt`.
* `PrtC m d z`: the m parts of a name d over `PM m`; the part 0 is merged with the seeds 0, …, N − 1. `prtC_can`: they are a canonical tuple. **`prtC_lt`**: a smaller name has a smaller part.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ret
open LogicUnity.CrossRepo.WeakBase Res Rea
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Canonical tuples -/

/-- κ is canonical: its closed set has seeds without gap and marks that leave out at most one number at a time. -/
def Cnc (m κ : 𝔐.N) : Prop := Ptn Set.univ (NLt 𝔐) m κ ∧ ∀ y, Hl Set.univ (NLt 𝔐) κ y → Low (len y) y

/-- The list β has no gap: with a number it contains all smaller ones. -/
def Gl (β : 𝔐.N) : Prop := ∀ i, i < len β → ∀ e, e < ent β i → ∃ j, j < len β ∧ ent β j = e

/-- A mark of the closed set occurs in a term of a point. -/
theorem mark_own {v j z : 𝔐.N} (h : HullP v z) (hj : Mrk j z) : ∃ q, q < len v ∧ ∃ i, i < len (ent v q) ∧ ∃ k, k < len (snd (ent (ent v q) i)) ∧ ent (snd (ent (ent v q) i)) k = j := by
  rcases h with c | ⟨q, hq, k, hk, c⟩ | ⟨q, hq, i, hi, k, hk, c⟩ | ⟨q, hq, i, hi, k, hk, c⟩
  · exact absurd (hj.2.2.1.symm.trans c.2.2) zero_lt_one'.ne'
  · obtain rfl : k = 1 := c.1.symm.trans hj.1
    have t := c.2 0 zero_lt_one'
    exact ⟨q, hq, 0, (succ_le _ _).mp (by rw [zero_add]; exact (lt_succ_le _ _).mp hk), 0, by rw [← t, hj.2.2.1]; exact zero_lt_one', by rw [← t]; exact hj.2.2.2⟩
  · obtain rfl : k = 1 := c.2.2.1.symm.trans hj.2.2.1
    exact ⟨q, hq, i, hi, 0, (succ_le _ _).mp (by rw [zero_add]; exact (lt_succ_le _ _).mp hk), (c.2.2.2 0 zero_lt_one').symm.trans hj.2.2.2⟩
  · exact ⟨q, hq, i, hi, k, hk, c.uniq hj⟩

/-- A mark of a term of a point is a name of the closed set. -/
theorem mark_in {D L : Set 𝔐.N} (l : Lin D L) {y v q i k : 𝔐.N} (hy : Pat D L y) (has : Has y v) (hq : q < len v) (hi : i < len (ent v q)) (hk : k < len (snd (ent (ent v q) i))) :
    ∃ p, p < len y ∧ Mrk (ent (snd (ent (ent v q) i)) k) (ent y p) := by
  obtain ⟨p, hp, e1⟩ := has q hq
  obtain ⟨p', hp', a1, a2⟩ := occ_term l hy p hp i (e1.symm ▸ hi)
  rw [e1] at a2
  have := (occ_seed l hy p' hp' a1).1 k (a2.symm ▸ hk)
  rwa [a2] at this

/-- **A criterion for canonical tuples.** -/
theorem cnc_of {m κ N : 𝔐.N} (m0 : 0 < m) (h : Ptn Set.univ (NLt 𝔐) m κ) (bd : ∀ q, q < m → ∀ i, i < len (ent κ q) → fst (ent (ent κ q) i) ≤ N) (use : ∀ t, t < N → ∃ q, q < m ∧ ∃ i, i < len (ent κ q) ∧ fst (ent (ent κ q) i) = t + 1)
    (gl : ∀ q, q < m → ∀ i, i < len (ent κ q) → Gl (snd (ent (ent κ q) i))) : Cnc m κ := by
  have ln := nlt_lin (𝔐 := 𝔐)
  refine ⟨h, fun y hy => ?_⟩
  obtain ⟨⟨y1, y2⟩, y3⟩ := (hl_iff ln m0 h).mp hy
  refine ⟨fun p hp s _ hs t ht => ?_, fun p hp j _ hj i hi _ => .inl ?_⟩
  · obtain ⟨q, hq, i, hi, e⟩ := seed_own (y3 p hp) hs
    have sN := (succ_le _ _).mp (e ▸ bd q (h.2.1 ▸ hq) i hi)
    obtain ⟨q', hq', i', hi', e'⟩ := use t (ht.trans sN)
    exact seed_in ln y1 y2 (h.2.1.symm ▸ hq') hi' e'
  · obtain ⟨q, hq, a, ha, k, hk, e⟩ := mark_own (y3 p hp) hj
    obtain ⟨k', hk', e'⟩ := gl q (h.2.1 ▸ hq) a ha k hk i (e.symm ▸ hi)
    exact e' ▸ mark_in ln y1 y2 hq ha hk'

/-- **Over ω a canonical tuple is the least one of its type.** -/
theorem self_leastC {m κ t : 𝔐.N} (m0 : 0 < m) (h : Cnc m κ) (k : Tyc Set.univ (NLt 𝔐) κ t) : LeaT Set.univ (NLt 𝔐) m t κ := by
  obtain ⟨y, a, -, ⟨A, c⟩, g⟩ := id k
  have C : Can (fst t) y := ⟨c, c.1.len ▸ h.2 y a⟩
  exact lea_at nlt_lin m0 h.1 k (can_least A C) h.1 fun i hi => (g.2.2 i (h.1.2.1.symm ▸ hi)).2.symm

/-- **Canonical tuples, each later one smaller at some place, refute the restriction theorem.** -/
theorem lowC_core {m : 𝔐.N} (m0 : 0 < m) (R : ResC 𝔐 m) {κ : 𝔐.N → 𝔐.N} (hκ : Fn fun w : Fin 1 → 𝔐.N => κ (w 0)) (κc : ∀ n, Cnc m (κ n)) (drop : ∀ i j, i < j → ∃ u, u < m ∧ LexS (TL (NLt 𝔐)) (ent (κ j) u) (ent (κ i) u)) : False := by
  have ln := nlt_lin (𝔐 := 𝔐)
  have lt := td_lin ln
  obtain ⟨τ, η, ⟨hτ, -⟩, τs⟩ := tau_c (𝔐 := 𝔐) m0
  have ts (n : 𝔐.N) : Tyc Set.univ (NLt 𝔐) (κ n) (τ (κ n)) := ⟨_, τs _ (κc n).1⟩
  have sl (n : 𝔐.N) := self_leastC m0 (κc n) (ts n)
  have inj (i j : 𝔐.N) (q : i < j) : ¬ τ (κ j) = τ (κ i) := fun e => by
    have := leaT_uniq ln (sl j) (e ▸ sl i)
    obtain ⟨u, hu, k⟩ := drop i j q
    rw [this] at k
    exact (pw_lin lt).irr _ ((κc i).1.2.2 u hu) (lexL.mpr k)
  have hσ : Fn fun w : Fin 1 → 𝔐.N => τ (κ (w 0)) := hτ.app1 hκ
  obtain ⟨h, hhm, big, hΘ⟩ := thin hσ inj
  obtain ⟨T, T1, T2⟩ := R _ hΘ
  obtain ⟨a, ha, ρ, r1, r2⟩ := (T2 _ _ nat_wo).2 (κ (h (T + 1))) (κc _).1 ⟨_, ⟨T + 1, (lt_succ_le _ _).mpr (big _), rfl⟩, ts _⟩
  obtain ⟨x, hx, e⟩ := T1 a ha
  have xT : x < T + 1 := hx.trans_le ((succ_le _ _).mpr ((lt_succ_le _ _).mpr (ent_le _ _)))
  have low := (sl (h x)).2 ρ r1.1.1 (e ▸ r1.1.2)
  obtain ⟨u, hu, k⟩ := drop _ _ (hhm _ _ xT)
  exact abv_tr lt (κc _).1 r1.1.1 (κc _).1 low r2 u hu k

/-! ### Lists of marks without gap -/

/-- The bound for raising β: 1 for the empty list, else one more than the first number. -/
noncomputable def hb (β : 𝔐.N) : 𝔐.N := open Classical in if len β = 0 then 1 else ent β 0 + 1
theorem fn_hb : Fn fun v : Fin 1 → 𝔐.N => hb (v 0) := by classical unfold hb; rdd
theorem hb_ne (β : 𝔐.N) : hb β ≠ 0 := by
  classical
  unfold hb; split_ifs
  exacts [zero_lt_one'.ne', succ_ne_zero _]
theorem hb_lt {β : 𝔐.N} (h : β ∈ Pw Set.univ (NLt 𝔐)) : ∀ i, i < len β → ent β i < hb β := fun i hi => by
  classical
  have p : len β ≠ 0 := fun e => not_lt_zero i (e ▸ hi)
  unfold hb; rw [if_neg p]
  refine (lt_succ_le _ _).mpr ?_
  rcases (_root_.zero_le (a := i)).eq_or_lt with e | e
  exacts [e ▸ le_rfl, not_lt.mp fun q => h.2.2 i hi 0 e (nlt.mpr q)]

theorem st_ex : ∃ st : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => st (v 0)) ∧ ∀ β, Pad (hb β) β (st β) :=
  fn_ch (R := fun β y => Pad (hb β) β y) (by unfold Pad Up; rdd [fn_cnt.app2, fn_sb.app2, fn_hb.app1]) fun β => pad_ex (hb_ne β) β
/-- **The list β raised**: no gap, and not empty. -/
noncomputable def st : 𝔐.N → 𝔐.N := st_ex.choose
theorem fn_st : Fn fun v : Fin 1 → 𝔐.N => st (v 0) := st_ex.choose_spec.1
theorem st_pad (β : 𝔐.N) : Pad (hb β) β (st β) := st_ex.choose_spec.2 β
theorem st_gl (β : 𝔐.N) : Gl (st β) := fun i hi _ he => (st_pad β).use (he.trans ((st_pad β).2.2 i ((st_pad β).2.1 ▸ hi)).1.1)
theorem st_ne (β : 𝔐.N) : len (st β) ≠ 0 := by
  obtain ⟨j, hj, -⟩ := (st_pad β).use (pos_iff_ne_zero.mpr (hb_ne β))
  exact fun e => not_lt_zero j (e ▸ hj)
/-- **β ↦ st β is strictly increasing.** -/
theorem st_lt {β β' : 𝔐.N} (h : β ∈ Pw Set.univ (NLt 𝔐)) (q : LexS (NLt 𝔐) β' β) : LexS (NLt 𝔐) (st β') (st β) := by
  classical
  have le : hb β' ≤ hb β := by
    obtain ⟨k, k1, k2, k3, k4⟩ := q
    have p : 0 < len β := _root_.zero_le.trans_lt k1
    by_cases e : len β' = 0
    · unfold hb; rw [if_pos e, if_neg p.ne']
      exact (zero_add (1 : 𝔐.N)).symm.le.trans (add_le_add_left _root_.zero_le 1)
    · unfold hb; rw [if_neg e, if_neg p.ne']
      refine add_le_add_left ?_ 1
      rcases (_root_.zero_le (a := k)).eq_or_lt with rfl | c
      · rcases k4 with r | r
        exacts [absurd r.symm e, (nlt.mp r.2).le]
      · rw [k3 0 c]
  rcases le.eq_or_lt with e | e
  · exact pad_lt h (hb_lt h) (st_pad β) (e ▸ st_pad β') q
  · obtain ⟨j, hj, a⟩ := (st_pad β).use e
    exact lead_lt (st_pad β).pw (fun i hi => ((st_pad β').2.2 i ((st_pad β').2.1 ▸ hi)).1.1) ⟨j, hj, a.ge⟩

/-! ### Terms over ω·m as pairs -/

/-- The pairs (u, t), u < m, t a term over ω with a list that has no gap and is not empty. -/
def PM (m : 𝔐.N) : Set 𝔐.N := {p | p ∈ Pwr (TD (Set.univ : Set 𝔐.N)) ∧ (fst p < m ∧ (Gl (snd (snd p)) ∧ ¬ len (snd (snd p)) = 0))}
theorem pwt_lin : Lin (Pwr (TD (Set.univ : Set 𝔐.N))) (Pwl (TL (NLt 𝔐))) := pwr_lin (td_lin nlt_lin)
theorem pm_mem (m : 𝔐.N) : PM m ∈ 𝔐.sets := by
  have h := (pwt_lin (𝔐 := 𝔐)).dom
  unfold PM Gl; exact set0 (by bdd [Fn0.memF h, Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent])
theorem pm_lin (m : 𝔐.N) : Lin (PM m) (Pwl (TL (NLt 𝔐))) := pwt_lin.sub (pm_mem m) fun _ h => h.1

/-- The term t over ω·m as a pair: the seed ω·u + s goes to the place u, there it is the seed s. -/
noncomputable def cv (t : 𝔐.N) : 𝔐.N := open Classical in if fst t = 0 then pair 0 (pair 0 (st (snd t))) else pair (fst (sb (fst t) 1)) (pair (snd (sb (fst t) 1) + 1) (st (snd t)))
theorem fn_cv : Fn fun v : Fin 1 → 𝔐.N => cv (v 0) := by classical unfold cv; rdd [fn_st.app1, fn_sb.app2]
theorem cv_zero {t : 𝔐.N} (h : fst t = 0) : cv t = pair 0 (pair 0 (st (snd t))) := by unfold cv; rw [if_pos h]
theorem cv_succ {t s : 𝔐.N} (h : fst t = s + 1) : cv t = pair (fst s) (pair (snd s + 1) (st (snd t))) := by
  have e : sb (fst t) 1 = s := sb_of (h.trans (add_comm _ _))
  unfold cv; rw [if_neg (h ▸ succ_ne_zero s), e]

theorem cv_mem {m t : 𝔐.N} (m0 : 0 < m) (h : t ∈ TD (EM 𝔐 m)) : cv t ∈ PM m := by
  have key {u c : 𝔐.N} (hu : u < m) : pair u (pair c (st (snd t))) ∈ PM m := by
    refine ⟨⟨by rw [fst_pair, snd_pair], trivial, ?_⟩, by rwa [fst_pair], ?_⟩
    · rw [snd_pair]
      refine ⟨by rw [fst_pair, snd_pair], ?_, by rw [snd_pair]; exact (st_pad _).pw⟩
      rw [fst_pair]
      rcases zero_or_succ c with e | ⟨x, e⟩
      exacts [.inl e, .inr ⟨x, e ▸ lt_succ_self x, e, trivial⟩]
    · rw [snd_pair, snd_pair]; exact ⟨st_gl _, st_ne _⟩
  rcases h.2.1 with e | ⟨s, -, e, hs⟩
  · rw [cv_zero e]; exact key m0
  · rw [cv_succ e]; exact key hs.2

/-- **`cv` is strictly increasing.** -/
theorem cv_lt {m t t' : 𝔐.N} (h : t ∈ TD (EM 𝔐 m)) (h' : t' ∈ TD (EM 𝔐 m)) (q : Less (TL (L2 𝔐)) t t') : Less (Pwl (TL (NLt 𝔐))) (cv t) (cv t') := by
  have lk {a b c d : 𝔐.N} : Less (TL (NLt 𝔐)) (pair a b) (pair c d) ↔ a < c ∨ a = c ∧ LexS (NLt 𝔐) b d := tl_iff.trans (by unfold TLt; rw [fst_pair, fst_pair, snd_pair, snd_pair]; exact or_congr olt_nat (and_congr_right fun _ => lexL))
  have two (e : fst t = fst t') (r : Less (LexL (NLt 𝔐)) (snd t) (snd t')) (u c : 𝔐.N) : Less (Pwl (TL (NLt 𝔐))) (pair u (pair c (st (snd t)))) (pair u (pair c (st (snd t')))) :=
    pwl_pair.mpr (.inr ⟨rfl, lk.mpr (.inr ⟨rfl, st_lt h'.2.2 (lexL.mp r)⟩)⟩)
  rcases h.2.1 with e | ⟨s, -, e, hs⟩ <;> rcases h'.2.1 with e' | ⟨s', -, e', hs'⟩
  · rw [cv_zero e, cv_zero e']
    rcases tl_iff.mp q with q | q
    · rw [e'] at q; exact absurd q (olt_zero _)
    · exact two q.1 q.2 _ _
  · rw [cv_zero e, cv_succ e']
    refine pwl_pair.mpr ?_
    rcases (_root_.zero_le (a := fst s')).eq_or_lt with c | c
    exacts [.inr ⟨c, lk.mpr (.inl (pos_iff_ne_zero.mpr (succ_ne_zero _)))⟩, .inl c]
  · rcases tl_iff.mp q with q | q
    · rw [e'] at q; exact absurd q (olt_zero _)
    · exact absurd (e.symm.trans (q.1.trans e')) (succ_ne_zero _)
  · rw [cv_succ e, cv_succ e']
    rcases tl_iff.mp q with q | q
    · rw [e, e'] at q
      refine pwl_pair.mpr ((l2.mp (olt_succ.mp q)).imp id fun q => ⟨q.1, lk.mpr (.inl (add_lt_add_left q.2 1))⟩)
    · obtain rfl : s = s' := succ_inj _ _ (e.symm.trans (q.1.trans e'))
      exact two q.1 q.2 _ _

/-! ### The seeds 0, …, N − 1 -/

/-- The seeds N − 1, …, 0 as terms without marks. -/
def Sds (N y : 𝔐.N) : Prop := (IsSeq y ∧ len y = N) ∧ ∀ j, j < N → ent y j = pair (sb N j) 0
theorem sds_ex (N : 𝔐.N) : ∃ y, Sds N y := by
  obtain ⟨h1, h2, h3⟩ := mkS_spec (g := fun j => pair (sb N j) 0) (by rdd [fn_sb.app2]) N
  exact ⟨_, ⟨h1, h2⟩, h3⟩
theorem Sds.pw {N y : 𝔐.N} (h : Sds N y) : y ∈ NmD Set.univ (NLt 𝔐) := by
  refine ⟨h.1.1, fun j hj => ?_, fun i hi j hj q => ?_⟩
  · rw [h.2 j (h.1.2 ▸ hj)]
    refine ⟨by rw [fst_pair, snd_pair], ?_, by rw [snd_pair]; exact pw_nil⟩
    rw [fst_pair]
    rcases zero_or_succ (sb N j) with e | ⟨x, e⟩
    exacts [.inl e, .inr ⟨x, e ▸ lt_succ_self x, e, trivial⟩]
  · have hi := h.1.2 ▸ hi
    rw [h.2 i hi, h.2 j (hj.trans hi)] at q
    rcases tl_iff.mp q with q | q
    · rw [fst_pair, fst_pair, olt_nat] at q; exact RCA0.irrefl _ (q.trans (sb_anti hj hi.le))
    · rw [fst_pair, fst_pair] at q; exact absurd q.1 (sb_anti hj hi.le).ne'
theorem Sds.use {N y t : 𝔐.N} (h : Sds N y) (ht : t < N) : ∃ j, j < len y ∧ fst (ent y j) = t + 1 := by
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp ((succ_le _ _).mpr ht)
  have dN : d < N := by rw [hd, add_right_comm]; exact (lt_succ_le _ _).mpr le_add_self
  exact ⟨d, h.1.2.symm ▸ dN, by rw [h.2 d dN, fst_pair]; exact sb_of (hd.trans (add_comm _ _))⟩
theorem Sds.le {N y j : 𝔐.N} (h : Sds N y) (hj : j < len y) : fst (ent y j) ≤ N := by
  have hj := h.1.2 ▸ hj
  rw [h.2 j hj, fst_pair, ← sb_add hj.le]; exact le_add_self.trans_eq (by rw [sb_left])

/-! ### The parts, with the part 0 raised -/

/-- All seeds are below N, and N is 0 or it is the next number after a seed of a part u > 0 or after the first seed of the part 0. -/
def Bdc (d N : 𝔐.N) : Prop := (∀ i, i < len d → fst (snd (ent d i)) ≤ N) ∧ (N = 0 ∨ ∃ i, i < len d ∧ (fst (snd (ent d i)) = N ∧ (¬ fst (ent d i) = 0 ∨ ∀ j, j < i → ¬ fst (ent d j) = 0)))

/-- In the part 0 the seeds do not increase. -/
theorem part_anti {d i j : 𝔐.N} (hd : d ∈ Pw (Pwr (TD Set.univ)) (Pwl (TL (NLt 𝔐)))) (hi : i < len d) (h : j ≤ i) (e : fst (ent d j) = fst (ent d i)) : fst (snd (ent d i)) ≤ fst (snd (ent d j)) := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact not_lt.mp fun q => hd.2.2 i hi j h (pwl.mpr (.inr ⟨e, tl_iff.mpr (.inl (olt_nat.mpr q))⟩))

theorem bdc_ex {d : 𝔐.N} (hd : d ∈ Pw (Pwr (TD Set.univ)) (Pwl (TL (NLt 𝔐)))) : ∃ N, Bdc d N := by
  obtain ⟨N, N1, N2⟩ := sig_least (P := fun N => ∀ i, i < len d → fst (snd (ent d i)) ≤ N) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd])) (a := d) fun i _ => (fst_le _).trans ((snd_le _).trans (ent_le _ _))
  refine ⟨N, N1, ?_⟩
  rcases zero_or_succ N with e | ⟨K, rfl⟩
  · exact .inl e
  obtain ⟨i, hi, e⟩ : ∃ i, i < len d ∧ fst (snd (ent d i)) = K + 1 := by
    by_contra c
    refine N2 K (lt_succ_self K) fun i hi => ?_
    rcases (N1 i hi).eq_or_lt with q | q
    exacts [absurd ⟨i, hi, q⟩ c, (lt_succ_le _ _).mp q]
  right
  by_cases f : fst (ent d i) = 0
  · obtain ⟨j, ⟨j1, j2⟩, j3⟩ := sig_least (P := fun j => j ≤ i ∧ fst (ent d j) = 0) (Sig0.sig1 (by bdd [Fn0.ent, Fn0.fst])) ⟨le_rfl, f⟩
    have hj := j1.trans_lt hi
    exact ⟨j, hj, le_antisymm (N1 j hj) (e ▸ part_anti hd hi j1 (j2.trans f.symm)), .inr fun k hk q => j3 k hk ⟨hk.le.trans j1, q⟩⟩
  · exact ⟨i, hi, e, .inl f⟩

/-- If the first difference lies in the part 0, the bound does not increase. -/
theorem bdc_le {d d' N N' k : 𝔐.N} (hd' : d' ∈ Pw (Pwr (TD Set.univ)) (Pwl (TL (NLt 𝔐)))) (h : Bdc d N) (h' : Bdc d' N') (k1 : k < len d) (k3 : ∀ i, i < k → ent d' i = ent d i)
    (k4 : k = len d' ∨ k < len d' ∧ Less (Pwl (TL (NLt 𝔐))) (ent d' k) (ent d k)) (z : fst (ent d k) = 0) : N' ≤ N := by
  rcases h'.2 with e | ⟨i, hi, e, f⟩
  · rw [e]; exact _root_.zero_le
  rw [← e]
  rcases lt_or_ge i k with c | c
  · rw [k3 i c]; exact h.1 i (c.trans k1)
  · have kl := c.trans_lt hi
    have lt := (k4.resolve_left kl.ne).2
    have z' : fst (ent d' k) = 0 := by
      rcases pwl.mp lt with q | q
      · rw [z] at q; exact absurd q (not_lt_zero _)
      · exact q.1.trans z
    have zi : fst (ent d' i) = 0 := le_antisymm (z' ▸ pfst_anti hd' hi c) _root_.zero_le
    have ki : i = k := le_antisymm (not_lt.mp fun q => (f.resolve_left fun g => g zi) k q z') c
    subst ki
    refine le_trans ?_ (h.1 i k1)
    rcases pwl.mp lt with q | q
    · rw [z] at q; exact absurd q (not_lt_zero _)
    · rcases tl_iff.mp q.2 with q | q
      exacts [(olt_nat.mp q).le, q.1.le]

/-- z = ((N, (y, (x, I))), s): the entries of s are the parts of d; only the part y with number 0 is merged with the seeds x below N. -/
def PrtC (m d z : 𝔐.N) : Prop := ((IsSeq (snd z) ∧ len (snd z) = m) ∧ Bdc d (fst (fst z))) ∧ ((Rea.Blk d 0 (fst (snd (fst z))) ∧ ∀ u, u < m → 0 < u → Rea.Blk d u (ent (snd z) u)) ∧
  (Sds (fst (fst z)) (fst (snd (snd (fst z)))) ∧ Mrg (TL (NLt 𝔐)) (fst (snd (fst z))) (fst (snd (snd (fst z)))) (ent (snd z) 0) (snd (snd (snd (fst z))))))
theorem prtC_sig (m : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => PrtC m (v 0) (v 1) := by
  have h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Less (TL (NLt 𝔐)) (v 0) (v 1) := Fn0.less (td_lin nlt_lin).graph (.var 0) (.var 1)
  unfold PrtC Bdc Sds Mrg Tk; rdd [blk_sig.ap3, fn_sb.app2, h.ap2]

section
variable {m d : 𝔐.N} (m0 : 0 < m) (hd : d ∈ Pw (PM m) (Pwl (TL (NLt 𝔐))))
include m0 hd
theorem pm_pw : d ∈ Pw (Pwr (TD Set.univ)) (Pwl (TL (NLt 𝔐))) := ⟨hd.1, fun i hi => (hd.2.1 i hi).1, hd.2.2⟩

theorem prtC_ex : ∃ z, PrtC m d z := by
  have hd' := pm_pw m0 hd
  obtain ⟨N, hN⟩ := bdc_ex hd'
  obtain ⟨y, hy⟩ := blg_ex hd' 0
  obtain ⟨x, hx⟩ := sds_ex N
  obtain ⟨p, I, hp⟩ := mrg_ex (td_lin nlt_lin) y x
  obtain ⟨s, h1, h2, h3⟩ := exists_seq (R := fun u x => (u = 0 ∧ x = p) ∨ (0 < u ∧ Rea.Blk d u x)) (by rdd [blk_sig.ap3]) m fun u _ => by
    rcases (_root_.zero_le (a := u)).eq_or_lt with q | q
    · exact ⟨p, .inl ⟨q.symm, rfl⟩⟩
    · obtain ⟨x, h⟩ := blg_ex hd' u; exact ⟨x, .inr ⟨q, h⟩⟩
  refine ⟨pair (pair N (pair y (pair x I))) s, ?_⟩
  unfold PrtC; simp only [fst_pair, snd_pair]
  refine ⟨⟨⟨h1, h2⟩, hN⟩, ⟨hy, fun u hu q => ((h3 u hu).resolve_left fun h => q.ne' h.1).2⟩, hx, ?_⟩
  rw [((h3 0 m0).resolve_right fun h => RCA0.irrefl _ h.1).2]; exact hp

/-- An entry of a part. -/
theorem blk_ent {N u y i : 𝔐.N} (b : Bdc d N) (h : Rea.Blk d u y) (hi : i < len y) : fst (ent y i) ≤ N ∧ (Gl (snd (ent y i)) ∧ ¬ len (snd (ent y i)) = 0) := by
  obtain ⟨k, hk, e⟩ := Blg.src h hi
  have a := b.1 k hk
  have c := (hd.2.1 k hk).2.2
  rw [e, snd_pair] at a c
  exact ⟨a, c⟩

/-- **The parts are a canonical tuple.** -/
theorem prtC_can {z : 𝔐.N} (h : PrtC m d z) : Cnc m (snd z) := by
  have hd' := pm_pw m0 hd
  have lT := td_lin (nlt_lin (𝔐 := 𝔐))
  obtain ⟨⟨⟨h1, h2⟩, b⟩, ⟨h3, h4⟩, h5, h6⟩ := h
  have en {u i : 𝔐.N} (hu : u < m) (hi : i < len (ent (snd z) u)) : fst (ent (ent (snd z) u) i) ≤ fst (fst z) ∧ Gl (snd (ent (ent (snd z) u) i)) := by
    rcases (_root_.zero_le (a := u)).eq_or_lt with rfl | q
    · rcases h6.src lT hi with ⟨j, hj, e⟩ | ⟨j, hj, e⟩ <;> rw [e]
      · have := blk_ent m0 hd b h3 hj; exact ⟨this.1, this.2.1⟩
      · refine ⟨h5.le hj, ?_⟩
        rw [h5.2 j (h5.1.2 ▸ hj), snd_pair]
        exact fun i hi => absurd (len_zero (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)
    · have := blk_ent m0 hd b (h4 u hu q) hi; exact ⟨this.1, this.2.1⟩
  refine cnc_of (N := fst (fst z)) m0 ⟨h1, h2, fun u hu => ?_⟩ (fun q hq i hi => (en hq hi).1) (fun t ht => ?_) fun q hq i hi => (en hq hi).2
  · rcases (_root_.zero_le (a := u)).eq_or_lt with rfl | q
    · exact h6.pw lT (Blg.pw hd' h3) h5.pw
    · exact Blg.pw hd' (h4 u hu q)
  · obtain ⟨j, hj, e⟩ := h5.use ht
    obtain ⟨p, hp, e'⟩ := h6.snd_in lT hj
    exact ⟨0, m0, p, hp, by rw [e', e]⟩

/-- **A smaller name has a smaller part.** -/
theorem prtC_lt {d' z z' : 𝔐.N} (hd' : d' ∈ Pw (PM m) (Pwl (TL (NLt 𝔐)))) (h : PrtC m d z) (h' : PrtC m d' z') (q : LexS (Pwl (TL (NLt 𝔐))) d' d) : ∃ u, u < m ∧ LexS (TL (NLt 𝔐)) (ent (snd z') u) (ent (snd z) u) := by
  have p := pm_pw m0 hd; have p' := pm_pw m0 hd'
  have lT := td_lin (nlt_lin (𝔐 := 𝔐))
  obtain ⟨k, k1, k2, k3, k4⟩ := q
  have B := blg_at p k1 k2 k3 k4
  obtain ⟨⟨-, b⟩, ⟨h3, h4⟩, h5, h6⟩ := h; obtain ⟨⟨-, b'⟩, ⟨h3', h4'⟩, h5', h6'⟩ := h'
  have um := (hd.2.1 k k1).2.1
  refine ⟨_, um, ?_⟩
  rcases (_root_.zero_le (a := fst (ent d k))).eq_or_lt with z0 | z0
  · rw [← z0] at B ⊢
    have lt := B _ _ h3 h3'
    rcases (bdc_le p' b b' k1 k3 k4 z0.symm).eq_or_lt with e | e
    · -- the same seeds
      have ex : fst (snd (snd (fst z'))) = fst (snd (snd (fst z))) := seq_ext h5'.1.1 h5.1.1 (h5'.1.2.trans (e.trans h5.1.2.symm)) fun i hi => by
        have hi := h5'.1.2 ▸ hi
        rw [h5'.2 i hi, h5.2 i (e ▸ hi), e]
      rw [ex] at h6'
      refine mrg_lt lT (Blg.pw p h3) (Blg.pw p' h3') h5.pw (fun i hi j hj r => ?_) h6 h6' lt
      have := (blk_ent m0 hd b h3 hi).2.2
      rw [r, h5.2 j (h5.1.2 ▸ hj), snd_pair, len_zero] at this
      exact this rfl
    · -- the seed N - 1 occurs only in the larger name
      obtain ⟨j, hj, a⟩ := h5.use e
      obtain ⟨r, hr, a'⟩ := h6.snd_in lT hj
      have big : fst (fst z') < fst (ent (ent (snd z) 0) 0) := by
        refine lt_of_lt_of_le ?_ (tfst_anti (h6.pw lT (Blg.pw p h3) h5.pw) hr _root_.zero_le)
        rw [a', a]; exact lt_succ_self _
      refine ⟨0, _root_.zero_le.trans_lt hr, _root_.zero_le, fun i hi => absurd hi (not_lt_zero i), ?_⟩
      rcases (_root_.zero_le (a := len (ent (snd z') 0))).eq_or_lt with c | c
      · exact .inl c
      · refine .inr ⟨c, tl_iff.mpr (.inl (olt_nat.mpr (lt_of_le_of_lt ?_ big)))⟩
        rcases h6'.src lT c with ⟨i, hi, e'⟩ | ⟨i, hi, e'⟩ <;> rw [e']
        exacts [(blk_ent m0 hd' b' h3' hi).1, h5'.le hi]
  · exact B _ _ (h4 _ um z0) (h4' _ um z0)
end

end LogicUnity.CrossRepo.WeakBase.Ret

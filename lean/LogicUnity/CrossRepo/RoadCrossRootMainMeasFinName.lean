import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinMul

/-!
# Names in the iterates of order, addition and multiplication

`evx s N`: for a list N of names of `plus`, the ordinal Σ ω^(ev s L) over the L in N. So an exponent is a value of a name for order and addition.
* `uniform`: a function of the structure `times` is, at all increasing tuples of ε-numbers, given by one N.
* `times_named`: every point of an iterate of `times` is Σ ω^(ev s L) over some N, for almost all samples s. `times_point`: each N occurs.
* `gen_eq`: ω^(term s (i, l)) = s(i)^(ω^val l). So the points are the finite sums of finite products of the generators κ_i^(ω^g) and ω^(ω^g), g < ω^ω
  (`mono_mem`).
* `evx_lt_iff`: the order of two values is the same for all increasing tuples of ε-numbers.
-/

namespace LogicUnity.CrossRepo.MainMeasFin
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (sn sn_comp Measured Decided club AE ae_univ)
open LogicUnity.CrossRepo.MainMeasSum (opow_lt sn_last sn_cast sn_init plus ex ev term Tm ex_append Fine ae_fine mul_lt lex_eq)
open LogicUnity.CrossRepo.MainMeasCalc (val val_dl exists_val Nm ren)
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false

universe u v

/-! ### Blocks -/

theorem fix_prin {x : Ordinal.{u}} (e : ω ^ x = x) : IsPrincipal (· + ·) x := by
  have := isPrincipal_add_omega0_opow x
  rwa [e] at this

theorem sim_fix {k : ℕ} {x x' : Ordinal.{u}} (e : ω ^ x = x) (e' : ω ^ x' = x') : Sim (k : Ordinal.{u}) x x' := by
  have big {x : Ordinal.{u}} (e : ω ^ x = x) : ∃ p, p ≠ 0 ∧ x = ω ^ (k : Ordinal.{u}) * p := by
    obtain ⟨ρ, f⟩ := exists_add_of_le ((natCast_lt_omega0 k).le.trans (fix_big e))
    exact ⟨ω ^ ρ, (w_pos ρ).ne', by rw [← opow_add, ← f, e]⟩
  obtain ⟨p, p0, a⟩ := big e
  obtain ⟨p', p0', a'⟩ := big e'
  exact ⟨p, p', 0, w_pos _, by rw [add_zero, ← a], by rw [add_zero, ← a'], by simp only [p0, p0']⟩

/-- **Blocks**: finitely many points b + g behind bases b that are 0 or ε-numbers. The gaps are similar if they are similar in each block. -/
theorem near_blocks {k : ℕ} {B : Type} {b b' : B → Ordinal.{u}}
    (H1 : ∀ o o', o = o' ∨ (b o < b o' ∧ b' o < b' o') ∨ (b o' < b o ∧ b' o' < b' o))
    (H2 : ∀ o, (b o = 0 ∧ b' o = 0) ∨ (ω ^ b o = b o ∧ ω ^ b' o = b' o)) {G : Set P2.{u}} (g0 : ((0, 0) : P2.{u}) ∈ G)
    (HG : ∀ q ∈ G, ∀ q' ∈ G, q.1 ≤ q'.1 → ∃ d d', q'.1 = q.1 + d ∧ q'.2 = q.2 + d' ∧ Sim (k : Ordinal.{u}) d d')
    {Z : List P2.{u}} (z0 : ((0, 0) : P2.{u}) ∈ Z)
    (HZ : ∀ z ∈ Z, ∃ o, ∃ q ∈ G, z = (b o + q.1, b' o + q.2) ∧ ∀ o', b o < b o' → b o + q.1 < b o' ∧ b' o + q.2 < b' o') :
    Near (k : Ordinal.{u}) Z := by
  refine ⟨z0, fun y hy z hz c => ?_⟩
  obtain ⟨o, q, hq, rfl, by'⟩ := HZ y hy
  obtain ⟨o', q', hq', rfl, bz⟩ := HZ z hz
  simp only at c ⊢
  rcases H1 o o' with rfl | ⟨l, l'⟩ | ⟨l, -⟩
  · obtain ⟨d, d', e, e', s⟩ := HG q hq q' hq' ((add_le_add_iff_left _).mp c)
    exact ⟨d, d', by rw [e, add_assoc], by rw [e', add_assoc], s⟩
  · obtain ⟨d, d', e, e', s⟩ := HG _ g0 q' hq' zero_le
    simp only [zero_add] at e e'
    obtain ⟨e1, e2⟩ := (H2 o').resolve_left fun x => by rw [x.1] at l; exact not_lt_zero l
    obtain ⟨m, m'⟩ := by' o' l
    refine ⟨b o' + q'.1, b' o' + q'.2, ?_, ?_, (sim_fix e1 e2).add (by rw [e, e']; exact s)⟩
    · rw [← add_assoc, (fix_prin e1).add_eq_right_of_le m le_rfl]
    · rw [← add_assoc, (fix_prin e2).add_eq_right_of_le m' le_rfl]
  · exact absurd c (not_le.mpr ((bz o l).1.trans_le le_self_add))

/-! ### Values at tuples of ε-numbers -/

variable {θ : Cardinal.{u}} {n : ℕ} {I : Type v}

/-- An increasing tuple of ε-numbers. -/
def Gs (s : Fin n → Pt θ) : Prop := StrictMono s ∧ ∀ i, ω ^ (s i : Ordinal.{u}) = s i

/-- **The value of a name**: Σ ω^(ev s L). -/
noncomputable def evx (s : I → Pt θ) (N : List (Tm I)) : Ordinal.{u} := (N.map fun L => ω ^ ev s L).sum

theorem term_ex {s : I → Pt θ} {t : Nm I} (H : ∀ i, t.1 = some i → ω ^ (s i : Ordinal.{u}) = s i) : term s t = ω ^ ex s t := by
  obtain ⟨_ | i, l⟩ := t
  · rfl
  · change (s i : Ordinal.{u}) * _ = ω ^ ((s i : Ordinal.{u}) + val l)
    rw [opow_add, H i rfl]

theorem ev_ex {s : I → Pt θ} : ∀ {L : Tm I}, (∀ t ∈ L, ∀ i, t.1 = some i → ω ^ (s i : Ordinal.{u}) = s i) → ev s L = (L.map fun t => ω ^ ex s t).sum
  | [], _ => rfl
  | t :: L, H => by
    rw [ev, List.map_cons, List.sum_cons, ← ev_ex fun t ht => H t (List.mem_cons_of_mem _ ht), ← term_ex (H t List.mem_cons_self)]

/-- The base of a block. -/
noncomputable def bs (s : Fin n → Pt θ) (o : Option (Fin n)) : Ordinal.{u} := ex s (o, [])

theorem bs_none (s : Fin n → Pt θ) : bs s none = 0 := rfl
theorem bs_some (s : Fin n → Pt θ) (i : Fin n) : bs s (some i) = s i := add_zero _

theorem Gs.pos {s : Fin n → Pt θ} (g : Gs s) (i : Fin n) : (0 : Ordinal.{u}) < s i := omega0_pos.trans_le (fix_big (g.2 i))

theorem Gs.sep {s s' : Fin n → Pt θ} (g : Gs s) (g' : Gs s') (o o' : Option (Fin n)) :
    o = o' ∨ (bs s o < bs s o' ∧ bs s' o < bs s' o') ∨ (bs s o' < bs s o ∧ bs s' o' < bs s' o) := by
  rcases o with _ | i <;> rcases o' with _ | j
  · exact .inl rfl
  · rw [bs_none, bs_none, bs_some, bs_some]; exact .inr (.inl ⟨g.pos j, g'.pos j⟩)
  · rw [bs_none, bs_none, bs_some, bs_some]; exact .inr (.inr ⟨g.pos i, g'.pos i⟩)
  · rw [bs_some, bs_some, bs_some, bs_some]
    rcases lt_trichotomy i j with l | rfl | l
    · exact .inr (.inl ⟨Subtype.coe_lt_coe.mpr (g.1 l), Subtype.coe_lt_coe.mpr (g'.1 l)⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨Subtype.coe_lt_coe.mpr (g.1 l), Subtype.coe_lt_coe.mpr (g'.1 l)⟩)

theorem Gs.fix {s s' : Fin n → Pt θ} (g : Gs s) (g' : Gs s') (o : Option (Fin n)) :
    (bs s o = 0 ∧ bs s' o = 0) ∨ (ω ^ bs s o = bs s o ∧ ω ^ bs s' o = bs s' o) := by
  rcases o with _ | i
  · exact .inl ⟨rfl, rfl⟩
  · rw [bs_some, bs_some]; exact .inr ⟨g.2 i, g'.2 i⟩

theorem Gs.fix' {s : Fin n → Pt θ} (g : Gs s) {o o' : Option (Fin n)} (l : bs s o < bs s o') : ω ^ bs s o' = bs s o' :=
  ((g.fix g o').resolve_left fun x => by rw [x.1] at l; exact not_lt_zero l).1

theorem bs_lt (h : ℵ₀ < θ) (s : Fin n → Pt θ) (o : Option (Fin n)) : bs s o < θ.ord := by
  rcases o with _ | i
  · exact (isSuccLimit_ord h.le).bot_lt
  · rw [bs_some]; exact (s i).2

theorem val_fix {x : Ordinal.{u}} (e : ω ^ x = x) (l : List ℕ) : val l < x :=
  (val_dl l).trans_le ((opow_le_opow_right omega0_pos (fix_big e)).trans e.le)

theorem val_ord (h : ℵ₀ < θ) (l : List ℕ) : val.{u} l < θ.ord :=
  (val_dl l).trans (opow_lt h (MainMeasSum.omega_lt h))

/-- Relations given by names. -/
theorem Su.names {T : Type v} {e e' : T → Ordinal.{u}} {E : Set P2.{u}} (H : ∀ q ∈ E, ∃ t, q = (e t, e' t)) {p : P2.{u}} (hp : p ∈ Su E) :
    ∃ L : List T, p = ((L.map fun t => ω ^ e t).sum, (L.map fun t => ω ^ e' t).sum) := by
  obtain ⟨l, hl, rfl⟩ := hp
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨t, rfl⟩ := H a (hl a List.mem_cons_self)
    obtain ⟨L, hL⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have e1 := congrArg Prod.fst hL
    have e2 := congrArg Prod.snd hL
    simp only at e1 e2
    exact ⟨t :: L, by rw [sm_cons, sm_cons, e1, e2]; simp only [List.map_cons, List.sum_cons]⟩

theorem Su.of_names {T : Type v} {e e' : T → Ordinal.{u}} {E : Set P2.{u}} : ∀ {L : List T}, (∀ t ∈ L, ((e t, e' t) : P2.{u}) ∈ E) →
    (((L.map fun t => ω ^ e t).sum, (L.map fun t => ω ^ e' t).sum) : P2.{u}) ∈ Su E
  | [], _ => Su.zero
  | t :: L, H => by
    simp only [List.map_cons, List.sum_cons]
    exact Su.add (Su.pow (H t List.mem_cons_self)) (Su.of_names fun t ht => H t (List.mem_cons_of_mem _ ht))

/-- g = ω^k·p + r is moved to ω^k·(p·2) + r. -/
noncomputable def mv (k : ℕ) (g : Ordinal.{u}) : Ordinal.{u} := ω ^ (k : Ordinal.{u}) * (g / ω ^ (k : Ordinal.{u}) * 2) + g % ω ^ (k : Ordinal.{u})

theorem mv_lt (k : ℕ) {g c : Ordinal.{u}} (hc : IsPrincipal (· + ·) c) (l : g < c) : mv k g < c := by
  have a : ω ^ (k : Ordinal.{u}) * (g / ω ^ (k : Ordinal.{u})) < c := (Ordinal.mul_div_le _ _).trans_lt l
  have e : ω ^ (k : Ordinal.{u}) * (g / ω ^ (k : Ordinal.{u}) * 2) =
      ω ^ (k : Ordinal.{u}) * (g / ω ^ (k : Ordinal.{u})) + ω ^ (k : Ordinal.{u}) * (g / ω ^ (k : Ordinal.{u})) := by
    rw [← one_add_one_eq_two, mul_add, mul_one, mul_add]
  rw [mv, e]
  exact hc (hc a a) ((Ordinal.mod_le _ _).trans_lt l)

theorem mv_zero (k : ℕ) : mv k (0 : Ordinal.{u}) = 0 := by simp [mv]

theorem mv_gap (k : ℕ) {g g' : Ordinal.{u}} (l : g ≤ g') : ∃ d d', g' = g + d ∧ mv k g' = mv k g + d' ∧ Sim (k : Ordinal.{u}) d d' := by
  have p0 := (w_pos (k : Ordinal.{u})).ne'
  have e := Ordinal.div_add_mod g (ω ^ (k : Ordinal.{u}))
  have e' := Ordinal.div_add_mod g' (ω ^ (k : Ordinal.{u}))
  have hr := Ordinal.mod_lt g p0
  have hr' := Ordinal.mod_lt g' p0
  unfold mv
  generalize g / ω ^ (k : Ordinal.{u}) = p at *
  generalize g' / ω ^ (k : Ordinal.{u}) = p' at *
  generalize g % ω ^ (k : Ordinal.{u}) = r at *
  generalize g' % ω ^ (k : Ordinal.{u}) = r' at *
  subst e; subst e'
  have ab (p : Ordinal.{u}) {c : Ordinal.{u}} (hc : c ≠ 0) : ω ^ (k : Ordinal.{u}) * p + r + (ω ^ (k : Ordinal.{u}) * c + r') = ω ^ (k : Ordinal.{u}) * (p + c) + r' := by
    rw [add_assoc, ← add_assoc r, (isPrincipal_add_omega0_opow (k : Ordinal.{u})).add_eq_right_of_le hr (Ordinal.le_mul_left _ (pos_iff_ne_zero.mpr hc)),
      ← add_assoc, mul_add]
  rcases lt_trichotomy p p' with c | rfl | c
  · have two : p * 2 < p' * 2 := by
      rw [← one_add_one_eq_two, mul_add, mul_add, mul_one, mul_one]
      exact ((add_lt_add_iff_left p).mpr c).trans_le (add_le_add_left c.le _)
    obtain ⟨d, rfl⟩ := exists_add_of_le c.le
    obtain ⟨d', e⟩ := exists_add_of_le two.le
    have h1 : d ≠ 0 := by rintro rfl; rw [add_zero] at c; exact lt_irrefl _ c
    have h2 : d' ≠ 0 := by rintro rfl; rw [add_zero] at e; exact two.ne' e
    exact ⟨_, _, (ab p h1).symm, by rw [e, ab _ h2], d, d', r', hr', rfl, rfl, by simp only [h1, h2]⟩
  · obtain ⟨d, rfl⟩ := exists_add_of_le ((add_le_add_iff_left _).mp l)
    exact ⟨d, d, (add_assoc _ _ _).symm, (add_assoc _ _ _).symm, Sim.refl _ _⟩
  · exact absurd l (not_le.mpr ((MainMeasSum.lex_lt hr' hr).mpr (.inl c)))

theorem mv_fix {k : ℕ} {g : Ordinal.{u}} (e : g = mv k g) : g < ω ^ (k : Ordinal.{u}) := by
  have p0 := (w_pos (k : Ordinal.{u})).ne'
  conv_lhs at e => rw [← Ordinal.div_add_mod g (ω ^ (k : Ordinal.{u}))]
  have hr := Ordinal.mod_lt g p0
  have := ((lex_eq hr hr).mp e).1
  rw [← one_add_one_eq_two, mul_add, mul_one] at this
  have z : g / ω ^ (k : Ordinal.{u}) = 0 := (add_left_cancel ((add_zero _).trans this)).symm
  rw [← Ordinal.div_add_mod g (ω ^ (k : Ordinal.{u})), z, mul_zero, zero_add]
  exact hr

theorem exists_block (s : Fin n → Pt θ) (a : Ordinal.{u}) : ∃ o, bs s o ≤ a ∧ ∀ o', bs s o < bs s o' → a < bs s o' := by
  classical
  obtain ⟨o, ho, H⟩ := Finset.exists_max_image (Finset.univ.filter fun o => bs s o ≤ a) (bs s) ⟨none, by simp [bs_none]⟩
  refine ⟨o, (Finset.mem_filter.mp ho).2, fun o' l => ?_⟩
  by_contra c
  exact absurd (H o' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp c⟩)) (not_le.mpr l)

/-- **A point that is determined over an increasing tuple of ε-numbers has a name.** -/
theorem isolated (h : ℵ₀ < θ) {k : ℕ} {s : Fin n → Pt θ} (g : Gs s) (y : Pt θ) (H : ∀ y', Eqv k (sn s y) (sn s y') → y' = y) :
    ∃ N, (y : Ordinal.{u}) = evx s N := by
  obtain ⟨A, a1, a2⟩ := parts2 (y : Ordinal.{u})
  choose o o1 o2 using exists_block s
  let φ (a : Ordinal.{u}) : Ordinal.{u} := bs s (o a) + mv k (a - bs s (o a))
  have dec (a : Ordinal.{u}) : bs s (o a) + (a - bs s (o a)) = a := Ordinal.add_sub_cancel_of_le (o1 a)
  let Z : List P2.{u} := (0, 0) :: ((List.finRange n).map (fun i => ((s i : Ordinal.{u}), (s i : Ordinal.{u}))) ++ A.map fun a => (a, φ a))
  have HZ : ∀ z ∈ Z, z.1 < θ.ord ∧ ∃ o, ∃ q ∈ {q : P2.{u} | q.2 = mv k q.1}, z = (bs s o + q.1, bs s o + q.2) ∧
      ∀ o', bs s o < bs s o' → bs s o + q.1 < bs s o' ∧ bs s o + q.2 < bs s o' := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨(isSuccLimit_ord h.le).bot_lt, none, (0, 0), (mv_zero k).symm, by simp only [bs_none, add_zero], fun o' l => by simpa only [add_zero, and_self] using l⟩
    · rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
        exact ⟨(s i).2, some i, (0, 0), (mv_zero k).symm, by simp only [bs_some, add_zero], fun o' l => by simpa only [add_zero, and_self] using l⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
        refine ⟨(a1 a ha).trans_lt y.2, o a, (a - bs s (o a), mv k (a - bs s (o a))), rfl, by simp only [dec, φ], fun o' l => ?_⟩
        have p := fix_prin (g.fix' l)
        have l2 := o2 a o' l
        exact ⟨by simp only [dec]; exact l2, p l (mv_lt k p ((Ordinal.sub_le_self _ _).trans_lt l2))⟩
  have nr : Near (k : Ordinal.{u}) Z := near_blocks (fun o o' => g.sep g o o') (fun o => g.fix g o) (G := {q : P2.{u} | q.2 = mv k q.1})
    (mv_zero k).symm (fun q hq q' hq' l => by
      obtain ⟨d, d', e, e', s⟩ := mv_gap k l
      exact ⟨d, d', e, by rw [hq, hq']; exact e', s⟩) List.mem_cons_self fun z hz => (HZ z hz).2
  have bZ : ∀ z ∈ Z, z.1 < θ.ord ∧ z.2 < θ.ord := by
    intro z hz
    obtain ⟨l, o, q, hq, rfl, -⟩ := HZ z hz
    have p := isPrincipal_add_ord h.le (c := θ)
    exact ⟨l, p (bs_lt h s o) (by rw [hq]; exact mv_lt k p (le_add_self.trans_lt l))⟩
  obtain ⟨y', hy⟩ := a2 (St Z) fun a ha => ⟨φ a, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem ha))⟩
  have ly := Su.lt h (Su.lt h fun q hq => (bZ q hq).2) _ hy
  have e := H ⟨y', ly⟩ ⟨Z, nr, bZ, fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [sn_last, sn_last]; exact hy
    · rw [sn_cast, sn_cast]
      have a : (((s i : Ordinal.{u}), (s i : Ordinal.{u})) : P2.{u}) ∈ St Z :=
        List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
      have := Su.pow (Su.pow a)
      simpa only [g.2 i] using this⟩
  have e : y' = y := congrArg Subtype.val e
  rw [e] at hy
  have f1 := Su.fixed (Su.op nr.op) hy
  -- the fixed exponents have names
  have nz : ∀ q ∈ {q | q ∈ St Z ∧ q.1 = q.2}, ∃ t : Nm (Fin n), q = (ex s t, ex s t) := by
    rintro z ⟨hz, e⟩
    obtain ⟨-, o, q, hq, rfl, -⟩ := HZ z hz
    simp only at e
    have e := add_left_cancel e
    rw [hq] at e
    have lt := mv_fix e
    obtain ⟨l, hl⟩ := exists_val q.1 (lt.trans_le (opow_le_opow_right omega0_pos (natCast_lt_omega0 k).le))
    refine ⟨(o, l), ?_⟩
    rw [ex_append, hl, hq, ← e]; rfl
  have ne : ∀ q ∈ {q | q ∈ Su (St Z) ∧ q.1 = q.2}, ∃ L : Tm (Fin n), q = (ev s L, ev s L) := by
    rintro ⟨a, b⟩ ⟨hq, e⟩
    simp only at e; subst e
    obtain ⟨L, hL⟩ := Su.names nz (Su.fixed nr.op hq)
    exact ⟨L, by rw [ev_ex fun t _ i _ => g.2 i]; exact hL⟩
  obtain ⟨N, hN⟩ := Su.names ne f1
  exact ⟨N, congrArg Prod.fst hN⟩

/-- Two increasing tuples of ε-numbers, with the values of finitely many names, look the same. -/
theorem look (h : ℵ₀ < θ) (k : ℕ) {s s' : Fin n → Pt θ} (g : Gs s) (g' : Gs s') (M : List (List (Tm (Fin n)))) :
    ∃ Z : List P2.{u}, Near (k : Ordinal.{u}) Z ∧ (∀ z ∈ Z, z.1 < θ.ord ∧ z.2 < θ.ord) ∧
      (∀ i, (((s i : Ordinal.{u}), (s' i : Ordinal.{u})) : P2.{u}) ∈ Su (Su (St Z))) ∧ ∀ N ∈ M, ((evx s N, evx s' N) : P2.{u}) ∈ Su (Su (St Z)) := by
  let Z : List P2.{u} := (0, 0) :: ((List.finRange n).map (fun i => ((s i : Ordinal.{u}), (s' i : Ordinal.{u}))) ++ M.flatten.flatten.map fun t => (ex s t, ex s' t))
  have HZ : ∀ z ∈ Z, ∃ o, ∃ q ∈ {q : P2.{u} | ∃ l, q = (val l, val l)}, z = (bs s o + q.1, bs s' o + q.2) ∧
      ∀ o', bs s o < bs s o' → bs s o + q.1 < bs s o' ∧ bs s' o + q.2 < bs s' o' := by
    have go (o l) : ∀ o', bs s o < bs s o' → bs s o + val l < bs s o' ∧ bs s' o + val l < bs s' o' := by
      intro o' c
      have c' : bs s' o < bs s' o' := by
        rcases g.sep g' o o' with rfl | c' | c'
        exacts [absurd c (lt_irrefl _), c'.2, absurd c (lt_asymm c'.1)]
      exact ⟨fix_prin (g.fix' c) c (val_fix (g.fix' c) l), fix_prin (g'.fix' c') c' (val_fix (g'.fix' c') l)⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨none, _, ⟨[], rfl⟩, by simp only [bs_none, val, add_zero], go none []⟩
    · rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
        exact ⟨some i, _, ⟨[], rfl⟩, by simp only [bs_some, val, add_zero], go (some i) []⟩
      · obtain ⟨⟨o, l⟩, -, rfl⟩ := List.mem_map.mp hz
        exact ⟨o, _, ⟨l, rfl⟩, by rw [ex_append, ex_append (s := s')]; rfl, go o l⟩
  have nr : Near (k : Ordinal.{u}) Z := near_blocks (fun o o' => g.sep g' o o') (fun o => g.fix g' o) (G := {q : P2.{u} | ∃ l, q = (val l, val l)})
    ⟨[], rfl⟩ (by
      rintro _ ⟨l, rfl⟩ _ ⟨l', rfl⟩ c
      obtain ⟨d, e⟩ := exists_add_of_le c
      exact ⟨d, d, e, e, Sim.refl _ _⟩) List.mem_cons_self HZ
  have bZ : ∀ z ∈ Z, z.1 < θ.ord ∧ z.2 < θ.ord := by
    intro z hz
    obtain ⟨o, _, ⟨l, rfl⟩, rfl, -⟩ := HZ z hz
    have p := isPrincipal_add_ord h.le (c := θ)
    exact ⟨p (bs_lt h s o) (val_ord h l), p (bs_lt h s' o) (val_ord h l)⟩
  refine ⟨Z, nr, bZ, fun i => ?_, fun N hN => Su.of_names fun L hL => ?_⟩
  · have a : (((s i : Ordinal.{u}), (s' i : Ordinal.{u})) : P2.{u}) ∈ St Z :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    have := Su.pow (Su.pow a)
    simpa only [g.2 i, g'.2 i] using this
  · rw [ev_ex fun t _ i _ => g.2 i, ev_ex fun t _ i _ => g'.2 i]
    exact Su.of_names fun t ht => List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨t, List.mem_flatten.mpr ⟨L, List.mem_flatten.mpr ⟨N, hN, hL⟩, ht⟩, rfl⟩))

theorem same_name (h : ℵ₀ < θ) (k : ℕ) {s s' : Fin n → Pt θ} (g : Gs s) (g' : Gs s') (N : List (Tm (Fin n))) (y : Pt θ) (hy : (y : Ordinal.{u}) = evx s N) :
    ∃ y' : Pt θ, (y' : Ordinal.{u}) = evx s' N ∧ Eqv k (sn s y) (sn s' y') := by
  obtain ⟨Z, nr, bZ, H, HN⟩ := look h k g g' [N]
  have hN := HN N List.mem_cons_self
  refine ⟨⟨evx s' N, Su.lt h (Su.lt h fun q hq => (bZ q hq).2) _ hN⟩, rfl, Z, nr, bZ, fun i => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [sn_last, sn_last, hy]; exact hN
  · rw [sn_cast, sn_cast]; exact H i

/-- **The order of the values does not depend on the tuple.** -/
theorem evx_lt_iff (h : ℵ₀ < θ) {s s' : Fin n → Pt θ} (g : Gs s) (g' : Gs s') (N N' : List (Tm (Fin n))) : evx s N < evx s N' ↔ evx s' N < evx s' N' := by
  obtain ⟨Z, nr, -, -, HN⟩ := look h 0 g g' [N, N']
  exact Su.op (Su.op nr.op) _ (HN N List.mem_cons_self) _ (HN N' (List.mem_cons_of_mem _ List.mem_cons_self))

variable (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **Functions of the structure**: one name gives the values at all increasing tuples of ε-numbers. -/
theorem uniform {f : (Fin n → Pt θ) → Pt θ} (hf : f ∈ (times r h).fn n) : ∃ N, ∀ s, Gs s → (f s : Ordinal.{u}) = evx s N := by
  obtain ⟨k, hk⟩ := hf
  have hk (s s' : Fin n → Pt θ) (y y' : Pt θ) (e : Eqv k (sn s y) (sn s' y')) (a : y = f s) : y' = f s' := by
    have : (sn s' y') (Fin.last n) = f (sn s' y' ∘ Fin.castSucc) := hk _ _ e (by
      change (sn s y) (Fin.last n) = f (sn s y ∘ Fin.castSucc)
      rw [sn_last, sn_init]; exact a)
    rwa [sn_last, sn_init] at this
  by_cases ex : ∃ s : Fin n → Pt θ, Gs s
  · obtain ⟨s0, g0⟩ := ex
    obtain ⟨N, hN⟩ := isolated h (k := k) g0 (f s0) fun y' e => hk _ _ _ _ e rfl
    refine ⟨N, fun s g => ?_⟩
    obtain ⟨y', e, E⟩ := same_name h k g0 g N (f s0) hN
    rw [← hk _ _ _ _ E rfl, e]
  · exact ⟨[], fun s g => absurd ⟨s, g⟩ ex⟩

/-! ### Points of the iterates -/

variable [LinearOrder I]

omit [LinearOrder I] in
theorem ev_ren' {J : Type*} (σ : J → I) (s : I → Pt θ) : ∀ L : Tm J, ev s (L.map (ren σ)) = ev (s ∘ σ) L
  | [] => rfl
  | (o, l) :: L => by
    rw [List.map_cons, ev, ev, ev_ren' σ s L]
    cases o <;> rfl

omit [LinearOrder I] in
theorem evx_ren {J : Type*} (σ : J → I) (s : I → Pt θ) (N : List (Tm J)) : evx s (N.map (List.map (ren σ))) = evx (s ∘ σ) N := by
  unfold evx
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun L _ => by rw [Function.comp_apply, ev_ren'])

/-- **Every point of an iterate has a name**: it is Σ ω^(ev s L) over a finite list, for almost all samples. -/
theorem times_named (p : (times r h).Iter I) : ∃ N : List (Tm I), (times r h).ae {s | ((times r h).nm p s : Ordinal.{u}) = evx s N} := by
  classical
  obtain ⟨n, f, a, hf, ha, e⟩ := (times r h).name_increasing p
  obtain ⟨N, hN⟩ := uniform r h hf
  refine ⟨N.map (List.map (ren a)), ?_⟩
  have F : (times r h).ae {s : I → Pt θ | Fine h (Finset.univ.image a) s} := ae_fine r h _
  rw [e]
  refine AE.mono (AE.inter F ((times r h).nm_el (f := fun s => f (s ∘ a)) ⟨n, f, a, hf, rfl⟩)) fun s m => ?_
  have m1 : Fine h (Finset.univ.image a) s := m.1
  have m2 : (times r h).nm ((times r h).el _ ⟨n, f, a, hf, rfl⟩) s = f (s ∘ a) := m.2
  have mem (i) : a i ∈ Finset.univ.image a := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [mem_setOf_eq, m2, evx_ren]
  exact hN _ ⟨fun i j l => m1.2 _ (mem i) _ (mem j) (ha l), fun i => (m1.1 _ (mem i)).1⟩

/-! ### Every name occurs -/

/-- The next closed points: ω^(ω^f) goes to ω^(ω^(f + val l)), for ε-numbers x this is x^(ω^val l). Other points go to 0. -/
noncomputable def pw (h : ℵ₀ < θ) (l : List ℕ) (x : Pt θ) : Pt θ := by
  classical
  exact if e : ∃ f : Ordinal.{u}, (x : Ordinal.{u}) = ω ^ ω ^ f then
    ⟨ω ^ ω ^ (e.choose + val l), opow_lt h (opow_lt h (isPrincipal_add_ord h.le (((right_le_opow _ one_lt_omega0).trans
      ((right_le_opow _ one_lt_omega0).trans e.choose_spec.ge)).trans_lt x.2) (val_ord h l)))⟩ else pt_zero h

theorem pw_eq {x : Pt θ} {f : Ordinal.{u}} (e : (x : Ordinal.{u}) = ω ^ ω ^ f) (l : List ℕ) : (pw h l x : Ordinal.{u}) = ω ^ ω ^ (f + val l) := by
  have e' : ∃ f : Ordinal.{u}, (x : Ordinal.{u}) = ω ^ ω ^ f := ⟨f, e⟩
  have i {a b : Ordinal.{u}} (h : ω ^ a = ω ^ b) : a = b := (opow_right_inj one_lt_omega0).mp h
  have : e'.choose = f := i (i (e'.choose_spec.symm.trans e))
  unfold pw
  rw [dif_pos e']
  simp only [this]

theorem pw_zero {x : Pt θ} (e : ¬ ∃ f : Ordinal.{u}, (x : Ordinal.{u}) = ω ^ ω ^ f) (l : List ℕ) : (pw h l x : Ordinal.{u}) = 0 := by
  unfold pw
  rw [dif_neg e]; rfl

theorem val_small (l : List ℕ) : ∃ k : ℕ, val.{u} l < ω ^ (k : Ordinal.{u}) := by
  obtain ⟨c, hc, l1⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp (val_dl.{u} l)
  obtain ⟨m, rfl⟩ := lt_omega0.mp hc
  exact ⟨m, l1⟩

/-- **x ↦ x^(ω^g) is a function of the structure.** -/
theorem pw_fn (l : List ℕ) : (fun s : Fin 1 → Pt θ => pw h l (s 0)) ∈ (times r h).fn 1 := by
  obtain ⟨k, hk⟩ := val_small.{u} l
  refine ⟨k, fun s s' H e => ?_⟩
  have e : s 1 = pw h l (s 0) := e
  change s' 1 = pw h l (s' 0)
  obtain ⟨Z, nr, -, H⟩ := H
  have o1 := nr.op
  have o2 := Su.op o1
  have o3 := Su.op o2
  by_cases x : ∃ f : Ordinal.{u}, (s 0 : Ordinal.{u}) = ω ^ ω ^ f
  · obtain ⟨f, hf⟩ := x
    have h0 := H 0
    have h1 := H 1
    rw [e, pw_eq h hf] at h1
    rw [hf] at h0
    obtain ⟨a, ha, ea⟩ := Su.pow_inv o2 h0
    obtain ⟨f', hf', rfl⟩ := Su.pow_inv o1 ha
    obtain ⟨b, hb, eb⟩ := Su.pow_inv o2 h1
    obtain ⟨g', hg', rfl⟩ := Su.pow_inv o1 hb
    obtain ⟨g, d, e1, e2, p, p', q, hq, rfl, rfl, z⟩ := nr.2 _ hf' _ hg' le_self_add
    simp only at e1 e2
    have e1 := add_left_cancel e1
    have p0 : p = 0 := by
      by_contra c
      rw [e1] at hk
      exact absurd hk (not_lt.mpr ((Ordinal.le_mul_left _ (pos_iff_ne_zero.mpr c)).trans le_self_add))
    have p0' := z.mp p0
    subst p0; subst p0'
    rw [mul_zero, zero_add] at e1 e2
    refine Subtype.ext (eb.trans ?_)
    rw [pw_eq h ea, e2, e1]
  · have x' : ¬ ∃ f : Ordinal.{u}, (s' 0 : Ordinal.{u}) = ω ^ ω ^ f := by
      rintro ⟨f, hf⟩
      have w {E : Set P2.{u}} : ∀ q ∈ E, q.swap ∈ {q : P2.{u} | q.swap ∈ E} := fun q hq => by simpa using hq
      have t0 : ((s' 0 : Ordinal.{u}), (s 0 : Ordinal.{u})) ∈ Su (Su {q : P2.{u} | q.swap ∈ St Z}) := Su.swap (H 0) fun q hq => Su.swap hq w
      have o1' : Op {q : P2.{u} | q.swap ∈ St Z} := fun y hy z hz => (o1 _ hy _ hz).symm
      rw [hf] at t0
      obtain ⟨a, ha, ea⟩ := Su.pow_inv (Su.op o1') t0
      obtain ⟨f', -, rfl⟩ := Su.pow_inv o1' ha
      exact x ⟨f', ea⟩
    have e0 : (s 1 : Ordinal.{u}) = 0 := by rw [e]; exact pw_zero h x l
    exact Subtype.ext (((o3.eq (H 1) Su.zero).mp e0).trans (pw_zero h x' l).symm)

omit [LinearOrder I] in
/-- Constants that every map keeps. -/
theorem const_mem {c : Pt θ} (H : ∀ Z : List P2.{u}, Near ((0 : ℕ) : Ordinal.{u}) Z → (((c : Ordinal.{u}), (c : Ordinal.{u})) : P2.{u}) ∈ Su (Su (St Z))) :
    (fun _ : I → Pt θ => c) ∈ (times r h).names I :=
  ⟨0, fun _ => c, Fin.elim0, ⟨0, fun s s' ⟨Z, nr, _, E⟩ e => by
    have e : s 0 = c := e
    exact Subtype.ext (((Su.op (Su.op nr.op)).eq (E 0) (H Z nr)).mp (congrArg Subtype.val e))⟩, rfl⟩

/-- Addition and multiplication of points below θ. -/
def tadd (a b : Pt θ) : Pt θ := ⟨a + b, isPrincipal_add_ord h.le a.2 b.2⟩
def tmul (a b : Pt θ) : Pt θ := ⟨a * b, mul_lt h a.2 b.2⟩

theorem tadd_fn : (fun s : Fin 2 → Pt θ => tadd h (s 0) (s 1)) ∈ (times r h).fn 2 := by
  have := times_add r h (0 : Fin 3) 1 2
  change {t : Fin 3 → Pt θ | t 2 = tadd h (t 0) (t 1)} ∈ (times r h).rel 3
  convert this using 1
  ext t
  exact ⟨fun e => (congrArg Subtype.val e).symm, fun e => Subtype.ext e.symm⟩

/-- **Multiplication is a function of the structure.** -/
theorem tmul_fn : (fun s : Fin 2 → Pt θ => tmul h (s 0) (s 1)) ∈ (times r h).fn 2 := by
  have := times_mul r h (0 : Fin 3) 1 2
  change {t : Fin 3 → Pt θ | t 2 = tmul h (t 0) (t 1)} ∈ (times r h).rel 3
  convert this using 1
  ext t
  exact ⟨fun e => (congrArg Subtype.val e).symm, fun e => Subtype.ext e.symm⟩

theorem names2 {F : Pt θ → Pt θ → Pt θ} (hF : (fun s : Fin 2 → Pt θ => F (s 0) (s 1)) ∈ (times r h).fn 2) {p q : (I → Pt θ) → Pt θ}
    (hp : p ∈ (times r h).names I) (hq : q ∈ (times r h).names I) : (fun s => F (p s) (q s)) ∈ (times r h).names I :=
  (times r h).comp_names hF ![p, q] (by intro k; fin_cases k; exacts [hp, hq])

/-- The seeds in the names are ε-numbers. -/
def Ep (s : I → Pt θ) (N : List (Tm I)) : Prop := ∀ L ∈ N, ∀ t ∈ L, ∀ i, t.1 = some i → ω ^ (s i : Ordinal.{u}) = s i

/-- **Generators**: ω^(ω^g) and seed^(ω^g). -/
theorem gen_mem (t : Nm I) : ∃ p ∈ (times r h).names I, ∀ s, (∀ i, t.1 = some i → ω ^ (s i : Ordinal.{u}) = s i) →
    (p s : Ordinal.{u}) = ω ^ term s t := by
  obtain ⟨_ | i, l⟩ := t
  · have l0 : (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) ^ (0 : Ordinal.{u}) < θ.ord := opow_lt h (opow_lt h (isSuccLimit_ord h.le).bot_lt)
    refine ⟨_, (times r h).comp_names (pw_fn r h l) (fun _ _ => ⟨_, l0⟩) fun _ => const_mem r h fun Z nr => Su.pow (q := (ω ^ (0 : Ordinal.{u}), ω ^ (0 : Ordinal.{u}))) (Su.pow (q := (0, 0)) nr.1), fun s _ => ?_⟩
    change (pw h l ⟨_, l0⟩ : Ordinal.{u}) = _
    rw [pw_eq h rfl, zero_add]; rfl
  · refine ⟨_, (times r h).comp_names (pw_fn r h l) (fun _ s => s i) fun _ => (times r h).coord_names i, fun s H => ?_⟩
    have e := H i rfl
    change (pw h l (s i) : Ordinal.{u}) = _
    rw [pw_eq h (show (s i : Ordinal.{u}) = ω ^ ω ^ (s i : Ordinal.{u}) by rw [e, e]), term_ex H]; rfl

/-- Finite products of generators. -/
theorem mono_mem : ∀ L : Tm I, ∃ p ∈ (times r h).names I, ∀ s, (∀ t ∈ L, ∀ i, t.1 = some i → ω ^ (s i : Ordinal.{u}) = s i) →
    (p s : Ordinal.{u}) = ω ^ ev s L
  | [] => by
    have l0 : (ω : Ordinal.{u}) ^ (0 : Ordinal.{u}) < θ.ord := opow_lt h (isSuccLimit_ord h.le).bot_lt
    exact ⟨fun _ => ⟨_, l0⟩, const_mem r h fun Z _ => Su.pow Su.zero, fun s _ => rfl⟩
  | t :: L => by
    obtain ⟨p, hp, e⟩ := gen_mem r h t
    obtain ⟨q, hq, f⟩ := mono_mem L
    refine ⟨_, names2 r h (tmul_fn r h) hp hq, fun s H => ?_⟩
    change (p s : Ordinal.{u}) * q s = _
    rw [e s (H t List.mem_cons_self), f s fun t ht => H t (List.mem_cons_of_mem _ ht), ev, opow_add]

theorem evx_mem : ∀ N : List (Tm I), ∃ p ∈ (times r h).names I, ∀ s, Ep s N → (p s : Ordinal.{u}) = evx s N
  | [] => ⟨fun _ => pt_zero h, const_mem r h fun _ _ => Su.zero, fun _ _ => rfl⟩
  | L :: N => by
    obtain ⟨p, hp, e⟩ := mono_mem r h L
    obtain ⟨q, hq, f⟩ := evx_mem N
    refine ⟨_, names2 r h (tadd_fn r h) hp hq, fun s H => ?_⟩
    change (p s : Ordinal.{u}) + q s = _
    rw [e s (H L List.mem_cons_self), f s fun L hL => H L (List.mem_cons_of_mem _ hL)]; rfl

theorem ae_ep (N : List (Tm I)) : (times r h).ae {s : I → Pt θ | Ep s N} := by
  classical
  have F : (times r h).ae {s : I → Pt θ | Fine h (MainMeasSum.supp N.flatten) s} := ae_fine r h _
  refine AE.mono F fun s m L hL t ht i hi => ?_
  have m : Fine h (MainMeasSum.supp N.flatten) s := m
  exact (m.1 i (MainMeasSum.over_supp N.flatten (List.mem_flatten.mpr ⟨L, hL, ht⟩) i hi)).1

/-- **Every name is the name of a point.** -/
theorem times_point (N : List (Tm I)) : ∃ p : (times r h).Iter I, (times r h).ae {s | ((times r h).nm p s : Ordinal.{u}) = evx s N} := by
  obtain ⟨p, hp, e⟩ := evx_mem r h N
  refine ⟨(times r h).el p hp, AE.mono (AE.inter ((times r h).nm_el hp) (ae_ep r h N)) fun s m => ?_⟩
  have m1 : (times r h).nm ((times r h).el p hp) s = p s := m.1
  rw [mem_setOf_eq, m1]
  exact e s m.2

omit [LinearOrder I] in
/-- **The product of two seeds** is the point with the name ω^(κ_i + κ_j). -/
theorem seed_mul {s : I → Pt θ} {i j : I} (hi : ω ^ (s i : Ordinal.{u}) = s i) (hj : ω ^ (s j : Ordinal.{u}) = s j) :
    evx s [[(some i, []), (some j, [])]] = s i * s j := by
  simp only [evx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ev, term, val, opow_zero, mul_one, opow_add, hi, hj]

omit [LinearOrder I] in
/-- **seed^(ω^g)** is the generator with the name ω^(κ_i·ω^g). -/
theorem gen_eq {s : I → Pt θ} {i : I} (hi : ω ^ (s i : Ordinal.{u}) = s i) (l : List ℕ) : ω ^ term s (some i, l) = (s i : Ordinal.{u}) ^ (ω : Ordinal.{u}) ^ val.{u} l := by
  change ω ^ ((s i : Ordinal.{u}) * ω ^ val l) = _
  rw [opow_mul, hi]

end LogicUnity.CrossRepo.MainMeasFin

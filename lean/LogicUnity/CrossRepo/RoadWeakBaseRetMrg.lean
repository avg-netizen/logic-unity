import LogicUnity.CrossRepo.RoadWeakBaseRetNam
import LogicUnity.CrossRepo.RoadWeakBaseClrOrd

/-!
# WEAK BASE: merging two names, and the parts of a name over a product, in every model of RCA₀

* `Mrg M x y w I`: w is the nonincreasing sequence with the entries of x and those of y; `ent I p` of its first p entries come from x. `mrg_ex`, `Mrg.pw`, `Mrg.src`, `Mrg.fst_in`, `Mrg.snd_in`.
* **`mrg_lt`**: if x′ < x and no entry of x is one of y, then x′ merged with y is smaller than x merged with y.
* `Pwr`, `Pwl`: pairs (u, x), first the number u, then x in a linear order. `blg_ex`, `Blg.pw`, **`blg_at`**: the parts `Rea.Blk d u` of a name d over such pairs; the first difference of two names lies in one part.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ret
open LogicUnity.CrossRepo.WeakBase Res Rea
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Merging -/

theorem sb_of {p i j : 𝔐.N} (h : p = i + j) : sb p i = j := by subst h; exact sb_left i j

/-- After i entries of x and p - i entries of y the next entry is taken from x. -/
def Tk (M : Set 𝔐.N) (x y p i : 𝔐.N) : Prop := i < len x ∧ (len y ≤ sb p i ∨ ¬ Less M (ent x i) (ent y (sb p i)))
def Mrg (M : Set 𝔐.N) (x y w I : 𝔐.N) : Prop := ((IsSeq w ∧ len w = len x + len y) ∧ ent I 0 = 0) ∧
  ∀ p, p < len x + len y → (Tk M x y p (ent I p) ∧ (ent I (p + 1) = ent I p + 1 ∧ ent w p = ent x (ent I p))) ∨ (¬ Tk M x y p (ent I p) ∧ (ent I (p + 1) = ent I p ∧ ent w p = ent y (sb p (ent I p))))

section
variable {E M : Set 𝔐.N} (l : Lin E M) {x y : 𝔐.N}
include l

theorem mrg_ex (x y : 𝔐.N) : ∃ w I, Mrg M x y w I := by
  have h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Less M (v 0) (v 1) := Fn0.less l.graph (.var 0) (.var 1)
  obtain ⟨g, hg, g0, gs⟩ := rec_fn (R := fun p i i' => (Tk M x y p i ∧ i' = i + 1) ∨ (¬ Tk M x y p i ∧ i' = i)) (by unfold Tk; rdd [h.ap2, fn_sb.app2]) (P := fun y => y = y) (by bdd) (a := 0) rfl fun p i _ => by
    by_cases c : Tk M x y p i
    exacts [⟨_, rfl, .inl ⟨c, rfl⟩⟩, ⟨_, rfl, .inr ⟨c, rfl⟩⟩]
  obtain ⟨-, -, I3⟩ := mkS_spec hg (len x + len y + 1)
  obtain ⟨w, w1, w2, w3⟩ := exists_seq (R := fun p z => (Tk M x y p (g p) ∧ z = ent x (g p)) ∨ (¬ Tk M x y p (g p) ∧ z = ent y (sb p (g p)))) (by unfold Tk; rdd [h.ap2, fn_sb.app2, hg.app1]) (len x + len y) fun p _ => by
    by_cases c : Tk M x y p (g p)
    exacts [⟨_, .inl ⟨c, rfl⟩⟩, ⟨_, .inr ⟨c, rfl⟩⟩]
  refine ⟨w, mkS (len x + len y + 1) g, ⟨⟨w1, w2⟩, (I3 0 (pos_iff_ne_zero.mpr (succ_ne_zero _))).trans g0⟩, fun p hp => ?_⟩
  rw [I3 p (hp.trans (lt_succ_self _)), I3 (p + 1) (add_lt_add_left hp 1)]
  rcases (gs p).2 with ⟨c, e⟩ | ⟨c, e⟩ <;> rcases w3 p hp with ⟨c', e'⟩ | ⟨c', e'⟩
  exacts [.inl ⟨c, e, e'⟩, absurd c c', absurd c' c, .inr ⟨c, e, e'⟩]

variable {w I : 𝔐.N} (h : Mrg M x y w I)
include h

/-- p = i + j: i entries of x and j entries of y. -/
theorem Mrg.cut : ∀ p, p ≤ len x + len y → ent I p ≤ len x ∧ ∃ j, j < p + 1 ∧ (p = ent I p + j ∧ j ≤ len y) := by
  refine indF (P := fun p => p ≤ len x + len y → ent I p ≤ len x ∧ ∃ j, j < p + 1 ∧ (p = ent I p + j ∧ j ≤ len y)) (by rdd) (fun _ => ?_) fun p ih hp => ?_
  · rw [h.1.2]; exact ⟨_root_.zero_le, 0, lt_succ_self 0, (_root_.add_zero 0).symm, _root_.zero_le⟩
  · have hp := (succ_le _ _).mp hp
    obtain ⟨i1, j, -, j1, j2⟩ := ih hp.le
    have sj : sb p (ent I p) = j := sb_of j1
    rcases h.2 p hp with ⟨⟨c, -⟩, e, -⟩ | ⟨c, e, -⟩
    · rw [e]
      exact ⟨(succ_le _ _).mpr c, j, (lt_succ_le _ _).mpr ((le_add_self.trans_eq j1.symm).trans (lt_succ_self p).le), (congrArg (· + 1) j1).trans (add_right_comm _ _ _), j2⟩
    · rw [e]
      have jl : j < len y := by
        rcases j2.eq_or_lt with q | q
        · exfalso
          rcases i1.eq_or_lt with r | r
          · rw [j1, r, q] at hp; exact RCA0.irrefl _ hp
          · exact c ⟨r, .inl (sj.symm ▸ q.ge)⟩
        · exact q
      exact ⟨i1, j + 1, add_lt_add_left ((lt_succ_le _ _).mpr (le_add_self.trans_eq j1.symm)) 1, (congrArg (· + 1) j1).trans (add_assoc _ _ _), (succ_le _ _).mpr jl⟩

/-- The entry at the place p. -/
theorem Mrg.step {p : 𝔐.N} (hp : p < len x + len y) : ∃ i j, (p = i + j ∧ ent I p = i ∧ i ≤ len x ∧ j ≤ len y) ∧
    ((i < len x ∧ (len y ≤ j ∨ ¬ Less M (ent x i) (ent y j)) ∧ ent I (p + 1) = i + 1 ∧ ent w p = ent x i) ∨ (j < len y ∧ (len x ≤ i ∨ Less M (ent x i) (ent y j)) ∧ ent I (p + 1) = i ∧ ent w p = ent y j)) := by
  obtain ⟨i1, j, -, j1, j2⟩ := h.cut l p hp.le
  have sj : sb p (ent I p) = j := sb_of j1
  refine ⟨ent I p, j, ⟨j1, rfl, i1, j2⟩, ?_⟩
  rcases h.2 p hp with ⟨⟨c1, c2⟩, e, e'⟩ | ⟨c, e, e'⟩
  · rw [sj] at c2; exact .inl ⟨c1, c2, e, e'⟩
  · rw [sj] at e'
    have c : len x ≤ ent I p ∨ (j < len y ∧ Less M (ent x (ent I p)) (ent y j)) := by
      by_contra q
      obtain ⟨q1, q2⟩ := not_or.mp q
      refine c ⟨not_le.mp q1, ?_⟩
      rw [sj]
      rcases lt_or_ge j (len y) with r | r
      exacts [.inr fun z => q2 ⟨r, z⟩, .inl r]
    refine .inr ⟨?_, c.imp_right fun q => q.2, e, e'⟩
    rcases c with q | q
    · refine lt_of_le_of_ne j2 fun r => ?_
      rw [j1, le_antisymm i1 q, r] at hp; exact RCA0.irrefl _ hp
    · exact q.1

/-- Each entry comes from x or from y. -/
theorem Mrg.src {p : 𝔐.N} (hp : p < len w) : (∃ i, i < len x ∧ ent w p = ent x i) ∨ ∃ j, j < len y ∧ ent w p = ent y j := by
  obtain ⟨i, j, -, ⟨a, -, -, b⟩ | ⟨a, -, -, b⟩⟩ := h.step l (h.1.1.2 ▸ hp)
  exacts [.inl ⟨i, a, b⟩, .inr ⟨j, a, b⟩]

theorem Mrg.total : ent I (len x + len y) = len x := by
  obtain ⟨a, j, -, b, c⟩ := h.cut l _ le_rfl
  refine le_antisymm a (not_lt.mp fun q => ?_)
  exact absurd b (add_lt_add_of_lt_of_le q c).ne'

/-- Each entry of x occurs. -/
theorem Mrg.fst_in {i : 𝔐.N} (hi : i < len x) : ∃ p, p < len w ∧ ent w p = ent x i := by
  obtain ⟨q, ⟨q1, q2⟩, q3⟩ := sig_least (P := fun q => q ≤ len x + len y ∧ i < ent I q) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) (a := len x + len y) ⟨le_rfl, (h.total l).symm ▸ hi⟩
  obtain ⟨p, rfl⟩ := (zero_or_succ q).resolve_left fun e => by rw [e, h.1.2] at q2; exact not_lt_zero _ q2
  have hp := (succ_le _ _).mp q1
  have lo : ent I p ≤ i := not_lt.mp fun c => q3 p (lt_succ_self p) ⟨hp.le, c⟩
  refine ⟨p, h.1.1.2.symm ▸ hp, ?_⟩
  obtain ⟨i', j, ⟨-, a, -⟩, ⟨-, -, b, c⟩ | ⟨-, -, b, -⟩⟩ := h.step l hp
  · rw [b] at q2; rw [a] at lo; rw [c, le_antisymm lo ((lt_succ_le _ _).mp q2)]
  · rw [b, ← a] at q2; exact absurd q2 (not_lt.mpr lo)

/-- Each entry of y occurs. -/
theorem Mrg.snd_in {j : 𝔐.N} (hj : j < len y) : ∃ p, p < len w ∧ ent w p = ent y j := by
  obtain ⟨q, ⟨q1, q2⟩, q3⟩ := sig_least (P := fun q => q ≤ len x + len y ∧ ent I q + j < q) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) (a := len x + len y) ⟨le_rfl, by rw [h.total l]; exact add_lt_add_right hj _⟩
  obtain ⟨p, rfl⟩ := (zero_or_succ q).resolve_left fun e => by rw [e] at q2; exact not_lt_zero _ q2
  have hp := (succ_le _ _).mp q1
  have lo : p ≤ ent I p + j := not_lt.mp fun c => q3 p (lt_succ_self p) ⟨hp.le, c⟩
  refine ⟨p, h.1.1.2.symm ▸ hp, ?_⟩
  obtain ⟨i', j', ⟨a0, a, -⟩, ⟨-, -, b, -⟩ | ⟨-, -, b, c⟩⟩ := h.step l hp
  · rw [b, add_right_comm] at q2
    rw [a] at lo
    exact absurd (lt_of_add_lt_add_right q2) (not_lt.mpr lo)
  · rw [b] at q2; rw [a] at lo
    have q2 := (lt_succ_le _ _).mp q2
    rw [a0] at lo q2
    rw [c, le_antisymm ((add_le_add_iff_left _).mp lo) ((add_le_add_iff_left _).mp q2)]

theorem Mrg.pw (hx : x ∈ Pw E M) (hy : y ∈ Pw E M) : w ∈ Pw E M := by
  have dom (p : 𝔐.N) (hp : p < len w) : ent w p ∈ E := by
    rcases h.src l hp with ⟨i, a, b⟩ | ⟨j, a, b⟩
    exacts [b ▸ hx.2.1 i a, b ▸ hy.2.1 j a]
  have hM : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Less M (v 0) (v 1) := Fn0.less l.graph (.var 0) (.var 1)
  -- the next entry is not above
  have next (p : 𝔐.N) (hp : p + 1 < len w) : ¬ Less M (ent w p) (ent w (p + 1)) := by
    have hp' := h.1.1.2 ▸ hp
    obtain ⟨i, j, ⟨a0, a, -⟩, A⟩ := h.step l ((lt_succ_self p).trans hp')
    obtain ⟨i', j', ⟨b0, b, -⟩, B⟩ := h.step l hp'
    rcases A with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · obtain rfl : i' = i + 1 := b.symm.trans a3
      obtain rfl : j' = j := by rw [a0, add_right_comm] at b0; exact (add_left_cancel b0).symm
      rcases B with ⟨b1, -, -, b4⟩ | ⟨b1, -, -, b4⟩ <;> rw [a4, b4]
      · exact hx.2.2 _ b1 _ (lt_succ_self i)
      · exact a2.resolve_left (not_le.mpr b1)
    · obtain rfl : i' = i := b.symm.trans a3
      obtain rfl : j' = j + 1 := by rw [a0, add_assoc] at b0; exact (add_left_cancel b0).symm
      rcases B with ⟨b1, -, -, b4⟩ | ⟨b1, -, -, b4⟩ <;> rw [a4, b4]
      · intro q
        exact l.irr _ (hx.2.1 _ b1) (l.tr _ _ _ (hx.2.1 _ b1) (hy.2.1 _ a1) (hx.2.1 _ b1) (a2.resolve_left (not_le.mpr b1)) q)
      · exact hy.2.2 _ b1 _ (lt_succ_self j)
  refine ⟨h.1.1.1, dom, fun i hi j hj => ?_⟩
  have key : ∀ i, i < len w → ∀ j, j < i → ¬ Less M (ent w j) (ent w i) := by
    refine indF (P := fun i => i < len w → ∀ j, j < i → ¬ Less M (ent w j) (ent w i)) (by rdd [hM.ap2]) (fun _ j hj => absurd hj (not_lt_zero j)) fun i ih hi j hj => ?_
    have hi' := (lt_succ_self i).trans hi
    rcases (lt_succ _ _).mp hj with q | rfl
    · intro r
      have hj' := q.trans hi'
      rcases l.tot _ _ (dom j hj') (dom i hi') with s | s | s
      · exact ih hi' j q s
      · exact next i hi (s ▸ r)
      · exact next i hi (l.tr _ _ _ (dom i hi') (dom j hj') (dom _ hi) s r)
    · exact next j hi
  exact key i hi j hj

omit h in
/-- **If x′ < x and no entry of x is one of y, then x′ merged with y is smaller than x merged with y.** -/
theorem mrg_lt {x' w' I' : 𝔐.N} (hx : x ∈ Pw E M) (hx' : x' ∈ Pw E M) (hy : y ∈ Pw E M) (dis : ∀ i, i < len x → ∀ j, j < len y → ¬ ent x i = ent y j) (h : Mrg M x y w I) (h' : Mrg M x' y w' I') (q : LexS M x' x) : LexS M w' w := by
  obtain ⟨k, k1, k2, k3, k4⟩ := q
  -- the place where x k is taken
  obtain ⟨r, ⟨r1, r2⟩, r3⟩ := sig_least (P := fun q => q ≤ len x + len y ∧ k < ent I q) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) (a := len x + len y) ⟨le_rfl, (h.total l).symm ▸ k1⟩
  obtain ⟨p, rfl⟩ := (zero_or_succ r).resolve_left fun e => by rw [e, h.1.2] at r2; exact not_lt_zero _ r2
  have hp := (succ_le _ _).mp r1
  have lo (q : 𝔐.N) (hq : q ≤ p) : ent I q ≤ k := not_lt.mp fun c => r3 q ((lt_succ_le _ _).mpr hq) ⟨hq.trans hp.le, c⟩
  obtain ⟨i, j, ⟨a0, a, -, a'⟩, A⟩ := h.step l hp
  have il := lo p le_rfl
  rw [a] at il
  obtain ⟨A1, A2, A3, A4⟩ := A.resolve_right fun A => absurd (A.2.2.1 ▸ r2) (not_lt.mpr il)
  obtain rfl : i = k := le_antisymm il ((lt_succ_le _ _).mp (A3 ▸ r2))
  have pl : p ≤ len x' + len y := a0 ▸ add_le_add k2 a'
  -- before p the same entries are taken
  have key : ∀ q, q ≤ p → ent I' q = ent I q ∧ ∀ r, r < q → ent w' r = ent w r := by
    refine indF (P := fun q => q ≤ p → ent I' q = ent I q ∧ ∀ r, r < q → ent w' r = ent w r) (by rdd) (fun _ => ⟨h'.1.2.trans h.1.2.symm, fun r hr => absurd hr (not_lt_zero r)⟩) fun q ih hq => ?_
    have qp := (succ_le _ _).mp hq
    obtain ⟨e, ih⟩ := ih qp.le
    obtain ⟨i0, j0, ⟨b0, b, -⟩, B⟩ := h.step l (qp.trans hp)
    obtain ⟨i1, j1, ⟨c0, c, -⟩, C⟩ := h'.step l (qp.trans_le pl)
    obtain rfl : i1 = i0 := c.symm.trans (e.trans b)
    obtain rfl : j1 = j0 := add_left_cancel (c0.symm.trans b0)
    have ik : i1 ≤ i := b ▸ lo q qp.le
    have next : ent I' (q + 1) = ent I (q + 1) ∧ ent w' q = ent w q := by
      rcases B with ⟨B1, B2, B3, B4⟩ | ⟨B1, B2, B3, B4⟩
      · have i2 : i1 < i := (succ_le _ _).mp (B3 ▸ lo _ hq)
        rcases C with ⟨C1, C2, C3, C4⟩ | ⟨C1, C2, C3, C4⟩
        · exact ⟨C3.trans B3.symm, by rw [C4, B4, k3 _ i2]⟩
        · exfalso
          rcases C2 with C2 | C2
          · exact absurd (i2.trans_le k2) (not_lt.mpr C2)
          · rw [k3 _ i2] at C2; exact B2.resolve_left (not_le.mpr C1) C2
      · rcases C with ⟨C1, C2, C3, C4⟩ | ⟨C1, C2, C3, C4⟩
        · exfalso
          have C2 := C2.resolve_left (not_le.mpr B1)
          have B2 := B2.resolve_left (not_le.mpr (ik.trans_lt k1))
          rcases ik.eq_or_lt with rfl | i2
          · have k4 := (k4.resolve_left C1.ne).2
            exact C2 (l.tr _ _ _ (hx'.2.1 _ C1) (hx.2.1 _ k1) (hy.2.1 _ B1) k4 B2)
          · rw [k3 _ i2] at C2; exact C2 B2
        · exact ⟨C3.trans B3.symm, C4.trans B4.symm⟩
    refine ⟨next.1, fun r hr => ?_⟩
    rcases (lt_succ _ _).mp hr with s | rfl
    exacts [ih r s, next.2]
  obtain ⟨e, same⟩ := key p le_rfl
  refine ⟨p, h.1.1.2.symm ▸ hp, h'.1.1.2.symm ▸ pl, same, ?_⟩
  rcases pl.eq_or_lt with z | z
  · exact .inl (z.trans h'.1.1.2.symm)
  refine .inr ⟨h'.1.1.2.symm ▸ z, ?_⟩
  obtain ⟨i1, j1, ⟨c0, c, c1, -⟩, C⟩ := h'.step l z
  obtain rfl : i1 = i := c.symm.trans (e.trans a)
  obtain rfl : j1 = j := add_left_cancel (c0.symm.trans a0)
  rw [A4]
  rcases C with ⟨C1, -, -, C4⟩ | ⟨C1, -, -, C4⟩ <;> rw [C4]
  · exact (k4.resolve_left C1.ne).2
  · have A2 := A2.resolve_left (not_le.mpr C1)
    rcases l.tot _ _ (hx.2.1 _ k1) (hy.2.1 _ C1) with s | s | s
    exacts [absurd s A2, absurd s (dis _ k1 _ C1), s]
end

/-! ### The parts of a name over pairs -/

/-- The pairs (u, x), u a number and x in D; first u, then x. -/
def Pwr (D : Set 𝔐.N) : Set 𝔐.N := Clr.PrD Set.univ D
def Pwl (L : Set 𝔐.N) : Set 𝔐.N := Clr.PrL (NLt 𝔐) L
theorem pwl {L : Set 𝔐.N} {p q : 𝔐.N} : Less (Pwl L) p q ↔ fst p < fst q ∨ fst p = fst q ∧ Less L (snd p) (snd q) := mem_relSet.trans (or_congr nlt Iff.rfl)
theorem pwl_pair {L : Set 𝔐.N} {a b c d : 𝔐.N} : Less (Pwl L) (pair a b) (pair c d) ↔ a < c ∨ a = c ∧ Less L b d := by rw [pwl, fst_pair, fst_pair, snd_pair, snd_pair]

section
variable {D L : Set 𝔐.N} (l : Lin D L)
include l
theorem pwr_lin : Lin (Pwr D) (Pwl L) := by
  have hN := (nlt_lin (𝔐 := 𝔐)).graph
  have hL := l.graph; have hD := l.dom
  refine ⟨?_, relSet_mem (by bdd [Fn0.less hN, Fn0.less hL, Fn0.fst, Fn0.snd]), fun x hx h => ?_, fun x y z hx hy hz h k => pwl.mpr ?_, fun x y hx hy => ?_⟩
  · have e : Pwr D = {p | p = pair (fst p) (snd p) ∧ snd p ∈ D} := Set.ext fun p => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Set.mem_univ _, h.2⟩⟩
    rw [e]; exact set0 (by bdd [Fn0.memF hD, Fn0.fst, Fn0.snd])
  · rcases pwl.mp h with h | h
    exacts [RCA0.irrefl _ h, l.irr _ hx.2.2 h.2]
  · rcases pwl.mp h with h | ⟨h, h'⟩ <;> rcases pwl.mp k with k | ⟨k, k'⟩
    · exact .inl (h.trans k)
    · exact .inl (k ▸ h)
    · exact .inl (h ▸ k)
    · exact .inr ⟨h.trans k, l.tr _ _ _ hx.2.2 hy.2.2 hz.2.2 h' k'⟩
  · rcases lt_trichotomy (fst x) (fst y) with c | c | c
    · exact .inl (pwl.mpr (.inl c))
    · rcases l.tot _ _ hx.2.2 hy.2.2 with d | d | d
      · exact .inl (pwl.mpr (.inr ⟨c, d⟩))
      · exact .inr (.inl (by rw [hx.1, hy.1, c, d]))
      · exact .inr (.inr (pwl.mpr (.inr ⟨c.symm, d⟩)))
    · exact .inr (.inr (pwl.mpr (.inl c)))
omit l

theorem pfst_anti {d i j : 𝔐.N} (hd : d ∈ Pw (Pwr D) (Pwl L)) (hi : i < len d) (h : j ≤ i) : fst (ent d i) ≤ fst (ent d j) := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact not_lt.mp fun q => hd.2.2 i hi j h (pwl.mpr (.inl q))

theorem blg_ex {d : 𝔐.N} (hd : d ∈ Pw (Pwr D) (Pwl L)) (u : 𝔐.N) : ∃ y, Rea.Blk d u y := by
  obtain ⟨a, a1, a2⟩ := sig_least (P := fun a => a = len d ∨ (a < len d ∧ fst (ent d a) ≤ u)) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent, Fn0.fst])) (.inl rfl)
  obtain ⟨b, b1, b2⟩ := sig_least (P := fun a => a = len d ∨ (a < len d ∧ fst (ent d a) < u)) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent, Fn0.fst])) (.inl rfl)
  have al : a ≤ len d := a1.elim le_of_eq fun h => h.1.le
  have bl : b ≤ len d := b1.elim le_of_eq fun h => h.1.le
  have ab : a ≤ b := not_lt.mp fun c => a2 b c (b1.imp id fun h => ⟨h.1, h.2.le⟩)
  obtain ⟨n, rfl⟩ := le_iff_exists_add.mp ab
  obtain ⟨y, y1, y2, y3⟩ := seq_fn (g := fun i => snd (ent d (a + i))) (by bdd [Fn0.ent, Fn0.snd]) n
  refine ⟨y, y1, a, (lt_succ_le _ _).mpr al, fun i hi => not_le.mp fun c => a2 i hi (.inr ⟨hi.trans_le al, c⟩), y2.symm ▸ bl, fun i hi => ?_, by rw [y2]; exact b1.imp id fun h => h.2⟩
  have hi := y2 ▸ hi
  have h := add_lt_add_right hi a
  have hl := h.trans_le bl
  have e1 : fst (ent d (a + i)) ≤ u := by
    rcases a1 with e | ⟨h1, h2⟩
    · exact absurd (le_self_add.trans_lt hl) (e ▸ RCA0.irrefl _)
    · exact (pfst_anti hd hl le_self_add).trans h2
  have e2' : u ≤ fst (ent d (a + i)) := not_lt.mp fun c => b2 _ h (.inr ⟨hl, c⟩)
  rw [y3 i hi]
  exact (hd.2.1 _ hl).1.trans (by rw [le_antisymm e1 e2'])

/-- The entries of a part are entries of d. -/
theorem Blg.src {d u y i : 𝔐.N} (h : Rea.Blk d u y) (hi : i < len y) : ∃ k, k < len d ∧ ent d k = pair u (ent y i) := by
  obtain ⟨-, a, -, -, h3, h4, -⟩ := h
  exact ⟨a + i, (add_lt_add_right hi a).trans_le h3, h4 i hi⟩

theorem Blg.pw {d u y : 𝔐.N} (hd : d ∈ Pw (Pwr D) (Pwl L)) (h : Rea.Blk d u y) : y ∈ Pw D L := by
  have dm (i : 𝔐.N) (hi : i < len y) : ent y i ∈ D := by
    obtain ⟨k, k1, k2⟩ := Blg.src h hi
    have := (hd.2.1 k k1).2.2
    rwa [k2, snd_pair] at this
  obtain ⟨h1, a, -, -, h3, h4, -⟩ := h
  refine ⟨h1, dm, fun i hi j hj q => ?_⟩
  refine hd.2.2 (a + i) ((add_lt_add_right hi a).trans_le h3) (a + j) (add_lt_add_right hj a) ?_
  rw [h4 i hi, h4 j (hj.trans hi)]; exact pwl_pair.mpr (.inr ⟨rfl, q⟩)

/-- **The first difference of two names lies in one part**, k the place of the first difference. -/
theorem blg_at {d d' k : 𝔐.N} (hd : d ∈ Pw (Pwr D) (Pwl L)) (k1 : k < len d) (k2 : k ≤ len d') (k3 : ∀ i, i < k → ent d' i = ent d i) (k4 : k = len d' ∨ k < len d' ∧ Less (Pwl L) (ent d' k) (ent d k)) :
    ∀ y y', Rea.Blk d (fst (ent d k)) y → Rea.Blk d' (fst (ent d k)) y' → LexS L y' y := by
  rintro y y' ⟨-, a, -, h1, h2, h3, h4⟩ ⟨-, a', a0', h1', h2', h3', h4'⟩
  generalize hu : fst (ent d k) = u at *
  have a0' := (lt_succ_le _ _).mp a0'
  have ak : a ≤ k := not_lt.mp fun c => RCA0.irrefl _ (hu ▸ h1 k c)
  obtain ⟨i, rfl⟩ := le_iff_exists_add.mp ak
  have hi : i < len y := not_le.mp fun c => by
    have c := add_le_add_right c a
    rcases h4 with e | e
    · exact absurd (c.trans_lt k1) (e ▸ RCA0.irrefl _)
    · exact absurd (hu ▸ pfst_anti hd k1 c) (not_le.mpr e)
  have at' {j : 𝔐.N} (h : a ≤ j) (h' : j ≤ a + i) : fst (ent d j) = u := by
    obtain ⟨j, rfl⟩ := le_iff_exists_add.mp h
    rw [h3 j (((add_le_add_iff_left a).mp h').trans_lt hi), fst_pair]
  have le4 (h : a + i < len d') : fst (ent d' (a + i)) ≤ u := by
    rcases k4 with e | ⟨-, e⟩
    · exact absurd h (e ▸ RCA0.irrefl _)
    · rcases pwl.mp e with e | e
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
    · refine .inr ⟨e, ?_⟩
      have h := (k4.resolve_left ((add_lt_add_right e a').trans_le h2').ne).2
      rw [h3 i hi, h3' i e] at h
      exact ((pwl_pair.mp h).resolve_left (RCA0.irrefl _)).2
end

end LogicUnity.CrossRepo.WeakBase.Ret

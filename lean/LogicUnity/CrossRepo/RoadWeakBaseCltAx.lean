import LogicUnity.CrossRepo.RoadWeakBaseCltLaw

/-!
# WEAK BASE: the list of conditions for closed sets, in every model of RCA₀

`RS`: seven relations on places, as `Fs` in `RoadCrossRootMainMeasClaxDef`. `Axm R n`: **the list of conditions** `Axs` for the places below n, with z = 0 and o = 1; all quantifiers are bounded by n, which may be nonstandard.
`relT L x`: the relations between the entries of a tuple x of names.

* `n_iff`, `p_iff`: in a closed tuple the last cuts and last factorings of the structure are those of the names.
* `axm_of_closed`: **the structure of a closed tuple satisfies the list.** No induction is used.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable (𝔐) in
/-- Relations between places: a + b = c, closed, 1, indecomposable, x·m = y, mark, consecutive marks. -/
structure RS where
  S : 𝔐.N → 𝔐.N → 𝔐.N → Prop
  C : 𝔐.N → Prop
  O : 𝔐.N → Prop
  I : 𝔐.N → Prop
  T : 𝔐.N → 𝔐.N → 𝔐.N → Prop
  M : 𝔐.N → Prop
  X : 𝔐.N → 𝔐.N → Prop

namespace RS
/-- (a, b) is the last cut of c. -/
def N (R : RS 𝔐) (a b c : 𝔐.N) : Prop := R.S a b c ∧ (R.I b ∧ ∀ a', a' < a → ¬ R.S a' b c)
/-- (x, m) is the last factoring of y. -/
def P (R : RS 𝔐) (x m y : 𝔐.N) : Prop := R.I y ∧ (R.T x m y ∧ ∀ x', x' < x → ¬ R.T x' m y)

/-- The relations are given by bounded formulas. -/
structure Bd (R : RS 𝔐) : Prop where
  S : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R.S (v 0) (v 1) (v 2)
  C : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => R.C (v 0)
  O : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => R.O (v 0)
  I : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => R.I (v 0)
  T : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R.T (v 0) (v 1) (v 2)
  M : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => R.M (v 0)
  X : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R.X (v 0) (v 1)

theorem Bd.N {R : RS 𝔐} (h : R.Bd) : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R.N (v 0) (v 1) (v 2) := by unfold RS.N; bdd [h.S.app3, h.I.app1]
theorem Bd.P {R : RS 𝔐} (h : R.Bd) : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R.P (v 0) (v 1) (v 2) := by unfold RS.P; bdd [h.T.app3, h.I.app1]
end RS

/-- **The conditions**, in the order and with the names of `Axs`. -/
structure Axm (R : RS 𝔐) (n : 𝔐.N) : Prop where
  two : 1 < n
  one : ∀ p, p < n → (R.O p ↔ p = 1)
  oI : R.I 1
  zI : ¬ R.I 0
  zC : R.C 0
  oC : R.C 1
  cut : ∀ p, p < n → p ≠ 0 → ∃ a, a < n ∧ ∃ b, b < n ∧ R.N a b p
  cut1 : ∀ p, p < n → ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ∀ d, d < n → R.N a b p → R.N c d p → a = c ∧ b = d
  cutL : ∀ p, p < n → ∀ a, a < n → ∀ b, b < n → R.N a b p → a < p ∧ b ≤ p
  cI : ∀ p, p < n → R.C p → p = 0 ∨ R.I p
  fac : ∀ p, p < n → R.I p → (¬ R.C p ↔ ∃ x, x < n ∧ ∃ m, m < n ∧ R.P x m p)
  fac1 : ∀ p, p < n → ∀ x, x < n → ∀ m, m < n → ∀ y, y < n → ∀ k, k < n → R.P x m p → R.P y k p → x = y ∧ m = k
  facL : ∀ p, p < n → ∀ x, x < n → ∀ m, m < n → R.P x m p → x < p ∧ m ≤ p
  sumL : ∀ p, p < n → ∀ q, q < n → ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ∀ d, d < n → R.N a b p → R.N c d q → a < c → (p < q ↔ p ≤ c)
  sumE : ∀ p, p < n → ∀ q, q < n → ∀ a, a < n → ∀ b, b < n → ∀ d, d < n → R.N a b p → R.N a d q → (p < q ↔ b < d)
  mulL : ∀ p, p < n → ∀ q, q < n → ∀ x, x < n → ∀ m, m < n → ∀ y, y < n → ∀ k, k < n → R.P x m p → R.P y k q → x < y → (p < q ↔ p ≤ y)
  mulE : ∀ p, p < n → ∀ q, q < n → ∀ x, x < n → ∀ m, m < n → ∀ k, k < n → R.P x m p → R.P x k q → (p < q ↔ m < k)
  mulC : ∀ p, p < n → ∀ q, q < n → ∀ x, x < n → ∀ m, m < n → R.P x m p → R.C q → q ≠ 0 → (p < q ↔ x < q)
  s0 : ∀ a, a < n → ∀ c, c < n → (R.S a 0 c ↔ c = a)
  s1 : ∀ b, b < n → ∀ c, c < n → R.I b → (R.S 0 b c ↔ c = b)
  s2 : ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ∀ a', a' < n → ∀ e, e < n → R.I b → R.N a' e a → e < b → (R.S a b c ↔ R.S a' b c)
  s3 : ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ∀ a', a' < n → ∀ e, e < n → R.I b → R.N a' e a → b ≤ e → (R.S a b c ↔ R.N a b c)
  s4 : ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ∀ b', b' < n → ∀ f, f < n → R.N b' f b → b' ≠ 0 → (R.S a b c ↔ ∃ c', c' < n ∧ (R.N c' f c ∧ R.S a b' c'))
  tM : ∀ x, x < n → ∀ m, m < n → ∀ y, y < n → R.T x m y → R.M m
  t0 : ∀ m, m < n → ∀ y, y < n → R.M m → (R.T 0 m y ↔ y = 0)
  t1 : ∀ x, x < n → ∀ m, m < n → ∀ y, y < n → ∀ a, a < n → ∀ b, b < n → R.M m → R.N a b x → a ≠ 0 → (R.T x m y ↔ R.T a m y)
  t2 : ∀ x, x < n → ∀ m, m < n → ∀ y, y < n → R.M m → R.I x → R.C x → (R.T x m y ↔ R.P x m y)
  t3 : ∀ x, x < n → ∀ m, m < n → ∀ y, y < n → ∀ x', x' < n → ∀ k, k < n → R.M m → R.P x' k x → k < m → (R.T x m y ↔ R.T x' m y)
  t4 : ∀ x, x < n → ∀ m, m < n → ∀ y, y < n → ∀ x', x' < n → ∀ k, k < n → R.M m → R.P x' k x → m ≤ k → (R.T x m y ↔ R.P x m y)
  mark : ∀ m, m < n → R.M m → R.P 1 m m
  nx : ∀ a, a < n → ∀ b, b < n → R.X a b → (a = 1 ∨ R.M a) ∧ (R.M b ∧ (a < b ∧ ∀ c, c < n → R.M c → a < c → ¬ c < b))

/-- The relations between the entries of a tuple. -/
def relT (L : Set 𝔐.N) (x : 𝔐.N) : RS 𝔐 where
  S a b c := AddR (TL L) (ent x a) (ent x b) (ent x c)
  C p := ClP (ent x p)
  O p := One (ent x p)
  I p := len (ent x p) = 1
  T a m c := TimesR (ent x a) (ent x m) (ent x c)
  M p := IsM (ent x p)
  X a b := Nxt (ent x a) (ent x b)

theorem relT_bd {L : Set 𝔐.N} (h : TL L ∈ 𝔐.sets) (x : 𝔐.N) : (relT L x).Bd := by
  constructor <;> (unfold relT; bdd [Fn0.addR h, Fn0.clP, Fn0.one, Fn0.isM, Fn0.timesR, Fn0.nxt, Fn0.len, Fn0.ent])

/-- **The relations agree on the places below n.** -/
structure Agree (n : 𝔐.N) (R Q : RS 𝔐) : Prop where
  sum : ∀ a, a < n → ∀ b, b < n → ∀ d, d < n → (R.S a b d ↔ Q.S a b d)
  closed : ∀ a, a < n → (R.C a ↔ Q.C a)
  one : ∀ a, a < n → (R.O a ↔ Q.O a)
  ind : ∀ a, a < n → (R.I a ↔ Q.I a)
  times : ∀ a, a < n → ∀ b, b < n → ∀ d, d < n → (R.T a b d ↔ Q.T a b d)
  mark : ∀ a, a < n → (R.M a ↔ Q.M a)
  next : ∀ a, a < n → ∀ b, b < n → (R.X a b ↔ Q.X a b)

theorem same_iff {L L' : Set 𝔐.N} {n c c' : 𝔐.N} : Same L L' n c c' ↔ Agree n (relT L c) (relT L' c') :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩⟩
theorem Agree.symm {n : 𝔐.N} {R Q : RS 𝔐} (h : Agree n R Q) : Agree n Q R :=
  ⟨fun a ha b hb d hd => (h.1 a ha b hb d hd).symm, fun a ha => (h.2 a ha).symm, fun a ha => (h.3 a ha).symm, fun a ha => (h.4 a ha).symm, fun a ha b hb d hd => (h.5 a ha b hb d hd).symm, fun a ha => (h.6 a ha).symm,
    fun a ha b hb => (h.7 a ha b hb).symm⟩
theorem Agree.trans {n : 𝔐.N} {R Q V : RS 𝔐} (h : Agree n R Q) (k : Agree n Q V) : Agree n R V :=
  ⟨fun a ha b hb d hd => (h.1 a ha b hb d hd).trans (k.1 a ha b hb d hd), fun a ha => (h.2 a ha).trans (k.2 a ha), fun a ha => (h.3 a ha).trans (k.3 a ha), fun a ha => (h.4 a ha).trans (k.4 a ha),
    fun a ha b hb d hd => (h.5 a ha b hb d hd).trans (k.5 a ha b hb d hd), fun a ha => (h.6 a ha).trans (k.6 a ha), fun a ha b hb => (h.7 a ha b hb).trans (k.7 a ha b hb)⟩

/-! ### The entries of a closed tuple satisfy the list -/

section
variable {D L : Set 𝔐.N} (l : Lin D L) {y : 𝔐.N} (hy : Pat D L y)
include l hy

theorem Pat.zero : len (ent y 0) = 0 ∧ 0 < len y := by
  obtain ⟨p, hp, z⟩ := hy.2.zero
  have p0 : p = 0 := by
    by_contra ne
    exact lexS_nil z (lexL.mp (hy.1.inc p hp 0 (pos_iff_ne_zero.mpr ne)))
  subst p0; exact ⟨z, hp⟩

/-- 1 is below all names that are not 0. -/
theorem one_least {x o : 𝔐.N} (ho : One o) (ne : len x ≠ 0) : ¬ Less (NmL L) x o := by
  refine fun z => one_le ho.1 ne (fun w => ?_) (lexL.mp z)
  rcases tl_iff.mp w with w | ⟨-, w⟩
  · rw [ho.2.1] at w; exact olt_zero _ w
  · exact lexS_nil ho.2.2 (lexL.mp w)

theorem Pat.one : One (ent y 1) ∧ 1 < len y := by
  have o := names_lin l
  obtain ⟨p, hp, h1⟩ := hy.2.one
  obtain ⟨z0, y0⟩ := hy.zero l
  have ne : p ≠ 0 := fun e => by subst e; exact zero_lt_one'.ne (z0.symm.trans h1.1)
  have h1p : (1 : 𝔐.N) ≤ p := by have := (succ_le 0 p).mpr (pos_iff_ne_zero.mpr ne); rwa [zero_add] at this
  have p1 : p = 1 := by
    by_contra q
    have lt : (1 : 𝔐.N) < p := lt_of_le_of_ne h1p (Ne.symm q)
    refine one_least l hy h1 (fun e => ?_) (hy.1.inc p hp 1 lt)
    exact lexS_nil e (lexL.mp (hy.1.inc 1 (lt.trans hp) 0 zero_lt_one'))
  exact p1 ▸ ⟨h1, hp⟩

theorem Pat.nz {p : 𝔐.N} (hp : p < len y) : len (ent y p) = 0 ↔ p = 0 := by
  constructor
  · intro e; by_contra ne
    exact lexS_nil e (lexL.mp (hy.1.inc p hp 0 (pos_iff_ne_zero.mpr ne)))
  · rintro rfl; exact (hy.zero l).1

/-- **Last cuts of the structure are last cuts of names.** -/
theorem n_iff {a b c : 𝔐.N} (ha : a < len y) (hb : b < len y) (hc : c < len y) : (relT L y).N a b c ↔ LastR (ent y c) (ent y a) (ent y b) := by
  have o := names_lin l
  have da := hy.1.dom a ha; have db := hy.1.dom b hb; have dc := hy.1.dom c hc
  constructor
  · rintro ⟨e, i, k⟩
    have e : AddR (TL L) (ent y a) (ent y b) (ent y c) := e
    have i : len (ent y b) = 1 := i
    have ne : len (ent y c) ≠ 0 := by
      obtain ⟨k0, -, -, k2, -⟩ := (add_one i).mp e
      rw [k2]; exact succ_ne_zero _
    obtain ⟨k0, hk0⟩ := (zero_or_succ _).resolve_left ne
    obtain ⟨⟨a0, ha0, e1, e2⟩, b0, hb0, e3, e4⟩ := hy.2.sum c hc k0 (hk0 ▸ lt_succ_self _) hk0
    have K : LastR (ent y c) (ent y a0) (ent y b0) := ⟨e3, by rw [hk0, e1], fun i hi => e2 i (e1 ▸ hi), by rw [e1, e4]⟩
    obtain ⟨q1, q2⟩ := add_cut l e i K da db.1 (hy.1.dom b0 hb0).1
    rw [q1] at K
    have q3 : ¬ a0 < a := fun z => k a0 z (K.add dc)
    have q4 : ¬ a < a0 := fun z => q2 (hy.1.inc a0 ha0 a z)
    rwa [show a = a0 from le_antisymm (not_lt.mp q3) (not_lt.mp q4)]
  · intro K
    refine ⟨K.add dc, K.1, fun a' h e => ?_⟩
    exact (add_cut l (show AddR (TL L) (ent y a') (ent y b) (ent y c) from e) K.1 K (hy.1.dom a' (h.trans ha)) db.1 db.1).2 (hy.1.inc a ha a' h)

/-- **Last factorings of the structure are last factorings of names.** -/
theorem p_iff {x m q : 𝔐.N} (hx : x < len y) (hq : q < len y) : (relT L y).P x m q ↔ ∃ j, Mrk j (ent y m) ∧ FacR (ent y q) (ent y x) j := by
  have dx := hy.1.dom x hx; have dq := hy.1.dom q hq
  constructor
  · rintro ⟨i, ⟨j, jl, hj, e⟩, k⟩
    have i : len (ent y q) = 1 := i
    have T : TimesR (ent y x) (ent y m) (ent y q) := ⟨j, jl, hj, e⟩
    have ne : len (snd (ent (ent y q) 0)) ≠ 0 := by
      rcases e with ⟨-, z⟩ | ⟨-, -, -, k0, -, -, z, -⟩
      · exact absurd (z.symm.trans i) zero_lt_one'.ne
      · rw [z]; exact succ_ne_zero _
    obtain ⟨k0, hk0⟩ := (zero_or_succ _).resolve_left ne
    obtain ⟨⟨x0, hx0, e1, e2, e3, e4⟩, -⟩ := hy.2.mul q hq i k0 (hk0 ▸ lt_succ_self _) hk0
    have K : FacR (ent y q) (ent y x0) (ent (snd (ent (ent y q) 0)) k0) := ⟨i, e1, e2, by rw [hk0, e3], fun i hi => e4 i (e3 ▸ hi), by rw [e3]⟩
    obtain ⟨q1, q2⟩ := times_cut l T hj i K dx
    rw [q1] at K
    have q3 : ¬ x0 < x := fun z => k x0 z (K.times dq hj)
    have q4 : ¬ x < x0 := fun z => q2 (hy.1.inc x0 hx0 x z)
    rw [show x = x0 from le_antisymm (not_lt.mp q3) (not_lt.mp q4)]
    exact ⟨j, hj, K⟩
  · rintro ⟨j, hj, K⟩
    exact ⟨K.1, K.times dq hj, fun x' h e => (times_cut l (show TimesR (ent y x') (ent y m) (ent y q) from e) hj K.1 K (hy.1.dom x' (h.trans hx))).2 (hy.1.inc x hx x' h)⟩

/-- **The structure of a closed tuple satisfies the list.** -/
theorem axm_of_closed : Axm (relT L y) (len y) := by
  have o := names_lin l
  obtain ⟨z0, y0⟩ := hy.zero l
  obtain ⟨o1, y1⟩ := hy.one l
  have dm {p} (hp : p < len y) := hy.1.dom p hp
  have lt {a b} (ha : a < len y) (hb : b < len y) := hy.1.lt_iff o ha hb
  have le {a b} (ha : a < len y) (hb : b < len y) : a ≤ b ↔ ¬ Less (NmL L) (ent y b) (ent y a) := by rw [lt hb ha, not_lt]
  have inj {a b} (ha : a < len y) (hb : b < len y) := hy.1.eq_iff o ha hb
  have N {a b c} (ha : a < len y) (hb : b < len y) (hc : c < len y) := n_iff l hy ha hb hc
  have P {a b c} (ha : a < len y) (_ : b < len y) (hc : c < len y) := p_iff (m := b) l hy ha hc
  have nz {p} (hp : p < len y) := hy.nz l hp
  have last {c} (hc : c < len y) (ne : c ≠ 0) : ∃ a, a < len y ∧ ∃ b, b < len y ∧ LastR (ent y c) (ent y a) (ent y b) := by
    obtain ⟨k0, hk0⟩ := (zero_or_succ _).resolve_left fun e => ne ((nz hc).mp e)
    obtain ⟨⟨a0, ha0, e1, e2⟩, b0, hb0, e3, e4⟩ := hy.2.sum c hc k0 (hk0 ▸ lt_succ_self _) hk0
    exact ⟨a0, ha0, b0, hb0, e3, by rw [hk0, e1], fun i hi => e2 i (e1 ▸ hi), by rw [e1, e4]⟩
  -- a last cut of an entry has its parts in the tuple
  have part {c a' b'} (hc : c < len y) (ha' : IsSeq a') (hb' : IsSeq b') (K : LastR (ent y c) a' b') : ∃ a, a < len y ∧ ent y a = a' ∧ ∃ b, b < len y ∧ ent y b = b' := by
    obtain ⟨a, ha, b, hb, K'⟩ := last hc fun e => K.2.ne ((nz hc).mpr e)
    obtain ⟨e1, e2⟩ := K'.uniq K (dm ha).1 (dm hb).1 ha' hb'
    exact ⟨a, ha, e1, b, hb, e2⟩
  have opn {x} (hx : x < len y) (i : len (ent y x) = 1) : ¬ ClP (ent y x) ↔ ∃ a, a < len y ∧ ∃ m, m < len y ∧ ∃ j, Mrk j (ent y m) ∧ FacR (ent y x) (ent y a) j := by
    constructor
    · intro nc
      have ne : len (snd (ent (ent y x) 0)) ≠ 0 := fun e => nc (.inr ⟨i, e⟩)
      obtain ⟨k0, hk0⟩ := (zero_or_succ _).resolve_left ne
      obtain ⟨⟨x0, hx0, e1, e2, e3, e4⟩, m, hm, hj⟩ := hy.2.mul x hx i k0 (hk0 ▸ lt_succ_self _) hk0
      exact ⟨x0, hx0, m, hm, _, hj, i, e1, e2, by rw [hk0, e3], fun i hi => e4 i (e3 ▸ hi), by rw [e3]⟩
    · rintro ⟨a, -, m, -, j, -, K⟩ (c | c)
      · exact zero_lt_one'.ne (c.symm.trans i)
      · exact K.2.2.2.ne c.2
  exact
    { two := y1
      one := fun p hp => by
        constructor
        · intro h
          have h : One (ent y p) := h
          refine (inj hp y1).mp (nm_one (dm hp) (dm y1) h.1 o1.1 (h.2.1.trans o1.2.1.symm) ?_)
          rw [eq_nil (nm_exp (dm hp) h.1).1 h.2.2, eq_nil (nm_exp (dm y1) o1.1).1 o1.2.2]
        · rintro rfl; exact o1
      oI := o1.1
      zI := fun e => zero_lt_one'.ne (z0.symm.trans e)
      zC := .inl z0
      oC := .inr ⟨o1.1, o1.2.2⟩
      cut := fun p hp ne => by obtain ⟨a, ha, b, hb, K⟩ := last hp ne; exact ⟨a, ha, b, hb, (N ha hb hp).mpr K⟩
      cut1 := fun p hp a ha b hb c hc d hd h k => by
        obtain ⟨e1, e2⟩ := ((N ha hb hp).mp h).uniq ((N hc hd hp).mp k) (dm ha).1 (dm hb).1 (dm hc).1 (dm hd).1
        exact ⟨(inj ha hc).mp e1, (inj hb hd).mp e2⟩
      cutL := fun p hp a ha b hb h => ⟨(lt ha hp).mp ((N ha hb hp).mp h).left, (le hb hp).mpr (((N ha hb hp).mp h).right l (dm hp))⟩
      cI := fun p hp h => h.elim (fun e => .inl ((nz hp).mp e)) fun e => .inr e.1
      fac := fun p hp i => (opn hp i).trans ⟨fun ⟨x, hx, m, hm, K⟩ => ⟨x, hx, m, hm, (P hx hm hp).mpr K⟩, fun ⟨x, hx, m, hm, K⟩ => ⟨x, hx, m, hm, (P hx hm hp).mp K⟩⟩
      fac1 := fun p hp x hx m hm x' hx' k hk h h' => by
        obtain ⟨j, hj, K⟩ := (P hx hm hp).mp h
        obtain ⟨i, hi, K'⟩ := (P hx' hk hp).mp h'
        obtain ⟨e1, rfl⟩ := K.uniq K' (dm hx) (dm hx')
        refine ⟨(inj hx hx').mp e1, (inj hm hk).mp (nm_one (dm hm) (dm hk) hj.1 hi.1 (hj.2.1.trans hi.2.1.symm) ?_)⟩
        exact seq_ext (nm_exp (dm hm) hj.1).1 (nm_exp (dm hk) hi.1).1 (hj.2.2.1.trans hi.2.2.1.symm) fun i' h' => by
          obtain rfl := lt_one (hj.2.2.1 ▸ h'); exact hj.2.2.2.trans hi.2.2.2.symm
      facL := fun p hp x hx m hm h => by
        obtain ⟨j, hj, K⟩ := (P hx hm hp).mp h
        exact ⟨(lt hx hp).mp K.left, (le hm hp).mpr (K.right (dm hp) hj)⟩
      sumL := fun p hp q hq a ha b hb c hc d hd h k ac => by
        have K := (N ha hb hp).mp h; have K' := (N hc hd hq).mp k
        refine ⟨fun pq => not_lt.mp fun cp => ?_, fun pc => pc.trans_lt ((lt hc hq).mp K'.left)⟩
        exact lt_asymm pq ((lt hq hp).mp (K.lt l K' (dm ha) ((lt ha hc).mpr ac) ((lt hc hp).mpr cp)))
      sumE := fun p hp q hq a ha b hb d hd h k => by rw [← lt hp hq, ← lt hb hd]; exact ((N ha hb hp).mp h).same l ((N ha hd hq).mp k) (dm ha)
      mulL := fun p hp q hq x hx m hm x' hx' k hk h h' xx => by
        obtain ⟨j, hj, K⟩ := (P hx hm hp).mp h
        obtain ⟨i, hi, K'⟩ := (P hx' hk hq).mp h'
        refine ⟨fun pq => not_lt.mp fun cp => ?_, fun pc => pc.trans_lt ((lt hx' hq).mp K'.left)⟩
        exact lt_asymm pq ((lt hq hp).mp (K.lt l K' (dm hx) (dm hx') ((lt hx hx').mpr xx) ((lt hx' hp).mpr cp)))
      mulE := fun p hp q hq x hx m hm k hk h h' => by
        obtain ⟨j, hj, K⟩ := (P hx hm hp).mp h
        obtain ⟨i, hi, K'⟩ := (P hx hk hq).mp h'
        rw [← lt hp hq, ← lt hm hk, mrk_lt hj hi]; exact K.same l K' (dm hx)
      mulC := fun p hp q hq x hx m hm h c ne => by
        obtain ⟨j, hj, K⟩ := (P hx hm hp).mp h
        have c : ClP (ent y q) := c
        have c := c.resolve_left fun e => ne ((nz hq).mp e)
        rw [← lt hp hq, ← lt hx hq]; exact K.closed c.1 c.2
      s0 := fun a ha c hc => (add_nil z0).trans (inj hc ha)
      s1 := fun b hb c hc _ => (nil_add z0 (dm y0).1 (dm hb).1 (dm hc).1).trans (inj hc hb)
      s2 := fun a ha b hb c hc a' ha' e he i h eb => add_absorb l ((N ha' he ha).mp h) i ((lt he hb).mpr eb)
      s3 := fun a ha b hb c hc a' ha' e he i h be => (add_glue l ((N ha' he ha).mp h) (dm ha) (dm hb) i ((le hb he).mp be)).trans (N ha hb hc).symm
      s4 := fun a ha b hb c hc b' hb' f hf h ne => by
        have K := (N hb' hf hb).mp h
        refine (add_last K (fun e => ne ((nz hb').mp e)) (dm hc)).trans ⟨?_, ?_⟩
        · rintro ⟨c0, h0, k1, k2⟩
          obtain ⟨c', hc', rfl, -⟩ := part hc h0.1 (dm hf).1 k1
          exact ⟨c', hc', (N hc' hf hc).mpr k1, k2⟩
        · rintro ⟨c', hc', k1, k2⟩
          exact ⟨_, dm hc', (N hc' hf hc).mp k1, k2⟩
      tM := fun x _ m _ p _ ⟨j, h, k, _⟩ => ⟨j, h, k⟩
      t0 := fun m hm p hp ⟨j, _, hj⟩ => (times_nil hj z0).trans (nz hp)
      t1 := fun x hx m hm p hp a ha b hb ⟨j, _, hj⟩ h ne => times_head hj ((N ha hb hx).mp h) fun e => ne ((nz ha).mp e)
      t2 := fun x hx m hm p hp ⟨j, _, hj⟩ i c => by
        have i : len (ent y x) = 1 := i
        have c : ClP (ent y x) := c
        refine (times_closed hj i (c.resolve_left fun e => zero_lt_one'.ne (e.symm.trans i)).2).trans (Iff.trans ?_ (P hx hm hp).symm)
        exact ⟨fun h => ⟨j, hj, h⟩, fun ⟨i, hi, h⟩ => hi.uniq hj ▸ h⟩
      t3 := fun x hx m hm p hp x' hx' k hk ⟨j, _, hj⟩ h km => by
        obtain ⟨i, hi, K⟩ := (P hx' hk hx).mp h
        exact times_absorb hj K ((mrk_lt hi hj).mp ((lt hk hm).mpr km))
      t4 := fun x hx m hm p hp x' hx' k hk ⟨j, _, hj⟩ h mk => by
        obtain ⟨i, hi, K⟩ := (P hx' hk hx).mp h
        refine (times_glue hj K (dm hx) (not_lt.mp fun z => (le hm hk).mp mk ((mrk_lt hi hj).mpr z))).trans (Iff.trans ?_ (P hx hm hp).symm)
        exact ⟨fun h => ⟨j, hj, h⟩, fun ⟨i, hi, h⟩ => hi.uniq hj ▸ h⟩
      mark := fun m hm ⟨j, _, hj⟩ => (P y1 hm hm).mpr ⟨j, hj, (mrk_fac o1).mpr ⟨hj, hj.2.2.1⟩⟩
      nx := fun a ha b hb h => by
        have qa : ∀ {p}, p < len y → One (ent y p) → p = 1 := fun hp h => by
          refine (inj hp y1).mp (nm_one (dm hp) (dm y1) h.1 o1.1 (h.2.1.trans o1.2.1.symm) ?_)
          rw [eq_nil (nm_exp (dm hp) h.1).1 h.2.2, eq_nil (nm_exp (dm y1) o1.1).1 o1.2.2]
        have h : Nxt (ent y a) (ent y b) := h
        rcases h with ⟨h1, h2⟩ | ⟨i, -, h1, h2⟩
        · obtain rfl := qa ha h1
          refine ⟨.inl rfl, ⟨0, h2.lt, h2⟩, ?_, ?_⟩
          · refine (lt y1 hb).mp ((one_lt h1.1 h2.1).mpr (.inr ⟨h1.2.1.trans h2.2.1.symm, lexL.mpr ?_⟩))
            exact ⟨0, h2.2.2.1 ▸ zero_lt_one', zero_le, fun i hi => absurd hi (not_lt_zero i), .inl h1.2.2.symm⟩
          · rintro c hc ⟨j, -, hj⟩ - cb
            exact not_lt_zero _ ((mrk_lt hj h2).mp ((lt hc hb).mpr cb))
        · refine ⟨.inr ⟨i, h1.lt, h1⟩, ⟨_, h2.lt, h2⟩, (lt ha hb).mp ((mrk_lt h1 h2).mpr (lt_succ_self i)), ?_⟩
          rintro c hc ⟨j, -, hj⟩ ac cb
          have q1 := (mrk_lt h1 hj).mp ((lt ha hc).mpr ac)
          have q2 := (mrk_lt hj h2).mp ((lt hc hb).mpr cb)
          exact not_lt.mpr ((succ_le _ _).mpr q1) q2 }
end

end LogicUnity.CrossRepo.WeakBase

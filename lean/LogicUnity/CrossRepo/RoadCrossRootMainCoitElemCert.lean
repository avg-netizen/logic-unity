import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemRefl

/-!
# "Closed limit of closed ordinals" by a certificate

X is a transitive set or class. `ClX X d`: X has a set G that numbers the pairs below d by limit ordinals below d, in Gödel's order. This is given by
one formula in all transitive X (`tr_clF`). If ClX X d, then d is a closed ordinal (`ClX.closed`), whatever X is. If d is closed and d < σ, σ a limit,
then ClX holds in L_σ[V] (`clX_lev`). `LcX`, `tr_lcF`: the same for closed limits of closed ordinals.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Cert
local postfix:max "↟" => Fin.castSucc

/-- d is a limit that is not empty. -/
def LimX (X : Set ZFSet.{u}) (d : ZFSet.{u}) : Prop := (∃ q : X, q.1 ∈ d) ∧ ∀ q : X, q.1 ∈ d → ∃ r : X, r.1 ∈ d ∧ q.1 ∈ r.1

/-- The first maximum is smaller. -/
def Mz (a b a' b' : ZFSet.{u}) : Prop := (a ∈ a' ∨ a ∈ b') ∧ (b ∈ a' ∨ b ∈ b')
/-- Gödel's order. -/
def Gz (a b a' b' : ZFSet.{u}) : Prop := Mz a b a' b' ∨ ¬ Mz a' b' a b ∧ (a ∈ a' ∨ a = a' ∧ b ∈ b')

def NumX (X : Set ZFSet.{u}) (d : ZFSet.{u}) (G : X) : Prop :=
  (∀ a : X, a.1 ∈ d → ∀ b : X, b.1 ∈ d → ∃ p : X, p.1 ∈ d ∧ LimX X p.1 ∧ ∃ q : X, q.1 = ZFSet.pair a.1 b.1 ∧ ZFSet.pair q.1 p.1 ∈ G.1) ∧
  ∀ a b a' b' p p' q q' : X, q.1 = ZFSet.pair a.1 b.1 → q'.1 = ZFSet.pair a'.1 b'.1 → ZFSet.pair q.1 p.1 ∈ G.1 → ZFSet.pair q'.1 p'.1 ∈ G.1 →
    Gz a.1 b.1 a'.1 b'.1 → p.1 ∈ p'.1

/-- **X has a certificate that d is closed.** -/
def ClX (X : Set ZFSet.{u}) (d : ZFSet.{u}) : Prop := d.IsOrdinal ∧ LimX X d ∧ ∃ G : X, NumX X d G

/-- X has certificates that d is a closed limit of closed ordinals. -/
def LcX (X : Set ZFSet.{u}) (d : ZFSet.{u}) : Prop := ClX X d ∧ ∀ x : X, x.1 ∈ d → ∃ c : X, c.1 ∈ d ∧ x.1 ∈ c.1 ∧ ClX X c.1

/-! ### The formulas -/

section Formulas
variable {n : ℕ}

def limF (d : Fin n) : F n := and' (ex' fun q => mem' q d↟) (all' fun q => imp' (mem' q d↟) (ex' fun r => and' (mem' r d↟↟) (mem' q↟ r)))
def mzF (a b a' b' : Fin n) : F n := and' (or' (mem' a a') (mem' a b')) (or' (mem' b a') (mem' b b'))
def gzF (a b a' b' : Fin n) : F n := or' (mzF a b a' b') (and' (not' (mzF a' b' a b)) (or' (mem' a a') (and' (eq' a a') (mem' b b'))))
def numF₁ (d G : Fin n) : F n :=
  all' fun a => imp' (mem' a d↟) (all' fun b => imp' (mem' b d↟↟) (ex' fun p => and' (mem' p d↟↟↟) (and' (limF p)
    (ex' fun q => and' (pairF q a↟↟↟ b↟↟) (atF G↟↟↟↟ q p↟)))))
def numF₂ (G : Fin n) : F n :=
  all' fun a => all' fun b => all' fun a' => all' fun b' => all' fun p => all' fun p' => all' fun q => all' fun q' =>
    imp' (pairF q↟ a↟↟↟↟↟↟↟ b↟↟↟↟↟↟) (imp' (pairF q' a'↟↟↟↟↟ b'↟↟↟↟) (imp' (atF G↟↟↟↟↟↟↟↟ q↟ p↟↟↟) (imp' (atF G↟↟↟↟↟↟↟↟ q' p'↟↟)
      (imp' (gzF a↟↟↟↟↟↟↟ b↟↟↟↟↟↟ a'↟↟↟↟↟ b'↟↟↟↟) (mem' p↟↟↟ p'↟↟)))))
def clF (d : Fin n) : F n := and' (ordF d) (and' (limF d) (ex' fun G => and' (numF₁ d↟ G) (numF₂ G)))
def lcF (d : Fin n) : F n := and' (clF d) (all' fun x => imp' (mem' x d↟) (ex' fun c => and' (mem' c d↟↟) (and' (mem' x↟ c) (clF c))))

variable {V X : Set ZFSet.{u}}

theorem in_and (φ ψ : F n) (v : Fin n → X) : In' V X (and' φ ψ) v ↔ In' V X φ v ∧ In' V X ψ v := tr_and _ _ _ _ _
theorem in_or (φ ψ : F n) (v : Fin n → X) : In' V X (or' φ ψ) v ↔ In' V X φ v ∨ In' V X ψ v := tr_or _ _ _ _ _
theorem in_imp (φ ψ : F n) (v : Fin n → X) : In' V X (imp' φ ψ) v ↔ (In' V X φ v → In' V X ψ v) := Iff.rfl
theorem in_not (φ : F n) (v : Fin n → X) : In' V X (not' φ) v ↔ ¬ In' V X φ v := Iff.rfl
theorem in_mem (i j : Fin n) (v : Fin n → X) : In' V X (mem' i j) v ↔ (v i).1 ∈ (v j).1 := Iff.rfl
theorem in_eq (i j : Fin n) (v : Fin n → X) : In' V X (eq' i j) v ↔ (v i).1 = (v j).1 := Subtype.ext_iff
theorem in_all (φ : Fin (n+1) → F (n+1)) (v : Fin n → X) : In' V X (all' φ) v ↔ ∀ y, In' V X (φ (Fin.last n)) (Fin.snoc v y) := tr_all _ _ _ _
theorem in_ex (φ : Fin (n+1) → F (n+1)) (v : Fin n → X) : In' V X (ex' φ) v ↔ ∃ y, In' V X (φ (Fin.last n)) (Fin.snoc v y) := tr_ex _ _ _ _

theorem tr_limF (d : Fin n) (v : Fin n → X) : In' V X (limF d) v ↔ LimX X (v d).1 := by
  simp only [limF, LimX, in_and, in_ex, in_all, in_imp, in_mem, Fin.snoc_last, Fin.snoc_castSucc]
theorem tr_gzF (a b a' b' : Fin n) (v : Fin n → X) : In' V X (gzF a b a' b') v ↔ Gz (v a).1 (v b).1 (v a').1 (v b').1 := by
  simp only [gzF, mzF, Gz, Mz, in_and, in_or, in_not, in_mem, in_eq]
theorem tr_numF₁ (t : Trans' X) (d G : Fin n) (v : Fin n → X) : In' V X (numF₁ d G) v ↔
    ∀ a : X, a.1 ∈ (v d).1 → ∀ b : X, b.1 ∈ (v d).1 → ∃ p : X, p.1 ∈ (v d).1 ∧ LimX X p.1 ∧ ∃ q : X, q.1 = ZFSet.pair a.1 b.1 ∧ ZFSet.pair q.1 p.1 ∈ (v G).1 := by
  simp only [numF₁, in_and, in_ex, in_all, in_imp, in_mem, tr_limF, tr_pairF t, tr_atF t, Fin.snoc_last, Fin.snoc_castSucc]
theorem tr_numF₂ (t : Trans' X) (G : Fin n) (v : Fin n → X) : In' V X (numF₂ G) v ↔
    ∀ a b a' b' p p' q q' : X, q.1 = ZFSet.pair a.1 b.1 → q'.1 = ZFSet.pair a'.1 b'.1 → ZFSet.pair q.1 p.1 ∈ (v G).1 → ZFSet.pair q'.1 p'.1 ∈ (v G).1 →
      Gz a.1 b.1 a'.1 b'.1 → p.1 ∈ p'.1 := by
  simp only [numF₂, in_all, in_imp, in_mem, tr_gzF, tr_pairF t, tr_atF t, Fin.snoc_last, Fin.snoc_castSucc]
theorem tr_clF (t : Trans' X) (d : Fin n) (v : Fin n → X) : In' V X (clF d) v ↔ ClX X (v d).1 := by
  simp only [clF, ClX, NumX, in_and, in_ex, tr_ordF t, tr_limF, tr_numF₁ t, tr_numF₂ t, Fin.snoc_last, Fin.snoc_castSucc]
theorem tr_lcF (t : Trans' X) (d : Fin n) (v : Fin n → X) : In' V X (lcF d) v ↔ LcX X (v d).1 := by
  simp only [lcF, LcX, in_and, in_ex, in_all, in_imp, in_mem, tr_clF t, Fin.snoc_last, Fin.snoc_castSucc]

end Formulas

/-! ### Certificates are right -/

section Sound
variable {X : Set ZFSet.{u}} (t : Trans' X)

theorem zmem {a b : Ordinal.{u}} : a.toZFSet ∈ b.toZFSet ↔ a < b := Ordinal.toZFSet_mem_toZFSet_iff

theorem gz_iff {a b a' b' : Ordinal.{u}} : Gz a.toZFSet b.toZFSet a'.toZFSet b'.toZFSet ↔ Ged a b a' b' := by
  simp only [Gz, Mz, Ged, ML, zmem, Ordinal.toZFSet_injective.eq_iff]

include t in
theorem ord_in {o : Ordinal.{u}} (ho : o.toZFSet ∈ X) {a : Ordinal.{u}} (h : a < o) : a.toZFSet ∈ X := t _ ho _ (zmem.mpr h)

theorem lim_of {o : Ordinal.{u}} (h : ∃ q < o, True) (k : ∀ q < o, ∃ r < o, q < r) : Lim o := by
  change Der 1 o
  simp only [Der]
  obtain ⟨q, hq, -⟩ := h
  exact ⟨⟨q, hq⟩, fun y hy => by obtain ⟨z, h1, h2⟩ := k y hy; exact ⟨z, h1, h2, y, h2⟩⟩

include t in
theorem limX_iff {o : Ordinal.{u}} (ho : o.toZFSet ∈ X) : LimX X o.toZFSet ↔ Lim o := by
  constructor
  · rintro ⟨⟨q, hq⟩, k⟩
    obtain ⟨q', h1, -⟩ := Ordinal.mem_toZFSet_iff.mp hq
    refine lim_of ⟨q', h1, trivial⟩ fun q hq => ?_
    obtain ⟨r, h1, h2⟩ := k ⟨q.toZFSet, ord_in t ho hq⟩ (zmem.mpr hq)
    obtain ⟨r', h3, h4⟩ := Ordinal.mem_toZFSet_iff.mp h1
    have h2 : q.toZFSet ∈ r.1 := h2
    rw [← h4] at h2
    exact ⟨r', h3, zmem.mp h2⟩
  · intro l
    have p : 0 < o := pos_iff_ne_zero.mpr ((lim_iff o).mp l).1
    refine ⟨⟨⟨(0 : Ordinal.{u}).toZFSet, ord_in t ho p⟩, zmem.mpr p⟩, fun ⟨q, _⟩ hq => ?_⟩
    obtain ⟨q', h1, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hq
    have h2 : q' + 1 < o := by simpa using lim_add l h1 1
    exact ⟨⟨(q'+1).toZFSet, ord_in t ho h2⟩, zmem.mpr h2, zmem.mpr (lt_add_of_pos_right _ one_pos)⟩

include t in
/-- **If X has a certificate for d, then d is a closed ordinal.** -/
theorem ClX.closed {d : ZFSet.{u}} (hd : d ∈ X) (h : ClX X d) : ∃ o : Ordinal.{u}, d = o.toZFSet ∧ Closed o := by
  obtain ⟨h1, h2, ⟨G, hG⟩, k1, k2⟩ := h
  obtain ⟨o, rfl⟩ : ∃ o : Ordinal.{u}, d = o.toZFSet := ⟨d.rank, h1.toZFSet_rank_eq.symm⟩
  refine ⟨o, rfl, (limX_iff t hd).mp h2, ?_⟩
  -- the numbering of the certificate
  have ex (p : Ordinal.{u} × Ordinal.{u}) (h1 : p.1 < o) (h2 : p.2 < o) : ∃ q < o, Lim q ∧
      ZFSet.pair (ZFSet.pair p.1.toZFSet p.2.toZFSet) q.toZFSet ∈ G := by
    obtain ⟨⟨q, hq⟩, e1, e2, ⟨r, hr⟩, e3, e4⟩ := k1 ⟨_, ord_in t hd h1⟩ (zmem.mpr h1) ⟨_, ord_in t hd h2⟩ (zmem.mpr h2)
    obtain ⟨q', e5, rfl⟩ := Ordinal.mem_toZFSet_iff.mp e1
    obtain rfl : r = _ := e3
    exact ⟨q', e5, (limX_iff t hq).mp e2, e4⟩
  have mono {p p' : Ordinal.{u} × Ordinal.{u}} (h1 : p.1 < o) (h2 : p.2 < o) (h1' : p'.1 < o) (h2' : p'.2 < o) {q q' : Ordinal.{u}} (hq : q < o) (hq' : q' < o)
      (e : ZFSet.pair (ZFSet.pair p.1.toZFSet p.2.toZFSet) q.toZFSet ∈ G) (e' : ZFSet.pair (ZFSet.pair p'.1.toZFSet p'.2.toZFSet) q'.toZFSet ∈ G)
      (l : key p < key p') : q < q' := by
    have fst {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ G) : a ∈ X := by
      have := t _ hG _ h
      refine t {a} (t _ this _ (by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl)) _ (ZFSet.mem_singleton.mpr rfl)
    exact zmem.mp (k2 ⟨_, ord_in t hd h1⟩ ⟨_, ord_in t hd h2⟩ ⟨_, ord_in t hd h1'⟩ ⟨_, ord_in t hd h2'⟩ ⟨_, ord_in t hd hq⟩ ⟨_, ord_in t hd hq'⟩
      ⟨_, fst e⟩ ⟨_, fst e'⟩ rfl rfl e e' (gz_iff.mpr ((key_lt _ _).mp l)))
  -- the true number is at most the number of the certificate
  have low (p : Ordinal.{u} × Ordinal.{u}) : ∀ (h1 : p.1 < o) (h2 : p.2 < o) (q : Ordinal.{u}), q < o → Lim q →
      ZFSet.pair (ZFSet.pair p.1.toZFSet p.2.toZFSet) q.toZFSet ∈ G → ∃ m ≤ q, Lim m ∧ g m = p := by
    induction p using key_wf.induction with
    | h p ih =>
    intro h1 h2 q hq lq e
    rcases lt_trichotomy (key (g q)) (key p) with l | l | l
    · have b1 := (g_le q).1.trans_lt hq
      have b2 := (g_le q).2.trans_lt hq
      obtain ⟨q', e1, e2, e3⟩ := ex _ b1 b2
      obtain ⟨m, m1, m2, m3⟩ := ih (g q) l b1 b2 q' e1 e2 e3
      have : m = q := g_inj m2 lq m3
      exact absurd (mono b1 b2 h1 h2 e1 hq e3 e l) (not_lt.mpr (this ▸ m1))
    · exact ⟨q, le_rfl, lq, key_inj l⟩
    · obtain ⟨m, m1, m2, m3⟩ := g_min l
      exact ⟨m, m1.le, m2, m3⟩
  intro a ha b hb
  obtain ⟨q, q1, q2, q3⟩ := ex (a, b) ha hb
  obtain ⟨m, m1, m2, m3⟩ := low (a, b) ha hb q q1 q2 q3
  exact ⟨m, m1.trans_lt q1, m2, m3⟩

include t in
theorem LcX.limC {d : ZFSet.{u}} (hd : d ∈ X) (h : LcX X d) : ∃ o : Ordinal.{u}, d = o.toZFSet ∧ LimC o := by
  obtain ⟨o, rfl, h1⟩ := h.1.closed t hd
  refine ⟨o, rfl, h1, fun x hx => ?_⟩
  obtain ⟨⟨c, hc⟩, c1, c2, c3⟩ := h.2 ⟨_, ord_in t hd hx⟩ (zmem.mpr hx)
  obtain ⟨c, rfl, c4⟩ := c3.closed t hc
  exact ⟨c, zmem.mp c2, zmem.mp c1, c4⟩

end Sound

/-! ### Certificates in the levels -/

section Complete
variable {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) {σ : Ordinal.{u}} (hσ : Order.IsSuccLimit σ)
include hV hσ

/-- **A closed ordinal below a limit σ has a certificate in L_σ[V].** -/
theorem clX_lev {d : Ordinal.{u}} (hd : Closed d) (h : d < σ) : ClX (Lev V σ) d.toZFSet := by
  have t := lev_transitive (V := V) σ
  have hdσ : d.toZFSet ∈ Lev V σ := (ord_mem _ _).mpr h
  refine ⟨ZFSet.isOrdinal_toZFSet d, (limX_iff t hdσ).mpr hd.1, ?_⟩
  have h2 : d + 2 < σ := by
    have := hσ.succ_lt (hσ.succ_lt h)
    rwa [show Order.succ (Order.succ d) = d + 2 by rw [Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] ] at this
  let a := d + 2
  let N := low κ V
  have ta := lev_transitive (V := cls N) a
  have da : d ≤ a := le_self_add
  have LD := hd.limit
  -- the graph of the numbering, over the level a
  have D := dt_dl (N := N) hd (le_refl a) (Q := fun v : Fin 3 → Iio d => (v 2).1 = pr (v 0).1 (v 1).1)
      (Dt.eq (.proj 2 fun _ => rfl) (Fnc.pr hd (.proj 0 fun _ => rfl) (.proj 1 fun _ => rfl)))
  let P (z : ZFSet.{u}) : Prop := ∃ x < d, ∃ y < d, z = ZFSet.pair (ZFSet.pair x.toZFSet y.toZFSet) (pr x y).toZFSet
  have ordd {x : Ordinal.{u}} (hx : x < d) : x.toZFSet ∈ Lev (cls N) d := (ord_mem _ _).mpr hx
  have DP : Dl (cls N) (Lev (cls N) a) 1 fun v => P (v 0).1 := by
    refine (Df.exN (n := 1) (k := 4) (R := fun v => (v 0).1 = ZFSet.pair (v 4).1 (v 3).1 ∧ (v 4).1 = ZFSet.pair (v 1).1 (v 2).1 ∧
      ∃ w : Fin 3 → Iio d, (∀ i, (v (![1, 2, 3] i)).1 = (w i).1.toZFSet) ∧ (w 2).1 = pr (w 0).1 (w 1).1)
      ((Dl.pair ta _ _ _).and ((Dl.pair ta _ _ _).and (D.rename ![1, 2, 3])))).congr fun v => ?_
    constructor
    · rintro ⟨x, hx, y, hy, e⟩
      have h3 := pair_lim LD (ordd hx) (ordd hy)
      have hp := hd.pr hx hy
      refine ⟨![⟨_, lev_mono da (ordd hx)⟩, ⟨_, lev_mono da (ordd hy)⟩, ⟨_, lev_mono da (ordd hp)⟩, ⟨_, lev_mono da h3⟩], e, rfl, ![⟨x, hx⟩, ⟨y, hy⟩, ⟨_, hp⟩], ?_, rfl⟩
      exact Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩
    · rintro ⟨x, e1, e2, w, e3, e4⟩
      refine ⟨(w 0).1, (w 0).2, (w 1).1, (w 1).2, ?_⟩
      have h0 : (x 0).1 = (w 0).1.toZFSet := e3 0
      have h1 : (x 1).1 = (w 1).1.toZFSet := e3 1
      have h2 : (x 2).1 = (w 2).1.toZFSet := e3 2
      have e1 : (v 0).1 = ZFSet.pair (x 3).1 (x 2).1 := e1
      have e2 : (x 3).1 = ZFSet.pair (x 0).1 (x 1).1 := e2
      rw [e1, e2, h0, h1, h2, e4]
  obtain ⟨G, hG, kG⟩ := Dl.cut (Q := P) DP
  rw [lev_low hV] at hG
  have mem (z) : z ∈ G ↔ P z := (kG z).trans (and_iff_right_of_imp fun ⟨x, hx, y, hy, e⟩ =>
    e ▸ lev_mono da (pair_lim LD (pair_lim LD (ordd hx) (ordd hy)) (ordd (hd.pr hx hy))))
  have up {x : Ordinal.{u}} (hx : x < d) : x.toZFSet ∈ Lev V σ := (ord_mem _ _).mpr (hx.trans h)
  refine ⟨⟨G, lev_mono (hσ.succ_lt h2).le hG⟩, fun ⟨x, _⟩ hx ⟨y, _⟩ hy => ?_, fun x y x' y' p p' q q' e e' m m' l => ?_⟩
  · obtain ⟨x, hx', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨y, hy', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    replace hx := hx'
    replace hy := hy'
    have hp := hd.pr hx hy
    exact ⟨⟨_, up hp⟩, zmem.mpr hp, (limX_iff t (up hp)).mpr (lim_pr x y), ⟨_, pair_lim hσ (up hx) (up hy)⟩, rfl, (mem _).mpr ⟨x, hx, y, hy, rfl⟩⟩
  · obtain ⟨a1, -, a2, -, k⟩ := (mem _).mp m
    obtain ⟨b1, -, b2, -, k'⟩ := (mem _).mp m'
    rw [e] at k; rw [e'] at k'
    obtain ⟨k1, k2⟩ := ZFSet.pair_inj.mp k
    obtain ⟨k3, k4⟩ := ZFSet.pair_inj.mp k1
    obtain ⟨k1', k2'⟩ := ZFSet.pair_inj.mp k'
    obtain ⟨k3', k4'⟩ := ZFSet.pair_inj.mp k1'
    rw [k3, k4, k3', k4', gz_iff] at l
    rw [k2, k2', zmem]
    have gp (x y : Ordinal.{u}) : g (pr x y) = (x, y) := by
      have h1 := pi1_pr x y
      have h2 := pi2_pr x y
      rw [pi1, if_pos (lim_pr x y)] at h1
      rw [pi2, if_pos (lim_pr x y)] at h2
      exact Prod.ext h1 h2
    have l := (key_lt (a1, a2) (b1, b2)).mpr l
    rw [← gp a1 a2, ← gp b1 b2] at l
    refine not_le.mp fun c => ?_
    rcases c.lt_or_eq with c | c
    · exact lt_asymm l (g_mono (lim_pr b1 b2) c)
    · rw [c] at l; exact lt_irrefl _ l

/-- **A closed limit of closed ordinals below a limit σ has certificates in L_σ[V].** -/
theorem lcX_lev {d : Ordinal.{u}} (hd : LimC d) (h : d < σ) : LcX (Lev V σ) d.toZFSet := by
  refine ⟨clX_lev hV hσ hd.1 h, fun ⟨x, _⟩ hx => ?_⟩
  obtain ⟨x, h1, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  obtain ⟨c, c1, c2, c3⟩ := hd.2 x h1
  exact ⟨⟨_, (ord_mem _ _).mpr (c2.trans h)⟩, zmem.mpr c2, zmem.mpr c1, clX_lev hV hσ c3 (c2.trans h)⟩

end Complete
end Cert
end LogicUnity.CrossRepo.MainCoitPart

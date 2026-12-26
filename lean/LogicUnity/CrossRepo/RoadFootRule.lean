import LogicUnity.CrossRepo.RoadFootMix

/-!
# The rule for lists of bounds

One row, kinds 1, …, t, each with a bound: how many points a leaf of this kind may pass on the way to its copy (0, 1, …, or none).
**`start_eq`: if the last bound is at least 2 or none, the word 0 (t + 2) has exactly the size of F nested K times more, K the number of kinds with a
bound of at least 2.** So a bound 0 or 1 below a later one from 2 on does not count. `same_words` says it for plain words. From below this is
`RoadFootRankTable.below`; new is `upper`, which needs nothing of the last bound.

*Setting.* `u_1 < … < u_K` the kinds with a bound of at least 2 (*tops*); `ev k` is the number of tops below `k`, 0 counted as one (`Bk`). `lam` is the last top
below `t`. The target is the nested collapse seen from the top (`RoadFootRankUp.Fl`), terms and points as in `RoadFootMix`. A row `P j(X)` is
M ⊕ ω^(d_(ev j) E), `M` for `P`, `E` for `X` (`Ph`, `Ex`).

*Contents* (`Ex k`). Of a top: the row, seen from its level (`Rw`). Of any other kind: for each child its grade min(j, k) and the collapse, to the level `q k`
just below, of the row up to it. When a leaf becomes a point the grade falls, and this pays for the kinds that do not count.

*Seen from level k* (`Lw`): a value of the row, or a value in which something is known only by its collapse to a level ≥ k.
* `dn`, to a level above `k`: for leaves that a bound stops early (as in `RoadFootMix`).
* `ap` and `hd`, to level `k` itself: the beginning of the row may be a number, with the last child behind it. This is for bound 1. There a leaf passes a point
  that sees no more than its own level, and the copy has to be rebuilt from what this point sees of the beginning (`pay2`).

*A call* (`low_cm`, one induction on the number of copies for all levels): the new point is carried through the frames as a debt (`Im`, `im_free`) and paid
at the first frame that sees no more than its level, or at the end (`cm_free`, `cm_all`). Leaves above `lam`: as in `RoadFootMix`.
-/

namespace LogicUnity.CrossRepo.RoadFootRule
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds RoadFootReachCount Relation Ordinal LogicUnity.FoothillSystems
open RoadFootTwoAll (start start_step)
open RoadFootRankUp (Fl ex_fl)
open RoadFootMix (B G dG A bs nu gc pk eb Pt Cv Le Fa Gq Sf o1 oG kp kp_ge Sz sz_o ent fa_A Ld Big le_A le_g lt_A A_le A_lt nu_lt cv_d cv_d1 cv_d2 cv_o par_A par_bs par_nu
  par_gc pt_d dG_lo dG_hi z_fa ex_join le_in gq_d' gq_d cvz bs_lt par_pk big_pk big_eb big_gc gc_pk gc_gc s_lt_A)

/-- Kinds in blocks. Kind `u ≤ lam` is a *top* if it has a bound of at least 2; `ev k` counts the tops below `k`, with 0 among them: the level of
`k`. The kinds above `lam` have level `l + 1`; `t` is the last kind. -/
structure Bk (l lam t : ℕ) where
  ev : ℕ → ℕ
  tp : ℕ → Prop
  ev0 : ev 0 = 0
  tp0 : tp 0
  up : ∀ i, tp i → i ≤ lam → ev (i + 1) = ev i + 1
  st : ∀ i, ¬ tp i → i ≤ lam → ev (i + 1) = ev i
  la : ev lam = l
  tl : tp lam
  hi : ∀ j, lam < j → ev j = l + 1
  lt : lam < t
namespace Bk
variable {l lam t : ℕ} (b : Bk l lam t)
theorem one {i j} (h : i ≤ j) (hj : j ≤ lam + 1) : b.ev i ≤ b.ev j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    refine (ih (by omega)).trans ?_
    by_cases q : b.tp j
    · rw [b.up j q (by omega)]; omega
    · rw [b.st j q (by omega)]
theorem mono {i j} (h : i ≤ j) : b.ev i ≤ b.ev j := by
  rcases Nat.lt_or_ge lam j with q | q
  · rw [b.hi j q]
    rcases Nat.lt_or_ge lam i with r | r
    · rw [b.hi i r]
    · have := b.one r (by omega); rw [b.la] at this; omega
  · exact b.one h (by omega)
theorem lo {j} (h : j ≤ lam) : b.ev j ≤ l := (b.mono h).trans b.la.le
/-- Contents of a closed kind: not a top, or above `lam`. -/
def Co (k : ℕ) : Prop := lam < k ∨ ¬ b.tp k
theorem ev_pos {k} (h : 0 < k) : 0 < b.ev k := by
  have : b.ev 1 ≤ b.ev k := b.mono h
  rw [show (1 : ℕ) = 0 + 1 from rfl, b.up 0 b.tp0 (Nat.zero_le _), b.ev0] at this; omega
theorem Co.pos {k} (h : b.Co k) : 0 < k := by
  rcases h with h | h
  · omega
  · exact Nat.pos_of_ne_zero fun e => h (e ▸ b.tp0)
theorem Co.p {k} (h : b.Co k) : 0 < b.ev k := b.ev_pos h.pos
open Classical in
/-- The level to which rows are closed inside a point of kind `k`. -/
noncomputable def q (k : ℕ) : ℕ := if b.Co k then b.ev k - 1 else b.ev k
theorem q_co {k} (h : b.Co k) : b.q k + 1 = b.ev k := by rw [q, if_pos h]; have := h.p; omega
theorem q_tp {k} (h : ¬ b.Co k) : b.q k = b.ev k := by rw [q, if_neg h]
theorem q_hi {k} (h : lam < k) : b.q k = l := by have := b.q_co (.inl h); rw [b.hi k h] at this; omega
theorem q_su {i} (h : i ≤ lam) : b.ev (i + 1) = b.q i + 1 := by
  by_cases c : b.Co i
  · rw [b.q_co c]; exact b.st i (c.resolve_left (by omega)) h
  · rw [b.q_tp c]; exact b.up i (by by_contra r; exact c (.inr r)) h
theorem q_le (k) : b.q k ≤ l := by
  by_cases c : b.Co k
  · rcases Nat.lt_or_ge lam k with r | r
    · rw [b.q_hi r]
    · have := b.q_co c; have := b.lo r; omega
  · rw [b.q_tp c]; exact b.lo (by by_contra r; exact c (.inl (by omega)))
theorem q_lt {i j} (h : i < j) (hi : i ≤ lam) : b.q i < b.ev j := by have := b.q_su hi; have := b.mono (show i + 1 ≤ j from h); omega
theorem q_mono {i j} (h : i ≤ j) (hi : i ≤ lam) : b.q i ≤ b.q j := by
  rcases h.lt_or_eq with h | rfl
  · by_cases c : b.Co j
    · have := b.q_co c; have := b.q_lt h hi; omega
    · rw [b.q_tp c]; exact (b.q_lt h hi).le
  · exact le_rfl
theorem not_co {k} (h : ¬ b.Co k) : k ≤ lam := by by_contra r; exact h (.inl (by omega))
end Bk

section dom
variable {l lam t : ℕ} {E T : Type} [LinearOrder E] [LinearOrder T] {K : Col (Fn (l + 1)).D (Fin 2) E} {N : Fl K T}
/-- Rows seen from level `k`. `of`: a value of the row. `ap`: a last child behind a row that is itself only seen from level `k`. `dn`: a term
that holds the collapse, to a level above `k`, of such a term. `hd`: the same with level `k`; the row has become a number. -/
inductive Lw (t : ℕ) (p : B N → Prop) (a : ℕ → B N → Prop) : ℕ → B N → Prop
  | of {k Y Y'} (h : p Y) (g : Le l Y Y') : Lw t p a k Y'
  | ap {k Y Y'} (h : a k Y) (g : Le l Y Y') : Lw t p a k Y'
  | dn {k j x Y Y'} (c : k < j) (d : j ≤ l) (h : Lw t p a j Y) (e : Le l (eb t) x) (g : Le l (A x (dG j Y)) Y') : Lw t p a k Y'
  | hd {k x Y Y'} (c : k < l) (h : Lw t p a k Y) (e : Le l (eb t) x) (g : Le l (A x (dG k Y)) Y') : Lw t p a k Y'
variable (b : Bk l lam t)
open Classical in
variable (N) in
/-- `Ph`, its version without the smaller children at the end, `Ex` and `Ap`. -/
noncomputable def DE : F → (B N → Prop) × (B N → Prop) × (ℕ → B N → Prop) × (ℕ → B N → Prop)
  | nil => (fun Y => Le l (eb t) Y, fun _ => True,
      fun k E => if b.Co k then Le (l + 1) (eb k) E else Lw t (fun Y => Le l (eb t) Y) (fun _ _ => False) (b.q k) E, fun _ _ => False)
  | pt S j X =>
    let Q : B N → Prop := fun Y => ∃ M E, (DE S).1 M ∧ (lam < j → (DE X).2.1 M) ∧ (DE X).2.2.1 j E ∧ Le l (A M (dG (b.ev j) E)) Y
    let a : ℕ → B N → Prop := fun k Y => (j ≤ lam ∧ b.ev j ≤ k + 1) ∧ ∃ M E, Lw t (DE S).1 (DE S).2.2.2 k M ∧ (DE X).2.2.1 j E ∧ Le l (A M (dG (b.ev j) E)) Y
    (Q, fun Y => if j ≤ lam then (DE S).2.1 Y else Q Y, fun k E => if b.Co k then ∃ E0, (DE S).2.2.1 k E0 ∧
      (((j = t ∧ k = t) ∧ ∃ G, (DE X).2.2.1 j G ∧ Le (l + 1) (A E0 (dG (b.ev j) G)) E) ∨
       (¬ (j = t ∧ k = t) ∧ ∃ V, Lw t Q a (b.q k) V ∧ Le (l + 1) (A E0 (gc (min j k) (dG (b.q k) V)).g) E)) else Lw t Q a (b.q k) E, a)
variable (N) in
/-- The row `W` is dominated by `Y`. -/
def Ph (W : F) (Y : B N) : Prop := (DE N b W).1 Y
variable (N) in
def Dm (W : F) (Y : B N) : Prop := (DE N b W).2.1 Y
variable (N) in
/-- `Y` dominates `W` as contents of a point of kind `k`. -/
def Ex (k : ℕ) (W : F) (Y : B N) : Prop := (DE N b W).2.2.1 k Y
variable (N) in
def Ap (W : F) (k : ℕ) (Y : B N) : Prop := (DE N b W).2.2.2 k Y
variable (N) in
/-- The row `W`, seen from level `k`. -/
def Rw (W : F) (k : ℕ) (Y : B N) : Prop := Lw t (Ph N b W) (Ap N b W) k Y
variable {b}
theorem ap_pt {S j X k Y} : Ap N b (pt S j X) k Y ↔ (j ≤ lam ∧ b.ev j ≤ k + 1) ∧ ∃ M E, Rw N b S k M ∧ Ex N b j X E ∧ Le l (A M (dG (b.ev j) E)) Y := Iff.rfl
theorem ph_nil {Y} : Ph N b nil Y ↔ Le l (eb t) Y := Iff.rfl
theorem ph_pt {S j X Y} : Ph N b (pt S j X) Y ↔ ∃ M E, Ph N b S M ∧ (lam < j → Dm N b X M) ∧ Ex N b j X E ∧ Le l (A M (dG (b.ev j) E)) Y := Iff.rfl
theorem dm_lo {S j X Y} (h : j ≤ lam) : Dm N b (pt S j X) Y ↔ Dm N b S Y := iff_of_eq (if_pos h)
theorem dm_hi {S j X Y} (h : lam < j) : Dm N b (pt S j X) Y ↔ Ph N b (pt S j X) Y := iff_of_eq (if_neg (by omega))
theorem ex_tp {k W Y} (h : ¬ b.Co k) : Ex N b k W Y ↔ Rw N b W (b.q k) Y := by
  cases W with
  | nil => exact iff_of_eq (if_neg h)
  | pt S j X => exact iff_of_eq (if_neg h)
theorem ex_nc {k Y} (h : b.Co k) : Ex N b k nil Y ↔ Le (l + 1) (eb k) Y := iff_of_eq (if_pos h)
theorem ex_co {k S j X Y} (h : b.Co k) : Ex N b k (pt S j X) Y ↔ ∃ E0, Ex N b k S E0 ∧
    (((j = t ∧ k = t) ∧ ∃ G, Ex N b j X G ∧ Le (l + 1) (A E0 (dG (b.ev j) G)) Y) ∨
     (¬ (j = t ∧ k = t) ∧ ∃ V, Rw N b (pt S j X) (b.q k) V ∧ Le (l + 1) (A E0 (gc (min j k) (dG (b.q k) V)).g) Y)) := iff_of_eq (if_pos h)
theorem Ph.up {W Y Y'} (h : Ph N b W Y) (g : Le l Y Y') : Ph N b W Y' := by
  cases W with
  | nil => exact Le.trans (ph_nil.1 h) g
  | pt S j X => obtain ⟨M, E, a, b, c, d⟩ := ph_pt.1 h; exact ph_pt.2 ⟨M, E, a, b, c, d.trans g⟩
theorem Dm.up {W Y Y'} (h : Dm N b W Y) (g : Le l Y Y') : Dm N b W Y' := by
  induction W with
  | nil => trivial
  | pt S j X ih _ =>
    rcases Nat.lt_or_ge lam j with q | q
    · exact (dm_hi q).2 (((dm_hi q).1 h).up g)
    · exact (dm_lo q).2 (ih ((dm_lo q).1 h))
theorem Rw.top {W Y} : Rw N b W l Y ↔ Ph N b W Y := by
  constructor
  · intro h
    induction W generalizing Y with
    | nil =>
      cases h with
      | of h g => exact h.up g
      | ap h g => exact h.elim
      | dn c d h e g => omega
      | hd c h e g => omega
    | pt S j X i1 _ =>
      cases h with
      | of h g => exact h.up g
      | ap h g =>
        obtain ⟨⟨c, _⟩, M, E1, a, e, d⟩ := ap_pt.1 h
        exact ph_pt.2 ⟨M, E1, i1 a, fun q => by omega, e, d.trans g⟩
      | dn c d h e g => omega
      | hd c h e g => omega
  · exact fun h => .of h (.refl _)
/-- Contents of kinds above `lam`. -/
theorem ex_nil {k Y} (h : lam < k) : Ex N b k nil Y ↔ Le (l + 1) (eb k) Y := ex_nc (.inl h)
theorem ex_hi {k S j X Y} (h : lam < k) : Ex N b k (pt S j X) Y ↔ ∃ E0, Ex N b k S E0 ∧
    (((j = t ∧ k = t) ∧ ∃ G, Ex N b j X G ∧ Le (l + 1) (A E0 (dG (b.ev j) G)) Y) ∨
     (¬ (j = t ∧ k = t) ∧ ∃ V, Ph N b (pt S j X) V ∧ Le (l + 1) (A E0 (gc (min j k) (dG l V)).g) Y)) := by
  rw [ex_co (.inl h), b.q_hi h]; simp only [Rw.top]
theorem hiG (E' : B N) {j} (h : lam < j) : dG (b.ev j) E' = E'.g := dG_hi _ (by rw [b.hi j h]; omega)
theorem Ph.left {S j X Y} (h : Ph N b (pt S j X) Y) : Ph N b S Y := by
  obtain ⟨M, E, a, _, _, d⟩ := ph_pt.1 h; exact a.up ((le_A _ _).trans d)
theorem Ph.dm {W Y} (h : Ph N b W Y) : Dm N b W Y := by
  induction W with
  | nil => trivial
  | pt S j X ih _ =>
    rcases Nat.lt_or_ge lam j with q | q
    · exact (dm_hi q).2 h
    · exact (dm_lo q).2 (ih h.left)
theorem Ph.eb {W Y} (h : Ph N b W Y) : Le l (eb t) Y := by
  induction W with
  | nil => exact h
  | pt S j X ih _ => exact ih h.left
theorem Rw.eb {W} : ∀ {k Y}, Rw N b W k Y → Le l (eb t) Y := by
  induction W with
  | nil =>
    intro k Y h
    cases h with
    | of h g => exact h.eb.trans g
    | ap h g => exact h.elim
    | dn c d h e g => exact e.trans ((le_A _ _).trans g)
    | hd c h e g => exact e.trans ((le_A _ _).trans g)
  | pt S j X ih _ =>
    intro k Y h
    cases h with
    | of h g => exact h.eb.trans g
    | ap h g => obtain ⟨_, M, _, a, _, d⟩ := ap_pt.1 h; exact (ih a).trans ((le_A _ _).trans (d.trans g))
    | dn c d h e g => exact e.trans ((le_A _ _).trans g)
    | hd c h e g => exact e.trans ((le_A _ _).trans g)
theorem Lw.up {p : B N → Prop} {a k Y Y'} (h : Lw t p a k Y) (g : Le l Y Y') : Lw t p a k Y' := by
  cases h with
  | of h g' => exact .of h (g'.trans g)
  | ap h g' => exact .ap h (g'.trans g)
  | dn c d h e g' => exact .dn c d h e (g'.trans g)
  | hd c h e g' => exact .hd c h e (g'.trans g)
theorem kp_le (k) : kp l k ≤ l + 1 := by unfold kp; split_ifs <;> omega
theorem _root_.LogicUnity.CrossRepo.RoadFootMix.Le.wk1 {x y : B N} (h : Le (l + 1) x y) : Le l x y := RoadFootMix.Le.wk h (Nat.le_succ l)
variable (b) in
/-- Rows fall, up to the points of `z`. -/
structure Rf (z : G N) (R' R : F) : Prop where
  c : ∀ Y, Ph N b R Y → ∃ Y', Ph N b R' Y' ∧ Fa l z Y' Y
  a : ∀ k Y, Ap N b R k Y → ∃ Y', Rw N b R' k Y' ∧ Fa l z Y' Y
theorem Rf.im {z : G N} {R' R} (H : Rf b z R' R) {k Y} (h : Rw N b R k Y) :
    (∀ j, k ≤ j → j ≤ l → Sz z j) → ∃ Y', Rw N b R' k Y' ∧ Fa l z Y' Y := by
  induction h with
  | of h g => intro _; obtain ⟨Y', a, f⟩ := H.c _ h; exact ⟨Y', .of a (.refl _), f.le g⟩
  | ap h g => intro _; obtain ⟨Y', a, f⟩ := H.a _ _ h; exact ⟨Y', a, f.le g⟩
  | @dn k j x Y Y1 c d h e g ih =>
    intro hz
    obtain ⟨Y', a, f⟩ := ih fun j' q => hz j' (by omega)
    exact ⟨A x (dG j Y'), .dn c d a e (.refl _), ((ent (hz j c.le d) (by rw [kp, if_pos d]; exact f)).fa x).le g⟩
  | @hd k x Y Y1 c h e g ih =>
    intro hz
    obtain ⟨Y', a, f⟩ := ih hz
    exact ⟨A x (dG k Y'), .hd c a e (.refl _), ((ent (hz k le_rfl c.le) (by rw [kp, if_pos c.le]; exact f)).fa x).le g⟩
theorem ph_left (S j X) : Rf b (N := N) oG S (pt S j X) := by
  refine ⟨fun Y hY => ?_, fun k Y hY => ?_⟩
  · obtain ⟨M, E, a, _, _, d⟩ := ph_pt.1 hY; exact ⟨M, a, (fa_A _ _).le d⟩
  · obtain ⟨_, M, E, a, _, d⟩ := ap_pt.1 hY; exact ⟨M, a, (fa_A _ _).le d⟩
/-- The outermost step is not `hd`. -/
def Nh (b : Bk l lam t) (N : Fl K T) (W : F) (k : ℕ) (Y : B N) : Prop := (∃ Y0, Ph N b W Y0 ∧ Le l Y0 Y) ∨ (∃ Y0, Ap N b W k Y0 ∧ Le l Y0 Y) ∨
  ∃ j x Y0, k < j ∧ j ≤ l ∧ Rw N b W j Y0 ∧ Le l (eb t) x ∧ Le l (A x (dG j Y0)) Y
theorem Nh.rw {W k Y} (h : Nh b N W k Y) : Rw N b W k Y := by
  rcases h with ⟨Y0, a, g⟩ | ⟨Y0, a, g⟩ | ⟨j, x, Y0, c, d, a, e, g⟩
  exacts [.of a g, .ap a g, .dn c d a e g]
theorem Rf.nh {z : G N} {R' R} (H : Rf b z R' R) {k Y} (h : Nh b N R k Y) (hz : ∀ j, k < j → j ≤ l → Sz z j) : ∃ Y', Rw N b R' k Y' ∧ Fa l z Y' Y := by
  rcases h with ⟨Y0, a, g⟩ | ⟨Y0, a, g⟩ | ⟨j, x, Y0, c, d, a, e, g⟩
  · obtain ⟨Y', a, f⟩ := H.c _ a; exact ⟨Y', .of a (.refl _), f.le g⟩
  · obtain ⟨Y', a, f⟩ := H.a _ _ a; exact ⟨Y', a, f.le g⟩
  · obtain ⟨Y', a, f⟩ := H.im a fun j' q => hz j' (by omega)
    exact ⟨A x (dG j Y'), .dn c d a e (.refl _), ((ent (hz j c d) (by rw [kp, if_pos d]; exact f)).fa x).le g⟩
/-- Without the last child. -/
theorem co_left {k S j X Y} (hk : b.Co k) (h : Ex N b k (pt S j X) Y) : ∃ Y', Ex N b k S Y' ∧ Fa (l + 1) oG Y' Y := by
  obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, V, c, d⟩⟩ := (ex_co hk).1 h
  · exact ⟨E0, a, (fa_A _ _).le d⟩
  · exact ⟨E0, a, (fa_A _ _).le d⟩
theorem Ex.eb {k W Y} (hk : lam < k) (h : Ex N b k W Y) : Le (l + 1) (eb k) Y := by
  induction W generalizing Y with
  | nil => exact (ex_nil hk).1 h
  | pt S j X ih _ =>
    obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi hk).1 h
    · exact (ih a).trans ((le_A _ _).trans d)
    · exact (ih a).trans ((le_A _ _).trans d)

/-! ## Frames -/
/-- Rows closed to level `k` fall. -/
def Qf (b : Bk l lam t) (z : G N) (k : ℕ) (R' R : F) : Prop := ∀ V, Rw N b R k V → ∃ V', Rw N b R' k V' ∧ Sf z (dG k V') (dG k V)
/-- What a call gives inside the frames that it passes, seen from the kinds in `H`: everything falls, up to the points of `z`. -/
structure Im (b : Bk l lam t) (H : ℕ → Prop) (z : G N) (R' R : F) : Prop where
  c : Rf b z R' R
  x : ∀ k, H k → b.Co k → ∀ E, Ex N b k R E → ∃ E', Ex N b k R' E' ∧ Fa (l + 1) z E' E
  d : ∀ M, Dm N b R M → Dm N b R' (A M z)
variable {H : ℕ → Prop}
theorem _root_.LogicUnity.CrossRepo.RoadFootMix.Fa.kp {q z} {x y : B N} (h : Fa (l + 1) z x y) (hq : q ≤ l + 1) : Fa q z x y := RoadFootMix.Fa.wk h hq
theorem Im.ex {z R' R} (h : Im b H (N := N) z R' R) {j} (hj : H j) (hz : ∀ k, b.ev j ≤ k → k ≤ l → Sz z k) :
    ∀ E, Ex N b j R E → ∃ E', Ex N b j R' E' ∧ Fa (RoadFootMix.kp l (b.ev j)) z E' E := by
  intro E hE
  by_cases q : b.Co j
  · obtain ⟨E', a, f⟩ := h.x j hj q E hE; exact ⟨E', a, f.kp (kp_le _)⟩
  · obtain ⟨E', a, f⟩ := h.c.im ((ex_tp q).1 hE) (by rw [b.q_tp q]; exact hz)
    refine ⟨E', (ex_tp q).2 a, ?_⟩
    rw [RoadFootMix.kp, if_pos (b.lo (b.not_co q))]; exact f
/-- The step for one frame. Rows as such: -/
theorem Im.ph {z R' R} (h : Im b H (N := N) z R' R) (P) {j} (hj : H j) (hz : ∀ k, b.ev j ≤ k → k ≤ l → Sz z k) (hz' : Sz z (b.ev j)) :
    Rf b z (pt P j R') (pt P j R) := by
  refine ⟨fun Y hY => ?_, fun k Y hY => ?_⟩
  · obtain ⟨M, E, a, c0, c, d⟩ := ph_pt.1 hY
    obtain ⟨E', c', f⟩ := h.ex hj hz E c
    refine ⟨A (A M z) (dG (b.ev j) E'), ph_pt.2 ⟨A M z, E', a.up (le_A _ _), fun q => h.d M (c0 q), c', .refl _⟩, ?_⟩
    exact ((ent hz' f).fa2 (z_fa (hz'.1 E))).le d
  · obtain ⟨u, M, E, a, c, d⟩ := ap_pt.1 hY
    obtain ⟨E', c', f⟩ := h.ex hj hz E c
    exact ⟨_, .ap (ap_pt.2 ⟨u, M, E', a, c', .refl _⟩) (.refl _), ((ent hz' f).fa M).le d⟩
theorem Im.up {z R' R} (h : Im b H (N := N) z R' R) (P) {j} (hj : H j) (hz : ∀ k, b.ev j ≤ k → k ≤ l → Sz z k) (hz' : Sz z (b.ev j))
    (hC : ∀ k, H k → b.Co k → Qf b z (b.q k) (pt P j R') (pt P j R)) : Im b H z (pt P j R') (pt P j R) := by
  refine ⟨h.ph P hj hz hz', fun k hk q E hE => ?_, fun M hM => ?_⟩
  · obtain ⟨E0, a, ⟨b0, G, c, d⟩ | ⟨b0, V, c, d⟩⟩ := (ex_co q).1 hE
    · obtain ⟨G', c', f⟩ := h.ex hj hz G c
      exact ⟨_, (ex_co q).2 ⟨E0, a, .inl ⟨b0, G', c', .refl _⟩⟩, ((ent hz' f).fa E0).le d⟩
    · obtain ⟨V', c', f⟩ := hC k hk q V c
      exact ⟨_, (ex_co q).2 ⟨E0, a, .inr ⟨b0, V', c', .refl _⟩⟩, ((f.gc _).fa E0).le d⟩
  · rcases Nat.lt_or_ge lam j with q | q
    · obtain ⟨M', a, b0⟩ := (h.ph P hj hz hz').c M ((dm_hi q).1 hM)
      exact (dm_hi q).2 (a.up b0.join)
    · exact (dm_lo q).2 (((dm_lo q).1 hM).up (le_A _ _))
theorem Qf.of {z : G N} {R' R} {k} (hk : k ≤ l) (hc : Rf b z R' R) (hz : ∀ j, k ≤ j → j ≤ l → Sz z j) : Qf b z k R' R := fun V hV => by
  obtain ⟨V', a, f⟩ := hc.im hV hz
  exact ⟨V', a, ent (hz k le_rfl hk) (by rw [RoadFootMix.kp, if_pos hk]; exact f)⟩
theorem Im.upo {R' R} (h : Im b (fun _ => True) (N := N) oG R' R) (P j) : Im b (fun _ => True) (N := N) oG (pt P j R') (pt P j R) :=
  h.up P trivial (fun _ _ _ => sz_o _) (sz_o _) fun _ _ _ => .of (b.q_le _) (h.ph P trivial (fun _ _ _ => sz_o _) (sz_o _)) fun _ _ _ => sz_o _
theorem Im.plug (A' : Ctx) : ∀ {R' R}, Im b (fun _ => True) (N := N) oG R' R → Im b (fun _ => True) (N := N) oG (plug A' R') (plug A' R) := by
  induction A' with
  | nil => exact fun h => h
  | cons f A' ih => exact fun h => ih (h.upo f.1 f.2)
/-- A call that closes at kind `i`. -/
def Cl (b : Bk l lam t) (N : Fl K T) (i : ℕ) (R' R : F) : Prop := ∀ k ≤ i, ∀ Y, Ex N b k R Y → ∃ Y', Ex N b k R' Y' ∧ Sf oG (dG (b.ev k) Y') (dG (b.ev k) Y)
theorem Im.cl {R' R} (h : Im b (fun _ => True) (N := N) oG R' R) : Cl b N 0 R' R := fun k hk Y hY => by
  obtain ⟨Y', a, f⟩ := h.ex trivial (fun _ _ _ => sz_o _) Y hY; exact ⟨Y', a, ent (sz_o _) f⟩
theorem Cl.up {i R' R} (h : Cl b N i R' R) (hi : i ≤ lam) (P) {j} (hj : j ≤ i) : Im b (fun _ => True) (N := N) oG (pt P j R') (pt P j R) := by
  have hj' : j ≤ lam := hj.trans hi
  have ha : Rf b (N := N) oG (pt P j R') (pt P j R) := by
    refine ⟨fun Y hY => ?_, fun k Y hY => ?_⟩
    · obtain ⟨M, E, a, _, c, d⟩ := ph_pt.1 hY
      obtain ⟨E', c', f⟩ := h j hj E c
      exact ⟨_, ph_pt.2 ⟨M, E', a, fun q => by omega, c', .refl _⟩, (f.fa M).le d⟩
    · obtain ⟨u, M, E, a, c, d⟩ := ap_pt.1 hY
      obtain ⟨E', c', f⟩ := h j hj E c
      exact ⟨_, .ap (ap_pt.2 ⟨u, M, E', a, c', .refl _⟩) (.refl _), (f.fa M).le d⟩
  refine ⟨ha, fun k _ q E hE => ?_, fun M hM => (dm_lo hj').2 (((dm_lo hj').1 hM).up (le_A _ _))⟩
  obtain ⟨E0, a, ⟨b0, _⟩ | ⟨b0, V, c, d⟩⟩ := (ex_co q).1 hE
  · have := b.lt; omega
  · obtain ⟨V', c', f⟩ := Qf.of (b.q_le k) ha (fun _ _ _ => sz_o _) V c
    exact ⟨_, (ex_co q).2 ⟨E0, a, .inr ⟨b0, V', c', .refl _⟩⟩, ((f.gc _).fa E0).le d⟩

/-! ## A leaf of kind 0 -/
theorem left_im (S X) {j} (hj : j ≤ lam) : Im b (fun _ => True) (N := N) oG S (pt S j X) :=
  ⟨ph_left S j X, fun _ _ q _ hE => co_left q hE, fun M hM => ((dm_lo hj).1 hM).up (le_A _ _)⟩
theorem zero_im (P j S n) : Im b (fun _ => True) (N := N) oG (rep P j S n) (pt P j (pt S 0 nil)) := by
  have lz : (0 : ℕ) ≤ lam := Nat.zero_le _
  have en : ∀ E, Ex N b j (pt S 0 nil) E → ∃ E', Ex N b j S E' ∧ Sf oG (dG (b.ev j) E') (dG (b.ev j) E) := fun E hE => by
    obtain ⟨E', a, f⟩ := (left_im S nil lz).ex trivial (fun _ _ _ => sz_o _) E hE; exact ⟨E', a, ent (sz_o _) f⟩
  have ha : ∀ n, Rf b (N := N) oG (rep P j S n) (pt P j (pt S 0 nil)) := by
    intro n
    refine ⟨fun Y hY => ?_, fun k Y hY => ?_⟩
    swap
    · obtain ⟨u, M, E, a, c, d⟩ := ap_pt.1 hY
      obtain ⟨E', c', f⟩ := en E c
      have : ∃ Y', Rw N b (rep P j S n) k Y' ∧ Fa l oG Y' (A M (dG (b.ev j) E)) := by
        clear hY d
        induction n with
        | zero => exact ⟨_, .ap (ap_pt.2 ⟨u, M, E', a, c', .refl _⟩) (.refl _), f.fa M⟩
        | succ n ih => obtain ⟨Y', h1, h2⟩ := ih; exact ⟨_, .ap (ap_pt.2 ⟨u, Y', E', h1, c', .refl _⟩) (.refl _), f.fa2 h2⟩
      obtain ⟨Y', h1, h2⟩ := this
      exact ⟨Y', h1, h2.le d⟩
    obtain ⟨M, E, a, c0, c, d⟩ := ph_pt.1 hY
    obtain ⟨E', c', f⟩ := en E c
    have b' : lam < j → Dm N b S M := fun q => (dm_lo lz).1 (c0 q)
    have : ∃ Y', Ph N b (rep P j S n) Y' ∧ Fa l oG Y' (A M (dG (b.ev j) E)) ∧ Le l M Y' := by
      clear hY d
      induction n with
      | zero => exact ⟨_, ph_pt.2 ⟨M, E', a, b', c', .refl _⟩, f.fa M, le_A _ _⟩
      | succ n ih =>
        obtain ⟨Y', h1, h2, h3⟩ := ih
        exact ⟨_, ph_pt.2 ⟨Y', E', h1, fun q => (b' q).up h3, c', .refl _⟩, f.fa2 h2, h3.trans (le_A _ _)⟩
    obtain ⟨Y', h1, h2, _⟩ := this
    exact ⟨Y', h1, h2.le d⟩
  refine ⟨ha n, fun k _ q E hE => ?_, fun M hM => ?_⟩
  · obtain ⟨E0, a, ⟨b0, G, c, d⟩ | ⟨b0, V, c, d⟩⟩ := (ex_co q).1 hE
    · obtain ⟨G', c', f⟩ := en G c
      have : ∃ Y', Ex N b k (rep P j S n) Y' ∧ Fa (l + 1) oG Y' (A E0 (dG (b.ev j) G)) := by
        clear hE d ha
        induction n with
        | zero => exact ⟨_, (ex_co q).2 ⟨E0, a, .inl ⟨b0, G', c', .refl _⟩⟩, f.fa E0⟩
        | succ n ih => obtain ⟨Y', h1, h2⟩ := ih; exact ⟨_, (ex_co q).2 ⟨Y', h1, .inl ⟨b0, G', c', .refl _⟩⟩, f.fa2 h2⟩
      obtain ⟨Y', h1, h2⟩ := this
      exact ⟨Y', h1, h2.le d⟩
    · have hv := fun n => Qf.of (b.q_le k) (ha n) (fun _ _ _ => sz_o _) V c
      have : ∃ Y', Ex N b k (rep P j S n) Y' ∧ Fa (l + 1) oG Y' (A E0 (gc (min j k) (dG (b.q k) V)).g) := by
        clear hE d ha
        induction n with
        | zero => obtain ⟨V', c', f⟩ := hv 0; exact ⟨_, (ex_co q).2 ⟨E0, a, .inr ⟨b0, V', c', .refl _⟩⟩, (f.gc _).fa E0⟩
        | succ n ih =>
          obtain ⟨Y', h1, h2⟩ := ih
          obtain ⟨V', c', f⟩ := hv (n + 1)
          exact ⟨_, (ex_co q).2 ⟨Y', h1, .inr ⟨b0, V', c', .refl _⟩⟩, (f.gc _).fa2 h2⟩
      obtain ⟨Y', h1, h2⟩ := this
      exact ⟨Y', h1, h2.le d⟩
  · rcases Nat.lt_or_ge lam j with q | q
    · obtain ⟨M', a, f⟩ := (ha n).c M ((dm_hi q).1 hM)
      exact a.dm.up f.join
    · have hM := (dm_lo q).1 hM
      refine Dm.up ?_ (le_A _ _)
      clear ha
      induction n with
      | zero => exact (dm_lo q).2 hM
      | succ n ih => exact (dm_lo q).2 ih

/-! ## Reading off the contents -/
/-- A term that holds the collapse of `V1`, to level `q`, gives a value seen from each level `k ≤ q`. -/
theorem held {p : B N → Prop} {a k q} (hk : k ≤ q) (hq : q ≤ l) {V1 W x : B N} (h : Lw t p a q V1) (hx : Le l (eb t) x) {s : G N}
    (g : Le l (A x s) W) (hs : (dG q V1).1 ≤ s.1) (hp : ∀ i ≤ q, ∀ e, N.P i e (dG q V1).1 → Cv N W.1 i e ∨ l ≤ i ∧ e < N.d i W.1) :
    ∃ V, Lw t p a k V ∧ Ld k V W := by
  have pq : N.P q (N.d q V1.1) (dG q V1).1 := by rw [dG_lo _ hq]; exact (N.A4 le_rfl (by omega)).2 rfl
  have lq : N.d q V1.1 < N.d q W.1 := (hp q le_rfl _ pq).elim (fun h => h.lt (by omega)) fun h => h.2
  rcases hk.lt_or_eq with r | rfl
  · refine ⟨A x (dG q V1), .dn r hq h hx (.refl _), RoadFootMix.Le.ld ⟨(A_le le_rfl hs).trans g.1, fun i hi e he => ?_⟩ (by omega)⟩
    rcases par_A hi he with he | he | he
    · exact (g.cv hi ((Cv.of he).lf hi)).imp_right fun h => ⟨by omega, h.2⟩
    · rcases Nat.lt_or_ge i q with u | u
      · exact .inl ((hp i u.le e he).resolve_right (by omega))
      · rw [dG_lo _ hq] at he
        rw [(N.A4 u hi).1 he]
        refine .inr ⟨by omega, ?_⟩
        rcases u.lt_or_eq with u | rfl
        · exact W.ds _ u hi.le
        · exact lq
    · exact .inl (.inr he)
  · exact ⟨V1, h, lq.le, fun i hi e he => (hp i hi.le e (by rw [dG_lo _ hq]; exact (N.A4' hi (by omega)).2 he)).resolve_right (by omega)⟩
theorem ld_nil {k W} (hk : k ≤ l) {E' : B N} (h : Rw N b W k E') : ∃ V, Rw N b nil k V ∧ Ld k V E' :=
  ⟨eb t, .of (ph_nil.2 (.refl _)) (.refl _), RoadFootMix.Le.ld (h.eb.wk hk) hk⟩
/-- What contents of a closed kind hold of the row. -/
theorem co_held {j X E'} (hj : b.Co j) (h : Ex N b j X E') : X = nil ∨ (lam < j ∧ ∃ S' j' X', X = pt S' j' X' ∧ lam < j') ∨
    ∃ V1, Rw N b X (b.q j) V1 ∧ (dG (b.q j) V1).1 < E'.1 ∧ ∀ i < l + 1, ∀ e, N.P i e (dG (b.q j) V1).1 → Cv N E'.1 i e := by
  cases X with
  | nil => exact .inl rfl
  | pt S' j' X' =>
    refine .inr ?_
    obtain ⟨E0, _, ⟨r', _⟩ | ⟨_, V1, c1, d1⟩⟩ := (ex_co hj).1 h
    · have := b.lt; exact .inl ⟨by omega, S', j', X', rfl, by omega⟩
    · refine .inr ⟨V1, c1, pt_d (b.q_le j) V1 E', fun i hi e he => ?_⟩
      exact (d1.cv hi (Cv.rt (s := (gc (min j' j) (dG (b.q j) V1)).g) hi (Cv.lf (s := (nu (min j' j)).g) hi (Cv.rt (x := bs) hi (.of he))))).resolve_right (by omega)
theorem inner {P j X k E} (h : Rw N b (pt P j X) k E) : b.ev j ≤ k → k ≤ l → ∃ E', Ex N b j X E' ∧
    ∀ j' ≤ b.ev j, ∀ e, N.P j' e (dG (b.ev j) E').1 → Cv N E.1 j' e ∨ l ≤ j' ∧ e < N.d j' E.1 := by
  induction h with
  | of h g =>
    intro hj hk
    obtain ⟨M, E', _, _, c, d⟩ := ph_pt.1 h
    exact ⟨E', c, fun j' q e he => (d.trans g).cv (by omega) ((Cv.of he).rt (by omega))⟩
  | ap h g =>
    intro hj hk
    obtain ⟨_, M, E', _, c, d⟩ := ap_pt.1 h
    exact ⟨E', c, fun j' q e he => (d.trans g).cv (by omega) ((Cv.of he).rt (by omega))⟩
  | dn a b0 h _ g ih =>
    intro hj hk
    obtain ⟨E', c, d⟩ := ih (by omega) b0
    refine ⟨E', c, fun j' q e he => ?_⟩
    rcases d j' q e he with h | h
    · exact g.cv (by omega) ((cv_d2 b0 (by omega) h).rt (by omega))
    · omega
  | @hd k x Y Y1 a h _ g ih =>
    intro hj hk
    obtain ⟨E', c, d⟩ := ih hj hk
    refine ⟨E', c, fun j' q e he => ?_⟩
    rcases Nat.lt_or_ge j' k with r | r
    · exact g.cv (by omega) ((cv_d2 hk r ((d j' q e he).resolve_right (by omega))).rt (by omega))
    · obtain rfl : j' = k := by omega
      have := (d j' q e he).elim (fun h => h.lt (by omega)) fun h => h.2
      exact g.cv (by omega) ((cv_d1 hk (by omega) le_rfl this.le).rt (by omega))
theorem out_pt {P j X k M E1 Y'} (hY' : Rw N b (pt P j X) k Y') (em : Le l (eb t) M) (c0 : lam < j → Dm N b X M) (c : Ex N b j X E1)
    (d : Le l (A M (dG (b.ev j) E1)) Y') (hj : k < b.ev j) (hk : k ≤ l) : ∃ V, Rw N b X k V ∧ Ld k V Y' := by
  by_cases q : b.Co j
  · rcases co_held q c with rfl | ⟨r, S', j', X', rfl, r'⟩ | ⟨V1, c1, u, pts⟩
    · exact ld_nil hk hY'
    · exact ⟨Y', .of ((dm_hi r').1 (c0 r)) ((le_A _ _).trans d), .refl _⟩
    · have e1 := b.q_co q
      have low : (dG (b.q j) V1).1 ≤ (dG (b.ev j) E1).1 := by
        rcases Nat.lt_or_ge lam j with r | r
        · rw [hiG _ r]; exact u.le
        · rw [dG_lo _ (b.lo r), dG_lo _ (b.q_le j)]; exact (E1.ds _ (by omega) (by have := b.lo r; omega)).le
      have pin : ∀ i ≤ b.q j, ∀ e, N.P i e (dG (b.q j) V1).1 → Cv N (dG (b.ev j) E1).1 i e := fun i hi e he => by
        have := b.q_le j
        have p := pts i (by omega) e he
        rcases Nat.lt_or_ge lam j with r | r
        · rw [hiG _ r]; exact p
        · exact cv_d2 (b.lo r) (by omega) p
      exact held (by omega) (b.q_le j) c1 em d low fun i hi e he => by
        have := b.q_le j
        exact d.cv (by omega) ((pin i hi e he).rt (by omega))
  · have r := b.not_co q
    have c := (ex_tp q).1 c
    rw [b.q_tp q] at c
    exact ⟨Y', .dn hj (b.lo r) c em d, .refl _⟩
theorem out1 {P j X k E} (h : Rw N b (pt P j X) k E) : k < b.ev j → k ≤ l → ∃ V, Rw N b X k V ∧ Ld k V E := by
  induction h with
  | @of k Y Y' h g =>
    intro hj hk
    obtain ⟨M, E1, a, c0, c, d⟩ := ph_pt.1 h
    exact out_pt (.of h g) a.eb c0 c (d.trans g) hj hk
  | @ap k Y Y' h g =>
    intro hj hk
    obtain ⟨⟨r, _⟩, M, E1, a, c, d⟩ := ap_pt.1 h
    exact out_pt (.ap h g) (Rw.eb a) (fun q => by omega) c (d.trans g) hj hk
  | @hd k x E1 Y' a h e0 g ih =>
    intro hj hk
    obtain ⟨V1, c, d⟩ := ih hj hk
    refine ⟨A x (dG k V1), .hd a c e0 (.refl _), RoadFootMix.Le.ld (le_in hk g ?_ fun i hi e he => ?_) hk⟩
    · rw [dG_lo _ hk, dG_lo _ hk]; exact d.1
    · rcases cv_d hk hi (.of he) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
      · exact .inl (cv_d1 hk hi h1 (h2.trans d.1))
      · refine .inl (cv_d2 hk h1 ?_)
        rcases h2 with ⟨e', u, v⟩ | h2
        · exact (d.2 i h1 e' u).dn v
        · exact .inr h2
      · exact .inl (.inr h)
  | @dn k j2 x E1 Y' a b0 h e0 g ih =>
    intro hj hk
    have hY' : Rw N b (pt P j X) k Y' := .dn a b0 h e0 g
    rcases Nat.lt_or_ge j2 (b.ev j) with q | q
    · obtain ⟨V1, c, d⟩ := ih q b0
      refine ⟨A x (dG j2 V1), .dn a b0 c e0 (.refl _), RoadFootMix.Le.ld (le_in hk g ?_ fun i hi e he => ?_) hk⟩
      · rw [dG_lo _ b0, dG_lo _ b0]; exact d.1
      · rcases cv_d b0 hi (.of he) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
        · exact .inl (cv_d1 b0 hi h1 (h2.trans d.1))
        · refine .inl (cv_d2 b0 h1 ?_)
          rcases h2 with ⟨e', u, v⟩ | h2
          · exact (d.2 i h1 e' u).dn v
          · exact .inr h2
        · exact .inl (.inr h)
    · obtain ⟨E', c, H⟩ := inner h q b0
      have jl : b.ev j ≤ l := q.trans b0
      by_cases cj : b.Co j
      · have e1 := b.q_co cj
        rcases co_held cj c with rfl | ⟨r, _⟩ | ⟨V1, c1, u, pts⟩
        · exact ld_nil hk hY'
        · have := b.hi j r; omega
        · refine held (by omega) (b.q_le j) c1 e0 g ?_ fun i hi e he => ?_
          · rw [dG_lo _ (b.q_le j), dG_lo _ b0]; exact (E1.ds _ (by omega) (by omega)).le
          · have p := cv_d2 (b := E') jl (show i < b.ev j by omega) (pts i (by omega) e he)
            have : Cv N E1.1 i e := by
              rcases p with ⟨e', u, v⟩ | p
              · exact ((H i (by omega) e' u).resolve_right (by omega)).dn v
              · exact .inr p
            exact g.cv (by omega) ((cv_d2 b0 (by omega) this).rt (by omega))
      · have c := (ex_tp cj).1 c
        rw [b.q_tp cj] at c
        refine held hj.le jl c e0 g ?_ fun i hi e he => ?_
        · have pj : N.P (b.ev j) (N.d (b.ev j) E'.1) (dG (b.ev j) E').1 := by rw [dG_lo _ jl]; exact (N.A4 le_rfl (by omega)).2 rfl
          rw [dG_lo _ jl, dG_lo _ b0]
          rcases q.lt_or_eq with r | r
          · exact (E1.ds _ r (by omega)).le
          · have := (H _ le_rfl _ pj).elim (fun h => h.lt (by omega)) fun h => h.2
            rw [← r]; exact this.le
        · rcases Nat.lt_or_ge i j2 with r | r
          · exact g.cv (by omega) ((cv_d2 b0 r ((H i hi e he).resolve_right (by omega))).rt (by omega))
          · obtain rfl : i = j2 := by omega
            have ei : i = b.ev j := by omega
            have := (H i hi e he).elim (fun h => h.lt (by omega)) fun h => h.2
            exact g.cv (by omega) ((cv_d1 b0 (by omega) le_rfl this.le).rt (by omega))
/-- **From the value of a word to the values of the contents of its last points**, as far as the collapse to level `k` sees them. -/
theorem out {k X} (hk : k ≤ l) (A2 : Ctx) (hA : ∀ f ∈ A2, k < b.ev f.2) : ∀ {E}, Rw N b (plug A2 X) k E → ∃ V, Rw N b X k V ∧ Ld k V E := by
  induction A2 generalizing X with
  | nil => exact fun h => ⟨_, h, .refl _⟩
  | cons f A2 ih =>
    intro E h
    obtain ⟨V1, a, b0⟩ := ih (X := pt f.1 f.2 X) (fun g hg => hA g (by simp [hg])) h
    obtain ⟨V, c, d⟩ := out1 a (hA f (by simp)) hk
    exact ⟨V, c, d.trans b0⟩

/-! ## A leaf of a kind up to `lam` -/
theorem big_pk' {i k} (h : i < k) : Big i (pk (N := N) k) := ⟨fun _ h' _ hv => gc_pk hv (by omega), A_lt (nu_lt h) (lt_A _ _)⟩
theorem cv_z {q} (hq : q ≤ l) {V Vs : B N} (hd : Ld q V Vs) {j e} (hj : j < l + 1) (h : N.P j e (dG q V).1) : Cv N (dG q Vs).1 j e := by
  rcases cv_d hq hj (.of h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · exact cv_d1 hq hj h1 (h2.trans hd.1)
  · refine cv_d2 hq h1 ?_
    rcases h2 with ⟨e', u, v⟩ | h2
    · exact (hd.2 j h1 e' u).dn v
    · exact .inr h2
  · exact .inr h
/-- A row whose value is known, as contents of a closed kind: small, with the collapse of the value as the only new point. -/
theorem mk_ex {W V Vs i} (hi : b.Co i) (hit : i < t) (h : Rw N b W (b.q i) V) (hd : Ld (b.q i) V Vs) {x s : B N} (hs : Big i s) :
    ∃ E0, Ex N b i W E0 ∧ Fa (l + 1) (dG (b.q i) Vs) E0 (A x s.g) := by
  induction W generalizing V with
  | nil => exact ⟨eb i, (ex_nc hi).2 (.refl _), .mk' hs.2 (bs_lt _ _) (fun j hj e he => .inl (.inr (par_bs hj he))) fun j hj e he => .inl (.inr (par_pk hj he))⟩
  | pt S j X ih _ =>
    obtain ⟨V', c, f⟩ := (ph_left (N := N) (b := b) S j X).im h fun _ _ _ => sz_o _
    have f' : Ld (b.q i) V' V := (f.toLe.wk (b.q_le i)).ld (b.q_le i)
    obtain ⟨E0, a, f⟩ := ih c (f'.trans hd)
    refine ⟨_, (ex_co hi).2 ⟨E0, a, .inr ⟨by omega, V, h, .refl _⟩⟩, .mk' (hs.1 _ (min_le_right _ _) _ (pt_d (b.q_le i) V)) f.1 f.2 fun j' hj e he => ?_⟩
    exact (par_gc hj he).elim (fun h => .inr (.inl (cv_z (b.q_le i) hd hj h))) fun h => .inl (.inr h)
theorem gc_le {a a'} (h : a ≤ a') {v v' : G N} (hv : Pt v') (f : Sf oG v' v) : Sf oG (gc a v').g (gc a' v).g := by
  rcases h.lt_or_eq with h | rfl
  · refine ⟨gc_gc hv h, fun j hj e he => ?_⟩
    rcases par_gc hj he with he | he
    · exact (f.2 j hj e he).imp_left fun h => Cv.lf (s := (nu _).g) hj (Cv.rt (x := bs) hj h)
    · exact .inl (.inr he)
  · exact f.gc _
/-- The last child of a row, seen from a closed kind `k`: only the row as a whole counts. -/
theorem co_row {S j j' X X' k} (hk : b.Co k) (hk' : k < t) (e : min j' k ≤ min j k) (hq : Qf b (N := N) oG (b.q k) (pt S j' X') (pt S j X)) :
    ∀ E, Ex N b k (pt S j X) E → ∃ E', Ex N b k (pt S j' X') E' ∧ Fa (l + 1) oG E' E := by
  intro E hE
  obtain ⟨E0, a, ⟨b0, _⟩ | ⟨b0, V, c, d⟩⟩ := (ex_co hk).1 hE
  · omega
  · obtain ⟨V', c', f⟩ := hq V c
    refine ⟨_, (ex_co hk).2 ⟨E0, a, .inr ⟨by omega, V', c', .refl _⟩⟩, ?_⟩
    exact (RoadFootMix.Sf.fa (gc_le e (pt_d (b.q_le k) V') f) E0).le d
theorem Fa.dq {q k} (hk : k ≤ q) (hq : q ≤ l) {x y : B N} (f : Fa q oG x y) : Sf oG (dG k x) (dG k y) :=
  f.d hk (hk.trans hq) fun j' _ c e he => (cv_o c he).trans_lt (y.dpt 1 c.le)
/-- Rows seen from level `q` fall, up to points of levels from `q` on below the collapse. The three ways to be seen are kept apart. -/
structure Cm (b : Bk l lam t) (N : Fl K T) (q : ℕ) (R' R : F) : Prop where
  p : ∀ Y, Ph N b R Y → ∃ Y', Ph N b R' Y' ∧ Fa q oG Y' Y
  d : ∀ j, q < j → j ≤ l → ∀ x Y, Le l (eb t) x → Rw N b R j Y → ∃ Y', Rw N b R' j Y' ∧ Fa q oG (A x (dG j Y')) (A x (dG j Y))
  a : ∀ Y, Ap N b R q Y → ∃ Y', Rw N b R' q Y' ∧ Fa q oG Y' Y
theorem Cm.of_rf {q R' R} (hq : q ≤ l) (h : Rf b (N := N) oG R' R) : Cm b N q R' R := by
  refine ⟨fun Y hY => ?_, fun j c d x Y e hY => ?_, fun Y hY => ?_⟩
  · obtain ⟨Y', a, f⟩ := h.c Y hY; exact ⟨Y', a, f.wk hq⟩
  · obtain ⟨Y', a, f⟩ := h.im hY fun _ _ _ => sz_o _
    exact ⟨Y', a, (ent (sz_o j) (by rw [RoadFootMix.kp, if_pos d]; exact f)).fa x⟩
  · obtain ⟨Y', a, f⟩ := h.a q Y hY; exact ⟨Y', a, f.wk hq⟩
theorem Cm.rw {q R' R} (hq : q ≤ l) (H : Cm b N q R' R) : ∀ {Y}, Rw N b R q Y → ∃ Y', Rw N b R' q Y' ∧ Fa q oG Y' Y := by
  have : ∀ {k Y}, Rw N b R k Y → k = q → ∃ Y', Rw N b R' q Y' ∧ Fa q oG Y' Y := by
    intro k Y h
    induction h with
    | of h g => intro _; obtain ⟨Y', a, f⟩ := H.p _ h; exact ⟨Y', .of a (.refl _), f.le (g.wk hq)⟩
    | ap h g => rintro rfl; obtain ⟨Y', a, f⟩ := H.a _ h; exact ⟨Y', a, f.le (g.wk hq)⟩
    | dn c d h e g _ => rintro rfl; obtain ⟨Y', a, f⟩ := H.d _ c d _ _ e h; exact ⟨_, .dn c d a e (.refl _), f.le (g.wk hq)⟩
    | hd c h e g ih =>
      rintro rfl; obtain ⟨Y', a, f⟩ := ih rfl
      exact ⟨_, .hd c a e (.refl _), ((Fa.dq le_rfl hq f).fa _).le (g.wk hq)⟩
  exact fun {Y} h => this h rfl
theorem Cm.low {q R' R} (hq : q ≤ l) (H : Cm b N q R' R) (na : ∀ k < q, ∀ Y, ¬ Ap N b R k Y) {k Y} (h : Rw N b R k Y) :
    k ≤ q → ∃ Y', Rw N b R' k Y' ∧ Fa q oG Y' Y := by
  induction h with
  | of h g => intro _; obtain ⟨Y', a, f⟩ := H.p _ h; exact ⟨Y', .of a (.refl _), f.le (g.wk hq)⟩
  | @ap k _ _ h g =>
    intro hk
    rcases hk.lt_or_eq with r | rfl
    · exact absurd h (na k r _)
    · exact H.rw hq (.ap h g)
  | @dn k j x Y Y' c d h e g ih =>
    intro hk
    rcases Nat.lt_or_ge q j with r | r
    · obtain ⟨Y1, a, f⟩ := H.d _ r d _ _ e h; exact ⟨_, .dn c d a e (.refl _), f.le (g.wk hq)⟩
    · obtain ⟨Y1, a, f⟩ := ih r
      exact ⟨_, .dn c d a e (.refl _), ((Fa.dq r hq f).fa _).le (g.wk hq)⟩
  | hd c h e g ih =>
    intro hk
    obtain ⟨Y1, a, f⟩ := ih hk
    exact ⟨_, .hd c a e (.refl _), ((Fa.dq hk hq f).fa _).le (g.wk hq)⟩
theorem gq_ld {i} (hi : i ≤ l) {x w y : B N} (h : Fa i oG x w) (g : Ld i w y) : Gq i (dG i x) y := fun j hj e he => by
  have u : N.d i x.1 < N.d i w.1 := by have := (Fa.dq le_rfl hi h).1; rwa [dG_lo _ hi, dG_lo _ hi] at this
  rcases cv_d hi hj he with ⟨a, b⟩ | ⟨a, b⟩ | a
  · exact .inr ⟨a, (b.trans_lt u).trans_le (g.1.trans (by
      rcases a.lt_or_eq with a | a
      · exact (y.ds _ a hj.le).le
      · rw [a]))⟩
  · have : Cv N w.1 j e := (h.toLe.cv hj b).resolve_right (by omega)
    rcases this with ⟨e', a', b'⟩ | c
    · exact .inl ((g.2 j a e' a').dn b')
    · exact .inl (.inr c)
  · exact .inl (.inr a)
/-- What a number holds counts for the row. -/
theorem nh_of {R k Y} (h : Rw N b R k Y) : k ≤ l → ∃ Y2, Nh b N R k Y2 ∧ Ld k Y2 Y := by
  induction h with
  | of h g => exact fun _ => ⟨_, .inl ⟨_, h, g⟩, .refl _⟩
  | ap h g => exact fun _ => ⟨_, .inr (.inl ⟨_, h, g⟩), .refl _⟩
  | dn c d h e g _ => exact fun _ => ⟨_, .inr (.inr ⟨_, _, _, c, d, h, e, g⟩), .refl _⟩
  | @hd k x Y Y' c h e g ih =>
    intro hk
    obtain ⟨Y2, a, f⟩ := ih hk
    have u : N.d k Y.1 < N.d k Y'.1 := (g.cv (by omega) ((cv_d1 (j := k) hk (by omega) le_rfl le_rfl).rt (by omega))).elim (fun h => h.lt (by omega)) fun h => h.2
    exact ⟨Y2, a, f.trans ⟨u.le, fun j hj e he => (g.cv (by omega) ((cv_d2 hk hj (.of he)).rt (by omega))).resolve_right (by omega)⟩⟩
theorem ds_le (y : B N) {i j} (h : i ≤ j) (hj : j < l + 1) : N.d i y.1 ≤ N.d j y.1 := by
  rcases h.lt_or_eq with a | a
  · exact (y.ds _ a hj.le).le
  · rw [a]
/-- The contents of the last point in a value that is not a number. -/
theorem nh_ex {P j X q Y} (h : Nh b N (pt P j X) q Y) (hj : b.ev j = q + 1) (hq : q < l) : ∃ x s E1, Le l (eb t) x ∧ Le l (A x s) Y ∧ Ex N b j X E1 ∧
    (dG (b.ev j) E1).1 ≤ s.1 ∧ ∀ i < l + 1, ∀ e, Cv N (dG (b.ev j) E1).1 i e → Cv N Y.1 i e ∨ q ≤ i ∧ e < N.d i Y.1 := by
  rcases h with ⟨Y0, a, g⟩ | ⟨Y0, a, g⟩ | ⟨j2, x, Y0, c, d, a, e0, g⟩
  · obtain ⟨M, E1, a, _, c, d⟩ := ph_pt.1 a
    exact ⟨M, _, E1, a.eb, d.trans g, c, le_rfl, fun i hi e he => ((d.trans g).cv hi (he.rt hi)).imp_right fun h => ⟨by omega, h.2⟩⟩
  · obtain ⟨_, M, E1, a, c, d⟩ := ap_pt.1 a
    exact ⟨M, _, E1, Rw.eb a, d.trans g, c, le_rfl, fun i hi e he => ((d.trans g).cv hi (he.rt hi)).imp_right fun h => ⟨by omega, h.2⟩⟩
  · obtain ⟨E1, c1, H⟩ := inner a (by omega) d
    have jl : b.ev j ≤ l := by omega
    have pj : N.P (b.ev j) (N.d (b.ev j) E1.1) (dG (b.ev j) E1).1 := by rw [dG_lo _ jl]; exact (N.A4 le_rfl (by omega)).2 rfl
    have u : N.d (b.ev j) E1.1 < N.d (b.ev j) Y0.1 := (H _ le_rfl _ pj).elim (fun h => h.lt (by omega)) fun h => h.2
    have v : N.d (b.ev j) E1.1 < N.d (b.ev j) Y.1 := by
      have : Cv N (dG j2 Y0).1 (b.ev j) (N.d (b.ev j) E1.1) := by
        rcases Nat.lt_or_ge (b.ev j) j2 with r | r
        · exact cv_d2 d r ((H _ le_rfl _ pj).resolve_right (by omega))
        · exact cv_d1 d (by omega) r (u.le.trans (by rw [show b.ev j = j2 by omega]))
      exact (g.cv (by omega) (this.rt (by omega))).elim (fun h => h.lt (by omega)) fun h => h.2
    refine ⟨x, dG j2 Y0, E1, e0, g, c1, ?_, fun i hi e he => ?_⟩
    · rw [dG_lo _ jl, dG_lo _ d]
      rcases Nat.lt_or_ge (b.ev j) j2 with r | r
      · exact (Y0.ds _ r (by omega)).le
      · rw [show j2 = b.ev j by omega]; exact u.le
    · rcases cv_d jl hi he with ⟨h1, h2⟩ | ⟨h1, _⟩ | h
      · exact .inr ⟨by omega, (h2.trans_lt v).trans_le (ds_le Y h1 hi)⟩
      · have : Cv N Y0.1 i e := by
          rcases he with ⟨e', x1, x2⟩ | he
          · exact ((H i h1.le e' x1).resolve_right (by omega)).dn x2
          · exact .inr he
        exact (g.cv hi ((cv_d2 d (by omega) this).rt hi)).imp_right fun h => ⟨by omega, h.2⟩
      · exact .inl (.inr h)

/-- An outer frame whose contents fall. -/
theorem up1 {R' R} (P) {j} (hj' : j ≤ lam) (h : ∀ E, Ex N b j R E → ∃ E', Ex N b j R' E' ∧ Sf oG (dG (b.ev j) E') (dG (b.ev j) E)) :
    Im b (fun _ => True) (N := N) oG (pt P j R') (pt P j R) := by
  have ha : Rf b (N := N) oG (pt P j R') (pt P j R) := by
    refine ⟨fun Y hY => ?_, fun k Y hY => ?_⟩
    · obtain ⟨M, E, a, _, c, d⟩ := ph_pt.1 hY
      obtain ⟨E', c', f⟩ := h E c
      exact ⟨_, ph_pt.2 ⟨M, E', a, fun q => by omega, c', .refl _⟩, (f.fa M).le d⟩
    · obtain ⟨u, M, E, a, c, d⟩ := ap_pt.1 hY
      obtain ⟨E', c', f⟩ := h E c
      exact ⟨_, .ap (ap_pt.2 ⟨u, M, E', a, c', .refl _⟩) (.refl _), (f.fa M).le d⟩
  refine ⟨ha, fun k _ q E hE => ?_, fun M hM => (dm_lo hj').2 (((dm_lo hj').1 hM).up (le_A _ _))⟩
  obtain ⟨E0, a, ⟨b0, _⟩ | ⟨b0, V, c, d⟩⟩ := (ex_co q).1 hE
  · have := b.lt; omega
  · obtain ⟨V', c', f⟩ := Qf.of (b.q_le k) ha (fun _ _ _ => sz_o _) V c
    exact ⟨_, (ex_co q).2 ⟨E0, a, .inr ⟨b0, V', c', .refl _⟩⟩, ((f.gc _).fa E0).le d⟩
/-- Frames that see more than level `q i`. -/
def Hf (b : Bk l lam t) (i k : ℕ) : Prop := i < k ∧ (b.Co k → b.q i < b.q k)
section low
variable {S : F} {i : ℕ} (hi : i < lam)
include hi
theorem sz_z (V : B N) {k} (hk : b.q i < k) : Sz (dG (b.q i) V) k := RoadFootMix.sz_d hk (by have := b.q_su hi.le; have := b.lo (show i + 1 ≤ lam from hi); omega) V
theorem im_free {V : B N} (C : Ctx) : ∀ {R' R}, Im b (Hf b i) (dG (b.q i) V) R' R → (∀ f ∈ C, Hf b i f.2) →
    Im b (Hf b i) (dG (b.q i) V) (plug C R') (plug C R) := by
  induction C with
  | nil => exact fun h _ => h
  | cons f C ih =>
    intro R' R h hC
    have hf := hC f (by simp)
    have hz : ∀ k, b.ev f.2 ≤ k → k ≤ l → Sz (dG (b.q i) V) k := fun k h _ => sz_z hi V ((b.q_lt hf.1 hi.le).trans_le h)
    have hz' := sz_z hi V (b.q_lt hf.1 hi.le)
    exact ih (h.up f.1 hf hz hz' fun k hk q => .of (b.q_le k) (h.ph f.1 hf hz hz') fun j h _ => sz_z hi V ((hk.2 q).trans_le h)) fun g hg => hC g (by simp [hg])
/-- **Paying.** Each value of the row bounds the collapse of some admissible new point. -/
theorem cm_free {R' R} (D : B N → Prop) (base : ∀ V, D V → Im b (Hf b i) (dG (b.q i) V) R' R) (C : Ctx) (hC : ∀ f ∈ C, Hf b i f.2)
    (py : ∀ Y, Rw N b (plug C R) (b.q i) Y → ∃ V, D V ∧ Gq (b.q i) (dG (b.q i) V) Y) : Cm b N (b.q i) (plug C R') (plug C R) := by
  have im := fun V hV => im_free hi C (base V hV) hC
  refine ⟨fun Y hY => ?_, fun j c d x Y e hY => ?_, fun Y hY => ?_⟩
  · obtain ⟨V, hV, g⟩ := py Y (.of hY (.refl _))
    obtain ⟨Y', a, f⟩ := (im V hV).c.c Y hY
    exact ⟨Y', a, f.shut g (b.q_le i)⟩
  · obtain ⟨V, hV, g⟩ := py _ (.dn c d hY e (.refl _))
    obtain ⟨Y', a, f⟩ := (im V hV).c.im hY fun k h _ => sz_z hi V (c.trans_le h)
    exact ⟨Y', a, ((ent (sz_z hi V c) (by rw [RoadFootMix.kp, if_pos d]; exact f)).fa (q := l) x).shut g (b.q_le i)⟩
  · obtain ⟨V, hV, g⟩ := py Y (.ap hY (.refl _))
    obtain ⟨Y', a, f⟩ := (im V hV).c.a _ Y hY
    exact ⟨Y', a, f.shut g (b.q_le i)⟩
/-- All frames: one that sees no more than level `q i` closes. -/
theorem cm_all {W} (A' : Ctx) (h : ∀ C : Ctx, (∀ f ∈ C, Hf b i f.2) → Cm b N (b.q i) (plug C (plug A' (pt S i W))) (plug C (plug A' (pt S (i + 1) nil)))) (C : Ctx)
    (hC : ∀ f ∈ C, i < f.2) : Cm b N (b.q i) (plug C (plug A' (pt S i W))) (plug C (plug A' (pt S (i + 1) nil))) := by
  have cut : ∀ C : Ctx, (∀ f ∈ C, i < f.2) → (∀ f ∈ C, Hf b i f.2) ∨ ∃ C1 P j C2, C = C1 ++ (P, j) :: C2 ∧ (∀ f ∈ C1, Hf b i f.2) ∧ i < j ∧ b.Co j ∧ b.q j = b.q i := by
    intro C
    induction C with
    | nil => exact fun _ => .inl (by simp)
    | cons f C ih =>
      intro hC
      have hf := hC f (by simp)
      by_cases r : Hf b i f.2
      · rcases ih fun g hg => hC g (by simp [hg]) with h | ⟨C1, P, j, C2, rfl, h, hj⟩
        · exact .inl (List.forall_mem_cons.2 ⟨r, h⟩)
        · exact .inr ⟨f :: C1, P, j, C2, rfl, List.forall_mem_cons.2 ⟨r, h⟩, hj⟩
      · have : b.Co f.2 ∧ ¬ b.q i < b.q f.2 := by by_contra q; exact r ⟨hf, fun c => by by_contra q'; exact q ⟨c, q'⟩⟩
        have q := b.q_mono hf.le hi.le
        exact .inr ⟨[], f.1, f.2, C, rfl, by simp, hf, this.1, by omega⟩
  rcases cut C hC with h' | ⟨C1, P, j, C2, rfl, h', hj, cj, qj⟩
  · exact h C h'
  · have jl : j ≤ lam := by
      by_contra r
      have := b.q_hi (show lam < j by omega); have := b.q_su hi.le; have := b.lo (show i + 1 ≤ lam from hi); omega
    have e : ∀ X, plug (C1 ++ (P, j) :: C2) X = plug C2 (pt P j (plug C1 X)) := fun X => by rw [plug_app]; rfl
    have H := h C1 h'
    rw [e, e]
    refine .of_rf (b.q_le i) (((up1 P jl fun E hE => ?_).plug C2).c)
    have jt : j < t := by have := b.lt; omega
    have low : Qf b oG (b.q j) (plug C1 (plug A' (pt S i W))) (plug C1 (plug A' (pt S (i + 1) nil))) := fun V hV => by
      rw [qj] at hV ⊢
      obtain ⟨V', a, f⟩ := H.rw (b.q_le i) hV
      exact ⟨V', a, Fa.dq le_rfl (b.q_le i) f⟩
    have : ∃ E', Ex N b j (plug C1 (plug A' (pt S i W))) E' ∧ Fa (l + 1) oG E' E := by
      rw [← plug_app, ← plug_app] at low
      rw [← plug_app] at hE ⊢
      rcases List.eq_nil_or_concat (A' ++ C1) with h | ⟨C, ⟨P, j'⟩, h⟩
      · rw [h] at low hE ⊢
        exact co_row cj jt (by omega) low E hE
      · rw [List.concat_eq_append] at h
        have e : ∀ X, plug (A' ++ C1) X = pt P j' (plug C X) := fun X => by rw [h, plug_app]; rfl
        rw [e] at hE ⊢
        rw [e, e] at low
        exact co_row cj jt le_rfl low E hE
    obtain ⟨E', a, f⟩ := this
    exact ⟨E', a, ent (sz_o _) (f.kp (kp_le _))⟩
/-- The new point in a row. -/
theorem new_ph {W V} (hV : Rw N b W (b.q i) V) : Rf b (dG (b.q i) V) (pt S i W) (pt S (i + 1) nil) := by
  have e1 := b.q_su hi.le
  have l1 := b.lo (show i + 1 ≤ lam from hi)
  have key : ∀ E1, Ex N b (i + 1) nil E1 → ∃ E', Ex N b i W E' ∧ Sf (dG (b.q i) V) (dG (b.ev i) E') (dG (b.ev (i + 1)) E1) := by
    intro E1 c
    by_cases q : b.Co i
    · have q' := b.q_co q
      have ee : b.ev i = b.ev (i + 1) := by omega
      have : ∃ s : B N, Big i s ∧ Le l (A bs s.g) E1 := by
        by_cases r : b.Co (i + 1)
        · exact ⟨_, big_pk i, ((ex_nc r).1 c).wk1⟩
        · exact ⟨_, big_pk' (show i < t by have := b.lt; omega), ((ex_tp r).1 c).eb⟩
      obtain ⟨s, hs, hE⟩ := this
      obtain ⟨E', h1, h2⟩ := mk_ex q (by have := b.lt; omega) hV (.refl _) (x := bs) hs
      have h2 := (h2.kp (Nat.le_succ l)).le hE
      refine ⟨E', h1, ?_⟩
      rw [ee]
      exact ent (sz_z hi V (by omega)) (by rw [RoadFootMix.kp, if_pos l1]; exact h2)
    · refine ⟨V, (ex_tp q).2 hV, ?_⟩
      rw [← b.q_tp q]
      exact ⟨(sz_z hi V (by omega)).1 E1, fun _ _ _ he => .inr (.of he)⟩
  refine ⟨fun Y hY => ?_, fun k Y hY => ?_⟩
  · obtain ⟨M, E1, a, _, c, d⟩ := ph_pt.1 hY
    obtain ⟨E', c', f⟩ := key E1 c
    exact ⟨_, ph_pt.2 ⟨M, E', a, fun q => by omega, c', .refl _⟩, (f.fa M).le d⟩
  · obtain ⟨⟨u, u'⟩, M, E1, a, c, d⟩ := ap_pt.1 hY
    obtain ⟨E', c', f⟩ := key E1 c
    exact ⟨_, .ap (ap_pt.2 ⟨⟨hi.le, (b.mono (Nat.le_succ i)).trans u'⟩, M, E', a, c', .refl _⟩) (.refl _), (f.fa M).le d⟩
theorem base1 {W V} (hV : Rw N b W (b.q i) V) : Im b (Hf b i) (dG (b.q i) V) (pt S i W) (pt S (i + 1) nil) := by
  have hc := new_ph (S := S) hi hV
  refine ⟨hc, fun k hk q E hE => ?_, fun M hM => (dm_lo hi.le).2 (((dm_lo (show i + 1 ≤ lam from hi)).1 hM).up (le_A _ _))⟩
  obtain ⟨E0, a, ⟨b0, _⟩ | ⟨b0, V0, c, d⟩⟩ := (ex_co q).1 hE
  · have := b.lt; omega
  · obtain ⟨V0', c', f⟩ := Qf.of (b.q_le k) hc (fun j h _ => sz_z hi V ((hk.2 q).trans_le h)) V0 c
    have := b.lt
    have hk := hk.1
    rw [min_eq_left (show i + 1 ≤ k from hk)] at d
    refine ⟨_, (ex_co q).2 ⟨E0, a, .inr ⟨by omega, V0', c', .refl _⟩⟩, RoadFootMix.Fa.le ?_ d⟩
    rw [min_eq_left hk.le]
    refine Sf.fa ⟨gc_gc (pt_d (b.q_le k) V0') (Nat.lt_succ_self i), fun j hj e he => ?_⟩ _
    rcases par_gc hj he with he | he
    · exact (f.2 j hj e he).imp_left fun h => Cv.lf (s := (nu _).g) hj (Cv.rt (x := bs) hj h)
    · exact .inl (.inr he)
/-- A point that sees no more than level `q i`, passed: the new point is the collapse of the row with the copy. -/
theorem base2 {W V P j} (hj : i < j) (cj : b.Co j) (qj : b.q j = b.q i) (hV : Rw N b (pt S i W) (b.q i) V) :
    Im b (Hf b i) (dG (b.q i) V) (pt P j (pt S i W)) (pt P j (pt S (i + 1) nil)) := by
  have e1 := b.q_su hi.le
  have l1 := b.lo (show i + 1 ≤ lam from hi)
  have ej := b.q_co cj
  have jl : j ≤ lam := by
    by_contra r
    have := b.q_hi (show lam < j by omega); omega
  have := b.lt
  have key : ∀ E1, Ex N b j (pt S (i + 1) nil) E1 → ∃ E', Ex N b j (pt S i W) E' ∧ Sf (dG (b.q i) V) (dG (b.ev j) E') (dG (b.ev j) E1) := by
    intro E1 hE
    obtain ⟨E0, a, ⟨b0, _⟩ | ⟨b0, V0, c, d⟩⟩ := (ex_co cj).1 hE
    · omega
    · rw [min_eq_left (show i + 1 ≤ j from hj)] at d
      refine ⟨_, (ex_co cj).2 ⟨E0, a, .inr ⟨by omega, V, by rw [qj]; exact hV, .refl _⟩⟩, ent (sz_z hi V (by omega)) (RoadFootMix.Fa.kp (RoadFootMix.Fa.le ?_ d) (kp_le _))⟩
      rw [min_eq_left hj.le, qj]
      refine Sf.fa ⟨gc_gc (pt_d (b.q_le i) V) (Nat.lt_succ_self i), fun j hj e he => ?_⟩ _
      exact (par_gc hj he).elim (fun h => .inr (.of h)) fun h => .inl (.inr h)
  have hc : Rf b (dG (b.q i) V) (pt P j (pt S i W)) (pt P j (pt S (i + 1) nil)) := by
    refine ⟨fun Y hY => ?_, fun k Y hY => ?_⟩
    · obtain ⟨M, E1, a, _, c, d⟩ := ph_pt.1 hY
      obtain ⟨E', c', f⟩ := key E1 c
      exact ⟨_, ph_pt.2 ⟨M, E', a, fun q => by omega, c', .refl _⟩, (f.fa M).le d⟩
    · obtain ⟨u, M, E1, a, c, d⟩ := ap_pt.1 hY
      obtain ⟨E', c', f⟩ := key E1 c
      exact ⟨_, .ap (ap_pt.2 ⟨u, M, E', a, c', .refl _⟩) (.refl _), (f.fa M).le d⟩
  refine ⟨hc, fun k hk q E hE => ?_, fun M hM => (dm_lo jl).2 (((dm_lo jl).1 hM).up (le_A _ _))⟩
  obtain ⟨E0, a, ⟨b0, _⟩ | ⟨b0, V0, c, d⟩⟩ := (ex_co q).1 hE
  · omega
  · obtain ⟨V0', c', f⟩ := Qf.of (b.q_le k) hc (fun j h _ => sz_z hi V ((hk.2 q).trans_le h)) V0 c
    exact ⟨_, (ex_co q).2 ⟨E0, a, .inr ⟨b0, V0', c', .refl _⟩⟩, ((f.gc _).fa E0).le d⟩
/-- **The row with the copy, rebuilt from what is seen of it.** Of `S` only its collapse is known, and that is enough. -/
theorem pay2 {W P j Y} (hj : i < j) (cj : b.Co j) (qj : b.q j = b.q i) (hY : Nh b N (pt P j (pt S (i + 1) nil)) (b.q i) Y)
    {V} (hV : Rw N b W (b.q i) V) (fV : Fa (b.q i) oG V Y) : ∃ V', Rw N b (pt S i W) (b.q i) V' ∧ Fa (b.q i) oG V' Y := by
  have e1 := b.q_su hi.le
  have l1 := b.lo (show i + 1 ≤ lam from hi)
  have ej := b.q_co cj
  have hq := b.q_le i
  have ql : b.q i < l := by omega
  have := b.lt
  obtain ⟨x, s, E1, ex, g, c, o1', pts⟩ := nh_ex hY (by omega) ql
  have jl : j ≤ lam := by
    by_contra r
    have := b.q_hi (show lam < j by omega); omega
  obtain ⟨E0, _, ⟨b0, _⟩ | ⟨_, V1, c1, d1⟩⟩ := (ex_co cj).1 c
  · omega
  rw [qj] at c1 d1
  rw [min_eq_left (show i + 1 ≤ j from hj)] at d1
  obtain ⟨M, m1, m2⟩ := (ph_left (N := N) (b := b) S (i + 1) nil).im c1 fun _ _ _ => sz_o _
  have key : ∃ E', Ex N b i W E' ∧ Sf (dG (b.q i) V) (dG (b.ev i) E') (dG (b.ev j) E1) := by
    by_cases q : b.Co i
    · have q' := b.q_co q
      have ee : b.ev i = b.ev j := by omega
      obtain ⟨E', h1, h2⟩ := mk_ex q (by omega) hV (.refl _) (x := E0) (big_gc i)
      refine ⟨E', h1, ?_⟩
      rw [ee]
      exact ent (sz_z hi V (by omega)) ((h2.le d1).kp (kp_le _))
    · refine ⟨V, (ex_tp q).2 hV, ?_⟩
      rw [← b.q_tp q]
      exact ⟨(sz_z hi V (by omega)).1 E1, fun _ _ _ he => .inr (.of he)⟩
  obtain ⟨E', h1, h2⟩ := key
  -- the points of the collapse of `V1`
  have p1 : ∀ i' ≤ b.q i, ∀ e, Cv N (dG (b.q i) V1).1 i' e → Cv N Y.1 i' e ∨ b.q i ≤ i' ∧ e < N.d i' Y.1 := fun i' hi' e he => by
    have : Cv N E1.1 i' e := (d1.cv (by omega) (Cv.rt (s := (gc (i + 1) (dG (b.q i) V1)).g) (by omega) (Cv.lf (s := (nu (i + 1)).g) (by omega) (Cv.rt (x := bs) (by omega) he)))).resolve_right (by omega)
    exact pts i' (by omega) e (cv_d2 (by omega) (by omega) this)
  have dM : Sf oG (dG (b.q i) M) (dG (b.q i) V1) := Fa.dq hq le_rfl m2
  have dY : N.d (b.q i) V1.1 < N.d (b.q i) Y.1 := (p1 _ le_rfl _ (cv_d1 hq (by omega) le_rfl le_rfl)).elim (fun h => h.lt (by omega)) fun h => h.2
  have eY : Le l (eb t) Y := ex.trans ((le_A _ _).trans g)
  refine ⟨A (A (eb t) (dG (b.q i) M)) (dG (b.ev i) E'), .ap (ap_pt.2 ⟨⟨hi.le, (b.mono (Nat.le_succ i)).trans e1.le⟩, _, E', .hd ql m1 (.refl _) (.refl _), h1, .refl _⟩) (.refl _), ?_, ?_⟩
  · refine (A_lt (h2.1.trans_le o1') (A_lt (((sz_z hi M (by omega)).1 E1).trans_le o1') (ex.1.trans_lt (lt_A _ _)))).trans_le g.1
  · intro i' hi' e he
    have dMp : N.P i' e (dG (b.q i) M).1 → Cv N Y.1 i' e ∨ b.q i ≤ i' ∧ e < N.d i' Y.1 := fun he => by
      rcases cv_d hq hi' (.of he) with ⟨u1, u2⟩ | ⟨u1, _⟩ | h
      · refine .inr ⟨u1, (u2.trans_lt ?_).trans_le (ds_le Y u1 hi')⟩
        have := dM.1
        rw [dG_lo _ hq, dG_lo _ hq] at this
        exact this.trans dY
      · rcases dM.2 i' hi' e he with h | h
        · exact p1 i' u1.le e h
        · exact .inl (.inr (cv_o hi' h))
      · exact .inl (.inr h)
    rcases par_A hi' he with he | he | he
    · rcases par_A hi' he with he | he | he
      · exact (eY.2 i' hi' e he).imp_right fun h => .inr ⟨by omega, h.2⟩
      · exact (dMp he).imp_right .inr
      · exact .inl (.inr he)
    · rcases h2.2 i' hi' e he with h | h
      · exact (pts i' hi' e h).imp_right .inr
      · exact (gq_d hq fV i' hi' e h).imp_right .inr
    · exact .inl (.inr he)
/-- **A leaf up to `lam`, all copies**: any bound for a top, at most 1 for the other kinds. -/
theorem low_cm {A' : Ctx} (hA : ∀ f ∈ A', i < f.2) (hh : b.tp (i + 1) ∨ A'.length ≤ 1) (n) :
    ∀ C : Ctx, (∀ f ∈ C, i < f.2) → Cm b N (b.q i) (plug C (plug A' (it S i A' n))) (plug C (plug A' (pt S (i + 1) nil))) := by
  induction n with
  | zero => exact fun C _ => .of_rf (b.q_le i) (((left_im (b := b) (N := N) S nil (show i + 1 ≤ lam from hi)).plug A').plug C).c
  | succ n ih =>
    refine cm_all (S := S) (W := plug A' (it S i A' n)) hi A' fun C hC => ?_
    have hC' : ∀ f ∈ C, i < f.2 := fun f hf => (hC f hf).1
    by_cases q : ∀ f ∈ A', Hf b i f.2
    · refine cm_free hi (Rw N b (plug A' (it S i A' n)) (b.q i)) (fun V hV => im_free hi A' (base1 hi hV) q) C hC fun Y hY => ?_
      obtain ⟨E1, a, f⟩ := (ih C hC').rw (b.q_le i) hY
      obtain ⟨V, c, d⟩ := out (b.q_le i) C (fun f hf => b.q_lt (hC' f hf) hi.le) a
      exact ⟨V, c, gq_d' (b.q_le i) d f⟩
    · push Not at q
      obtain ⟨f, hf, q⟩ := q
      have hf' := hA f hf
      have q' : b.Co f.2 ∧ ¬ b.q i < b.q f.2 := by by_contra r; exact q ⟨hf', fun c => by by_contra r'; exact r ⟨c, r'⟩⟩
      have qe : b.q f.2 = b.q i := by have := b.q_mono hf'.le hi.le; omega
      have : A' = [f] := by
        rcases hh with hh | hh
        · exfalso
          have := b.q_co q'.1
          have := b.q_su hi.le
          have := b.up _ hh hi
          have := b.mono (show i + 1 + 1 ≤ f.2 by
            rcases Nat.lt_or_ge (i + 1) f.2 with h | h
            · exact h
            · have e : f.2 = i + 1 := by omega
              have c := q'.1
              rw [e] at c
              exact absurd hh (c.resolve_left (by omega)))
          omega
        · match A', hf, hh with
          | [g], hf, _ => rw [List.mem_singleton.1 hf]
      subst this
      refine cm_free hi (Rw N b (pt S i (plug [f] (it S i [f] n))) (b.q i)) (fun V hV => base2 hi hf' q'.1 qe hV) C hC fun Y hY => ?_
      obtain ⟨Y0, a, d⟩ := out (b.q_le i) C (fun f hf => b.q_lt (hC' f hf) hi.le) hY
      obtain ⟨Y1, a1, d1⟩ := nh_of a (b.q_le i)
      obtain ⟨V, hV, fV⟩ := (ih [] (by simp)).rw (b.q_le i) a1.rw
      obtain ⟨V', h1, h2⟩ := pay2 hi hf' q'.1 qe a1 hV fV
      exact ⟨V', h1, gq_ld (b.q_le i) h2 (d1.trans d)⟩
theorem low_cl {A' A2 : Ctx} (hA : ∀ f ∈ A', i < f.2) (hA2 : ∀ f ∈ A2, i < f.2) (hh : b.tp (i + 1) ∨ A'.length ≤ 1) (n) :
    Cl b N i (plug (A' ++ A2) (it S i A' n)) (plug (A' ++ A2) (pt S (i + 1) nil)) := by
  intro k hk E hE
  have H := low_cm (b := b) (N := N) (S := S) hi hA hh n A2 hA2
  rw [← plug_app, ← plug_app] at H
  have hAA : ∀ f ∈ A' ++ A2, i < f.2 := fun f hf => (List.mem_append.1 hf).elim (hA f) (hA2 f)
  have na : ∀ k < b.q i, ∀ Y, ¬ Ap N b (plug (A' ++ A2) (pt S (i + 1) nil)) k Y := by
    intro k hk Y h
    have e1 := b.q_su hi.le
    rcases List.eq_nil_or_concat (A' ++ A2) with h' | ⟨C, ⟨P, j⟩, h'⟩
    · rw [h'] at h
      have := (ap_pt.1 h).1.2; omega
    · rw [List.concat_eq_append] at h'
      have hj := hAA (P, j) (by rw [h']; simp)
      rw [h', plug_app] at h
      have := (ap_pt.1 h).1.2
      have := b.q_lt (show i < j from hj) hi.le
      omega
  have low : ∀ V, Rw N b (plug (A' ++ A2) (pt S (i + 1) nil)) (b.q k) V → ∃ V', Rw N b (plug (A' ++ A2) (it S i A' n)) (b.q k) V' ∧
      Sf oG (dG (b.q k) V') (dG (b.q k) V) := fun V hV => by
    obtain ⟨V', a, f⟩ := H.low (b.q_le i) na hV (b.q_mono hk (by omega))
    exact ⟨V', a, Fa.dq (b.q_mono hk (by omega)) (b.q_le i) f⟩
  by_cases q : b.Co k
  · have k' : k < t := by have := b.lt; omega
    have : ∃ E', Ex N b k (plug (A' ++ A2) (it S i A' n)) E' ∧ Fa (l + 1) oG E' E := by
      rcases List.eq_nil_or_concat (A' ++ A2) with h | ⟨C, ⟨P, j⟩, h⟩
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h
        cases n with
        | zero => exact co_left q hE
        | succ n => exact co_row q k' (by omega) low E hE
      · rw [List.concat_eq_append] at h
        have e : ∀ X, plug (A' ++ A2) X = pt P j (plug C X) := fun X => by rw [h, plug_app]; rfl
        rw [e] at hE ⊢
        rw [e, e] at low
        exact co_row q k' le_rfl low E hE
    obtain ⟨E', a, f⟩ := this
    exact ⟨E', a, ent (sz_o _) (f.kp (kp_le _))⟩
  · obtain ⟨E', a, f⟩ := low E ((ex_tp q).1 hE)
    rw [b.q_tp q] at f
    exact ⟨E', (ex_tp q).2 a, f⟩
end low
end dom

/-! ## A leaf of a kind above `lam` -/
section dom2
variable {l lam t : ℕ} {E T : Type} [LinearOrder E] [LinearOrder T] {K : Col (Fn (l + 1)).D (Fin 2) E} {N : Fl K T} {β : Bk l lam t}
/-- Contents of a kind `i` between `l` and `t`: exponents stay below everything of a higher grade. -/
theorem entr {W M} (h : Ph N β W M) {i} (hi : lam < i) (hit : i < t) {x s : B N} (hs : Big i s) :
    ∃ E0, Ex N β i W E0 ∧ Fa (l + 1) (dG l M) E0 (A x s.g) := by
  induction W with
  | nil => exact ⟨eb i, (ex_nil hi).2 (.refl _), .mk' hs.2 (bs_lt _ _) (fun j hj e he => .inl (.inr (par_bs hj he))) fun j hj e he => .inl (.inr (par_pk hj he))⟩
  | pt S j X ih _ =>
    obtain ⟨E0, a, f⟩ := ih h.left
    refine ⟨_, (ex_hi hi).2 ⟨E0, a, .inr ⟨by omega, M, h, .refl _⟩⟩, .mk' (hs.1 _ (min_le_right _ _) _ (pt_d le_rfl M)) f.1 f.2 fun j' hj e he => ?_⟩
    exact (par_gc hj he).elim (fun h => .inr (.inl (.of h))) fun h => .inl (.inr h)
section high
variable {S : F} {i : ℕ} (hi : lam ≤ i) (hit : i < t)
include hi hit
theorem leaf_big {k E} (hk : i < k) (h : Ex N β k (pt S (i + 1) nil) E) : ∃ E0 s, Ex N β k S E0 ∧ Le (l + 1) (A E0 s.g) E ∧ Big i s := by
  obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi (by omega)).1 h
  · rw [hiG _ (by omega)] at d
    exact ⟨E0, G, a, d, big_eb (Nat.lt_succ_self i) ((ex_nil (by omega)).1 c)⟩
  · rw [min_eq_left (by omega)] at d
    exact ⟨E0, _, a, d, big_gc i⟩
/-- What stands in place of the leaf, in the exponent. -/
theorem base {A' n D} (hD : Ph N β (it S i A' n) D) {k E} (hk : i < k) (h : Ex N β k (pt S (i + 1) nil) E) :
    ∃ E', Ex N β k (it S i A' n) E' ∧ Fa (l + 1) (dG l D) E' E := by
  obtain ⟨E0, s, a, d, hs⟩ := leaf_big hi hit hk h
  cases n with
  | zero => exact ⟨E0, a, Fa.le ⟨lt_A _ _, fun j hj e he => .inl ((Cv.of he).lf hj)⟩ d⟩
  | succ n =>
    refine ⟨_, (ex_hi (by omega)).2 ⟨E0, a, .inr ⟨by omega, D, hD, .refl _⟩⟩, Fa.le (Sf.fa ⟨hs.1 _ (min_le_left _ _) _ (pt_d le_rfl D), fun j hj e he => ?_⟩ _) d⟩
    exact (par_gc hj he).elim (fun h => .inr (.of h)) fun h => .inl (.inr h)
theorem in_ex {A' n D} (hD : Ph N β (it S i A' n) D) {k} (hk : i < k) (A0 : Ctx) (hA : A0 = [] ∨ k = t ∧ ∀ f ∈ A0, f.2 = t) :
    ∀ E, Ex N β k (plug A0 (pt S (i + 1) nil)) E → ∃ E', Ex N β k (plug A0 (it S i A' n)) E' ∧ Fa (l + 1) (dG l D) E' E := by
  induction A0 using List.reverseRecOn with
  | nil => exact fun E hE => base hi hit hD hk hE
  | append_singleton B0 f ih =>
    intro E hE
    obtain ⟨rfl, hA⟩ := hA.resolve_left (by simp)
    obtain ⟨P, j⟩ := f
    obtain rfl : j = k := hA (P, j) (by simp)
    rw [plug_app] at hE ⊢
    obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, _⟩⟩ := (ex_hi (by omega)).1 hE
    · obtain ⟨G', c', f⟩ := ih (.inr ⟨rfl, fun f hf => hA f (by simp [hf])⟩) G c
      refine ⟨_, (ex_hi (by omega)).2 ⟨E0, a, .inl ⟨b, G', c', .refl _⟩⟩, Fa.le ?_ d⟩
      rw [hiG G' (by omega), hiG G (by omega)]; exact f.g.fa _
    · exact absurd ⟨rfl, rfl⟩ b
theorem in_big {k} (hk : i < k) (A0 : Ctx) (hA : A0 = [] ∨ k = t ∧ ∀ f ∈ A0, f.2 = t) {E} (hE : Ex N β k (plug A0 (pt S (i + 1) nil)) E) :
    ∃ x s, Le (l + 1) (A x s.g) E ∧ Big i s := by
  rcases List.eq_nil_or_concat A0 with rfl | ⟨B0, ⟨P, j⟩, rfl⟩
  · obtain ⟨E0, s, _, d, hs⟩ := leaf_big hi hit hk hE; exact ⟨E0, s, d, hs⟩
  · rw [List.concat_eq_append] at *
    obtain ⟨rfl, hA⟩ := hA.resolve_left (by simp)
    obtain rfl : j = k := hA (P, j) (by simp)
    rw [plug_app] at hE
    obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, _⟩⟩ := (ex_hi (by omega)).1 hE
    · rw [hiG _ (by omega)] at d; exact ⟨E0, G, d, big_eb hk (c.eb (by omega))⟩
    · exact absurd ⟨rfl, rfl⟩ b
theorem in_S (A0 : Ctx) (hA : ∀ f ∈ A0, lam < f.2) : ∀ M, Dm N β (plug A0 (pt S (i + 1) nil)) M → Ph N β S M := by
  induction A0 using List.reverseRecOn with
  | nil => exact fun M h => ((dm_hi (by omega)).1 h).left
  | append_singleton B0 f ih =>
    intro M h
    obtain ⟨P, j⟩ := f
    have hj : lam < j := hA (P, j) (by simp)
    rw [plug_app] at h
    obtain ⟨M1, E, _, b, _, d⟩ := ph_pt.1 ((dm_hi hj).1 h)
    exact (ih (fun f hf => hA f (by simp [hf])) M1 (b hj)).up ((le_A _ _).trans d)
theorem in_dm {A' n D} (hD : Ph N β (it S i A' n) D) {k} (hk : i < k) {U Eo : B N} (hU : Fa l (dG l D) D (A U Eo.g)) (A0 : Ctx)
    (hA : A0 = [] ∨ k = t ∧ ∀ f ∈ A0, f.2 = t) : ∀ M E, Dm N β (plug A0 (pt S (i + 1) nil)) M → Le l M D →
      Ex N β k (plug A0 (pt S (i + 1) nil)) E → Le (l + 1) E Eo →
      ∃ D', Dm N β (plug A0 (it S i A' n)) D' ∧ Le l D D' ∧ Fa l (dG l D) D' (A U Eo.g) := by
  induction A0 using List.reverseRecOn with
  | nil => exact fun M E _ _ _ _ => ⟨D, hD.dm, .refl _, hU⟩
  | append_singleton B0 f ih =>
    intro M E hM hMD hE hEo
    obtain ⟨rfl, hA⟩ := hA.resolve_left (by simp)
    obtain ⟨P, j⟩ := f
    obtain rfl : j = k := hA (P, j) (by simp)
    have hA' : B0 = [] ∨ j = j ∧ ∀ f ∈ B0, f.2 = j := .inr ⟨rfl, fun f hf => hA f (by simp [hf])⟩
    rw [plug_app] at hE hM ⊢
    obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, _⟩⟩ := (ex_hi (by omega)).1 hE
    · obtain ⟨M1, _, p, b1, _, d1⟩ := ph_pt.1 ((dm_hi (by omega)).1 hM)
      have m1 : Le l M1 D := ((le_A _ _).trans d1).trans hMD
      rw [hiG _ (by omega)] at d
      have gE : Le (l + 1) G Eo := ((le_g _ _).trans d).trans hEo
      obtain ⟨D', h1, h2, h3⟩ := ih hA' M1 G (b1 (by omega)) m1 c gE
      obtain ⟨G', c', f⟩ := in_ex hi hit hD hk B0 hA' G c
      refine ⟨A D' (dG (β.ev j) G'), (dm_hi (by omega)).2 (ph_pt.2 ⟨D', G', p.up (m1.trans h2), fun _ => h1, c', .refl _⟩), h2.trans (le_A _ _), ?_⟩
      rw [hiG G' (by omega)]
      exact (f.le gE).g.fa2 h3
    · exact absurd ⟨rfl, rfl⟩ b
theorem chain {A' : Ctx} {M E x s : B N} (hS : Ph N β S M) (hE : Le (l + 1) (A x s.g) E) (hs : Big i s)
    (out : ∀ n D, Ph N β (it S i A' n) D → Le l M D → Fa l oG D (A M E.g) → ∃ Y', Ph N β (plug A' (it S i A' n)) Y' ∧ Le l M Y' ∧ Fa l oG Y' (A M E.g)) :
    ∀ n, ∃ D, Ph N β (it S i A' n) D ∧ Le l M D ∧ Fa l oG D (A M E.g) := by
  intro n
  induction n with
  | zero => exact ⟨M, hS, .refl _, lt_A _ _, fun j hj e he => .inl ((Cv.of he).lf hj)⟩
  | succ n ih =>
    obtain ⟨D, a, b, c⟩ := ih
    obtain ⟨Y', h1, h2, h3⟩ := out n D a b c
    have : ∃ Ei, Ex N β i (plug A' (it S i A' n)) Ei ∧ Sf (dG l Y') (dG (β.ev i) Ei) E.g := by
      rcases hi.lt_or_eq with q | q
      · obtain ⟨Ei, e1, e2⟩ := entr h1 q hit (x := x) hs
        exact ⟨Ei, e1, by rw [hiG _ q]; exact (e2.le hE).g⟩
      · have c : ¬ β.Co i := fun h => h.elim (fun h => by omega) fun h => h (q ▸ β.tl)
        have e : β.ev i = l := q ▸ β.la
        refine ⟨Y', (ex_tp c).2 (.of h1 (.refl _)), ?_⟩
        rw [e]; exact ⟨pt_d le_rfl Y' E, fun j hj e he => .inr (.of he)⟩
    obtain ⟨Ei, e1, e2⟩ := this
    refine ⟨A Y' (dG (β.ev i) Ei), ph_pt.2 ⟨Y', Ei, hS.up h2, fun _ => h1.dm, e1, .refl _⟩, h2.trans (le_A _ _), ?_⟩
    exact (e2.fa2 h3.o).shut (gq_d le_rfl h3) le_rfl
/-- The frames that such a leaf may pass: at most one, or all of kind `t`. -/
def Fr (t i : ℕ) (A' : Ctx) : Prop := A' = [] ∨ ∃ A0 P e, A' = A0 ++ [(P, e)] ∧ i < e ∧ (A0 = [] ∨ e = t ∧ ∀ f ∈ A0, f.2 = t)
theorem core {A'} (hA : Fr t i A') (n) {Y} (hY : Ph N β (plug A' (pt S (i + 1) nil)) Y) :
    ∃ Y' D, Ph N β (plug A' (it S i A' n)) Y' ∧ Fa l oG Y' Y ∧ Ph N β (it S i A' n) D ∧ Fa l oG D Y := by
  rcases hA with rfl | ⟨A0, P, e, rfl, he, hA⟩
  · obtain ⟨M, E, a, _, c, d⟩ := ph_pt.1 hY
    rw [hiG _ (by omega)] at d
    obtain ⟨D, h1, _, h3⟩ := chain hi hit (A' := []) a ((ex_nil (by omega)).1 c) (big_pk i) (fun n D h1 h2 h3 => ⟨D, h1, h2, h3⟩) n
    exact ⟨D, D, h1, h3.le d, h1, h3.le d⟩
  · rw [plug_app] at hY
    obtain ⟨M, E, a, b, c, d⟩ := ph_pt.1 hY
    rw [hiG _ (by omega)] at d
    have b := b (by omega)
    obtain ⟨x, s, hE, hs⟩ := in_big hi hit he A0 hA c
    have out : ∀ n D, Ph N β (it S i (A0 ++ [(P, e)]) n) D → Le l M D → Fa l oG D (A M E.g) →
        ∃ Y', Ph N β (plug (A0 ++ [(P, e)]) (it S i (A0 ++ [(P, e)]) n)) Y' ∧ Le l M Y' ∧ Fa l oG Y' (A M E.g) := by
      intro n D h1 h2 h3
      obtain ⟨E', c', f⟩ := in_ex hi hit h1 he A0 hA E c
      obtain ⟨D', g1, g2, g3⟩ := in_dm hi hit h1 he h3.o A0 hA M E b h2 c (.refl _)
      rw [plug_app]
      refine ⟨A D' (dG (β.ev e) E'), ph_pt.2 ⟨D', E', a.up (h2.trans g2), fun _ => g1, c', .refl _⟩, (h2.trans g2).trans (le_A _ _), ?_⟩
      rw [hiG E' (by omega)]
      exact (f.g.fa2 g3).shut (gq_d le_rfl h3) le_rfl
    have hS : Ph N β S M := in_S hi hit A0 (fun f hf => by
      rcases hA with rfl | ⟨_, hA⟩
      · cases hf
      · rw [hA f hf]; omega) M b
    obtain ⟨D, h1, h2, h3⟩ := chain hi hit hS hE hs out n
    obtain ⟨Y', g1, _, g3⟩ := out n D h1 h2 h3
    exact ⟨Y', D, g1, g3.le d, h1, h3.le d⟩
end high

variable (β N) in
/-- For the frames of kinds above `lam` that a call has below it. -/
structure Ih (Z R' R : F) : Prop where
  h : ∀ M, Dm N β R M → Ph N β R M
  a : ∀ M, Ph N β R M → ∃ D, Ph N β Z D ∧ Fa l oG D M
  b : ∀ D, Ph N β Z D → ∀ k, lam < k → ∀ E, Ex N β k R E → ∃ E', Ex N β k R' E' ∧ Fa (l + 1) (dG l D) E' E
  c : Rf β (N := N) oG R' R
  w : ∀ k, k ≤ lam → β.Co k → ∀ E, Ex N β k R E → ∃ E', Ex N β k R' E' ∧ Fa (l + 1) oG E' E
theorem dl {x y : B N} (f : Fa l oG x y) : Sf oG (dG l x) (dG l y) := RoadFootMix.Fa.dl (sz_o l) f
theorem rf_hi {z : G N} {P j X R'} (hj : lam < j) (h : ∀ Y, Ph N β (pt P j X) Y → ∃ Y', Ph N β R' Y' ∧ Fa l z Y' Y) : Rf β z R' (pt P j X) :=
  ⟨h, fun k Y hY => by have := (ap_pt.1 hY).1.1; omega⟩
theorem Ih.up {Z R' R} (h : Ih N β Z R' R) (P) {j} (hj : lam < j) : Ih N β Z (pt P j R') (pt P j R) := by
  have ha : ∀ Y, Ph N β (pt P j R) Y → ∃ Y', Ph N β (pt P j R') Y' ∧ Fa l oG Y' Y := by
    intro Y hY
    obtain ⟨M, E, a, b, c, d⟩ := ph_pt.1 hY
    have hM := h.h M (b hj)
    obtain ⟨D, d1, d2⟩ := h.a M hM
    obtain ⟨E', c', f⟩ := h.b D d1 j hj E c
    obtain ⟨Y2, y1, y2⟩ := h.c.c M hM
    refine ⟨A (A M oG) (dG (β.ev j) E'), ph_pt.2 ⟨A M oG, E', a.up (le_A _ _), fun _ => y1.dm.up y2.join, c', .refl _⟩, ?_⟩
    rw [hiG _ hj] at d ⊢
    exact ((f.g.fa2 (z_fa (q := l) (E.pt 1)).o).shut (gq_d le_rfl (d2.le (le_A _ _))) le_rfl).le d
  refine ⟨fun M => (dm_hi hj).1, fun Y hY => ?_, fun D hD k hk E hE => ?_, rf_hi hj ha, fun k hk q => co_row q (by have := β.lt; omega) le_rfl (.of (β.q_le k) (rf_hi hj ha) fun _ _ _ => sz_o _)⟩
  · obtain ⟨M, E, _, b, _, d⟩ := ph_pt.1 hY
    obtain ⟨D, d1, d2⟩ := h.a M (h.h M (b hj))
    exact ⟨D, d1, (d2.le (le_A _ _)).le d⟩
  · obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi hk).1 hE
    · obtain ⟨G', c', f⟩ := h.b D hD j hj G c
      refine ⟨_, (ex_hi hk).2 ⟨E0, a, .inl ⟨b, G', c', .refl _⟩⟩, Fa.le ?_ d⟩
      rw [hiG G' hj, hiG G hj]; exact f.g.fa _
    · obtain ⟨V', c', f⟩ := ha V c
      exact ⟨_, (ex_hi hk).2 ⟨E0, a, .inr ⟨b, V', c', .refl _⟩⟩, (((dl f).gc _).fa E0).o.le d⟩
theorem Ih.cl {Z R' R} (h : Ih N β Z R' R) : Cl β N lam R' R := fun k hk Y hY => by
  by_cases q : β.Co k
  · obtain ⟨Y', a, f⟩ := h.w k hk q Y hY
    exact ⟨Y', a, ent (sz_o _) (f.kp (kp_le _))⟩
  · obtain ⟨Y', a, f⟩ := h.c.im ((ex_tp q).1 hY) fun j _ _ => sz_o j
    exact ⟨Y', (ex_tp q).2 a, ent (sz_o _) (by rw [RoadFootMix.kp, if_pos (β.lo hk)]; exact f)⟩
theorem Cl.dn {i i' R' R} (h : Cl β N i R' R) (hi : i' ≤ i) : Cl β N i' R' R := fun k hk => h k (hk.trans hi)
theorem Ih.fin {Z} (B' : Ctx) : ∀ {R' R}, Ih N β Z R' R → Cl β N 0 (plug B' R') (plug B' R) := by
  induction B' with
  | nil => exact fun h => h.cl.dn (Nat.zero_le _)
  | cons f B' ih =>
    intro R' R h
    obtain ⟨P, j⟩ := f
    rcases Nat.lt_or_ge lam j with q | q
    · exact ih (h.up P q)
    · exact ((h.cl.up le_rfl P q).plug B').cl
theorem high_go {S i} (hi : lam ≤ i) (hit : i < t) {A' : Ctx} (hA : Fr t i A') (n) :
    Ih N β (it S i A' n) (plug A' (it S i A' n)) (plug A' (pt S (i + 1) nil)) := by
  have hc : ∀ Y, Ph N β (plug A' (pt S (i + 1) nil)) Y → ∃ Y', Ph N β (plug A' (it S i A' n)) Y' ∧ Fa l oG Y' Y := fun Y hY => by
    obtain ⟨Y', _, a, b, _⟩ := core hi hit hA n hY; exact ⟨Y', a, b⟩
  have hr : Rf β (N := N) oG (plug A' (it S i A' n)) (plug A' (pt S (i + 1) nil)) := by
    rcases hA with rfl | ⟨A0, P, e, rfl, he, hA⟩
    · exact rf_hi (show lam < i + 1 by omega) hc
    · have e' : ∀ X, plug (A0 ++ [(P, e)]) X = pt P e (plug A0 X) := fun X => by rw [plug_app]; rfl
      rw [e', e'] at hc ⊢; exact rf_hi (by omega) hc
  refine ⟨fun M hM => ?_, fun M hM => ?_, fun D hD k hk E hE => ?_, hr, fun k hk q => ?_⟩
  · rcases hA with rfl | ⟨A0, P, e, rfl, he, hA⟩
    · exact (dm_hi (by omega)).1 hM
    · rw [plug_app] at hM ⊢; exact (dm_hi (by omega)).1 hM
  · obtain ⟨_, D, _, _, a, b⟩ := core hi hit hA n hM; exact ⟨D, a, b⟩
  · rcases hA with rfl | ⟨A0, P, e, rfl, he, hA⟩
    · rcases Nat.lt_or_ge i k with q | q
      · exact base hi hit hD q hE
      · obtain ⟨E0, a, ⟨b, _⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi hk).1 hE
        · omega
        · obtain ⟨V', c', f⟩ := hc V c
          rw [min_eq_right (by omega)] at d
          cases n with
          | zero => exact ⟨E0, a, Fa.le ⟨lt_A _ _, fun j hj e he => .inl ((Cv.of he).lf hj)⟩ d⟩
          | succ n =>
            refine ⟨_, (ex_hi hk).2 ⟨E0, a, .inr ⟨by omega, V', c', .refl _⟩⟩, ?_⟩
            rw [min_eq_right q]
            exact (((dl f).gc _).fa E0).o.le d
    · rw [plug_app] at hE ⊢
      obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi hk).1 hE
      · obtain ⟨rfl, rfl⟩ := b
        obtain ⟨G', c', f⟩ := in_ex hi hit hD he A0 hA G c
        refine ⟨_, (ex_hi hk).2 ⟨E0, a, .inl ⟨⟨rfl, rfl⟩, G', c', .refl _⟩⟩, Fa.le ?_ d⟩
        rw [hiG G' (by omega), hiG G (by omega)]; exact f.g.fa _
      · obtain ⟨V', c', f⟩ := hc V (by rw [plug_app]; exact c)
        rw [plug_app] at c'
        exact ⟨_, (ex_hi hk).2 ⟨E0, a, .inr ⟨b, V', c', .refl _⟩⟩, (((dl f).gc _).fa E0).o.le d⟩
  · have k' : k < t := by have := β.lt; omega
    have hq : Qf β (N := N) oG (β.q k) (plug A' (it S i A' n)) (plug A' (pt S (i + 1) nil)) := .of (β.q_le k) hr fun _ _ _ => sz_o _
    rcases hA with rfl | ⟨A0, P, e, rfl, he, hA⟩
    · cases n with
      | zero => exact fun E hE => co_left q hE
      | succ n => exact co_row q k' (by omega) hq
    · have e' : ∀ X, plug (A0 ++ [(P, e)]) X = pt P e (plug A0 X) := fun X => by rw [plug_app]; rfl
      rw [e', e'] at hq ⊢; exact co_row q k' le_rfl hq

/-! ## The ranks -/
theorem exists_ph (W) : (∃ Y, Ph N β W Y) ∧ ∀ k, ∃ E, Ex N β k W E := by
  have ex : ∀ W, (∃ Y, Ph N β W Y) → (∀ k, β.Co k → ∃ E, Ex N β k W E) → ∀ k, ∃ E, Ex N β k W E := fun W ⟨Y, hY⟩ h k => by
    by_cases q : β.Co k
    · exact h k q
    · exact ⟨Y, (ex_tp q).2 (.of hY (.refl _))⟩
  induction W with
  | nil => exact ⟨⟨eb t, ph_nil.2 (.refl _)⟩, ex _ ⟨eb t, ph_nil.2 (.refl _)⟩ fun k q => ⟨eb k, (ex_nc q).2 (.refl _)⟩⟩
  | pt S j X i1 i2 =>
    obtain ⟨⟨Y1, a1⟩, b1⟩ := i1
    obtain ⟨⟨Y2, a2⟩, b2⟩ := i2
    obtain ⟨M, m1, m2⟩ := ex_join Y1 Y2
    obtain ⟨E, e⟩ := b2 j
    have hY : Ph N β (pt S j X) (A M (dG (β.ev j) E)) := ph_pt.2 ⟨M, E, a1.up m1.wk1, fun _ => a2.dm.up m2.wk1, e, .refl _⟩
    refine ⟨⟨_, hY⟩, ex _ ⟨_, hY⟩ fun k q => ?_⟩
    obtain ⟨E0, e0⟩ := b1 k
    by_cases c : j = t ∧ k = t
    · exact ⟨_, (ex_co q).2 ⟨E0, e0, .inl ⟨c, E, e, .refl _⟩⟩⟩
    · exact ⟨_, (ex_co q).2 ⟨E0, e0, .inr ⟨c, _, .of hY (.refl _), .refl _⟩⟩⟩
variable {m : ℕ → ℕ∞}
/-- **Every call falls.** -/
theorem call (h1 : ∀ i, 0 < i → i ≤ lam → β.tp i ∨ m i ≤ 1) (h2 : ∀ i, lam < i → i < t → m i ≤ 1) {w v} (hw : Kd t w)
    (s : Step (Bd m) w v) : Cl β N 0 v w := by
  cases s with
  | top => exact (left_im v nil (Nat.zero_le lam)).cl
  | zero P j B' S n => exact ((zero_im P j S n).plug B').cl
  | go A' B' S i n g =>
    obtain ⟨c, k⟩ := RoadFootSwallow.kd_plug.1 hw
    rcases Nat.lt_or_ge i lam with q | q
    · have cut : ∀ C : Ctx, (∀ f ∈ C, i < f.2) ∨ ∃ C1 P j C2, C = C1 ++ (P, j) :: C2 ∧ (∀ f ∈ C1, i < f.2) ∧ j ≤ i := by
        intro C
        induction C with
        | nil => exact .inl (by simp)
        | cons f C ih =>
          rcases Nat.lt_or_ge i f.2 with r | r
          · rcases ih with h | ⟨C1, P, j, C2, rfl, h, hj⟩
            · exact .inl (List.forall_mem_cons.2 ⟨r, h⟩)
            · exact .inr ⟨f :: C1, P, j, C2, rfl, List.forall_mem_cons.2 ⟨r, h⟩, hj⟩
          · exact .inr ⟨[], f.1, f.2, C, rfl, by simp, r⟩
      have hh : β.tp (i + 1) ∨ A'.length ≤ 1 := (h1 (i + 1) (Nat.succ_pos i) q).imp_right fun h => by
        have := g.2.1.trans h; exact_mod_cast this
      rcases cut B' with h | ⟨C1, P, j, C2, rfl, h, hj⟩
      · exact (low_cl (b := β) (N := N) q g.1 h hh n).dn (Nat.zero_le _)
      · have e : ∀ X, plug (A' ++ (C1 ++ (P, j) :: C2)) X = plug C2 (pt P j (plug (A' ++ C1) X)) := fun X => by
          rw [← List.append_assoc, plug_app]; rfl
        rw [e, e]
        exact (((low_cl (b := β) (N := N) q g.1 h hh n).up q.le P hj).plug C2).cl
    · rw [plug_app, plug_app]
      refine (high_go q k.2.1 ?_ n).fin B'
      rcases List.eq_nil_or_concat A' with rfl | ⟨A0, ⟨P, e⟩, rfl⟩
      · exact .inl rfl
      · rw [List.concat_eq_append] at *
        refine .inr ⟨A0, P, e, rfl, g.1 (P, e) (by simp), ?_⟩
        rcases Nat.lt_or_ge (i + 1) t with r | r
        · have := g.2.1.trans (h2 _ (by omega) r)
          left
          have : (A0 ++ [(P, e)]).length ≤ 1 := by exact_mod_cast this
          simpa using this
        · right
          have al : ∀ f ∈ A0 ++ [(P, e)], f.2 = t := fun f hf => by
            have a := g.1 f hf
            have b := (c f (List.mem_append_left _ hf)).2
            omega
          exact ⟨al (P, e) (by simp), fun f hf => al f (by simp [hf])⟩
theorem rank_le [WellFoundedLT E] (h1 : ∀ i, 0 < i → i ≤ lam → β.tp i ∨ m i ≤ 1) (h2 : ∀ i, lam < i → i < t → m i ≤ 1) {w}
    (a : Acc (Dn (Bd m)) w) (hw : Kd t w) : ∀ Y, Ex N β 0 w Y → a.rank ≤ typein (α := E) (· < ·) (N.D Y.1) := by
  induction a with
  | intro w a ih =>
    intro Y hY
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ?_
    obtain ⟨Y', a, f⟩ := call h1 h2 hw s 0 le_rfl Y hY
    refine (ih v s (RoadFootSwallow.kd_step hw s) Y' a).trans_lt ?_
    have := f.1
    rw [β.ev0, dG_lo _ (Nat.zero_le l), dG_lo _ (Nat.zero_le l), N.d0, N.d0] at this
    exact (typein_lt_typein _).2 (N.em_lt.lt_iff_lt.1 this)
end dom2

/-! ## Lists of bounds -/
section lists
open Classical
variable {m : ℕ → ℕ∞} {lam t : ℕ}
/-- The kinds with a bound of at least 2. -/
def big (m : ℕ → ℕ∞) : Set ℕ := {i | 2 ≤ m i}
/-- The blocks of a list of bounds. -/
noncomputable def blk (hl : lam < t) (h0 : lam = 0 ∨ 2 ≤ m lam) : Bk (lv (big m) lam) lam t where
  ev k := if k = 0 then 0 else if k ≤ lam then lv (big m) (k - 1) + 1 else lv (big m) lam + 1
  tp i := i = 0 ∨ 2 ≤ m i
  ev0 := by simp
  tp0 := .inl rfl
  up i h hi := by
    rcases Nat.eq_zero_or_pos i with rfl | p
    · by_cases q : 1 ≤ lam
      · simp [q, lv]
      · obtain rfl : lam = 0 := by omega
        simp [lv]
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have e : lv (big m) (i + 1) = lv (big m) i + 1 := lv_in (I := big m) (h.resolve_left (by omega))
      by_cases q : i + 1 + 1 ≤ lam
      · simp [q, hi, e]
      · obtain rfl : lam = i + 1 := by omega
        simp [e]
  st i h hi := by
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have : i ≠ 0 := fun e => h (.inl e); omega⟩
    have e : lv (big m) (i + 1) = lv (big m) i := lv_out _ (fun q => h (.inr q))
    have q : i + 1 + 1 ≤ lam := by
      by_contra q
      obtain rfl : lam = i + 1 := by omega
      exact h h0
    simp [q, hi, e]
  la := by
    rcases Nat.eq_zero_or_pos lam with rfl | p
    · simp [lv]
    · obtain ⟨i, rfl⟩ : ∃ j, lam = j + 1 := ⟨lam - 1, by omega⟩
      simp [lv_in (I := big m) (h0.resolve_left (by omega))]
  tl := h0
  hi j hj := by rw [if_neg (by omega), if_neg (by omega)]
  lt := hl
theorem le_one {i} (q : ¬ 2 ≤ m i) : m i ≤ 1 := by
  have : m i < 1 + 1 := by simpa [one_add_one_eq_two] using not_le.1 q
  exact ENat.lt_add_one_iff (by simp) |>.1 this
/-- **From above.** `lam` is the last kind below `t` with a bound of at least 2, or 0. Nothing is asked of the bounds below `lam`, nor of `m t`. -/
theorem start_le (hl : lam < t) (h0 : lam = 0 ∨ 2 ≤ m lam) (h2 : ∀ i, lam < i → i < t → m i ≤ 1)
    {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn (lv (big m) lam + 1)).D (Fin 2) E) : (ends_bd m (start t)).rank ≤ typeLT E := by
  obtain ⟨T, _, ⟨N⟩⟩ := ex_fl (lv (big m) lam + 1) (Fin 2) E K
  refine RoadFootOne.rank_up _ fun v s => ?_
  obtain ⟨k, rfl⟩ := RoadFootOne.first s rfl
  obtain ⟨Y, hY⟩ := (exists_ph (N := N) (β := blk hl h0) (pt nil 0 (it nil t [] k))).2 0
  refine (rank_le (N := N) (β := blk hl h0) (fun i p hi => ?_) h2 (w := pt nil 0 (it nil t [] k)) _ ⟨trivial, Nat.zero_le _, RoadFootSwallow.kd_it k⟩ Y hY).trans_lt (typein_lt_type _ _)
  by_cases q : 2 ≤ m i
  · exact .inl (.inr q)
  · exact .inr (le_one q)
/-- **The rule, from above.** For every list of bounds and every last kind: at most F nested once more than there are kinds with a bound of at
least 2 below the last one. -/
theorem upper (m : ℕ → ℕ∞) (s) {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn (lv (big m) s + 1)).D (Fin 2) E) :
    (ends_bd m (start (s + 1))).rank ≤ typeLT E := by
  let lam := Nat.findGreatest (fun i => 2 ≤ m i) s
  have hs : lam ≤ s := Nat.findGreatest_le _
  have h0 : lam = 0 ∨ 2 ≤ m lam := by
    by_cases e : lam = 0
    · exact .inl e
    · exact .inr (Nat.findGreatest_of_ne_zero (P := fun i => 2 ≤ m i) rfl e)
  have h3 : ∀ i, lam < i → i ≤ s → ¬ 2 ≤ m i := fun i h h' => Nat.findGreatest_is_greatest (P := fun i => 2 ≤ m i) h h'
  have mid : ∀ k, lam ≤ k → k ≤ s → lv (big m) k = lv (big m) lam := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ k h ih => exact fun q => by rw [lv_out (big m) (h3 (k + 1) (by omega) q), ih (by omega)]
  rw [mid s hs le_rfl] at K
  exact start_le (lam := lam) (by omega) h0 (fun i h h' => le_one (h3 i h (by omega))) K
/-- **The rule.** Any list of bounds, the last one at least 2 or none, `K` the number of kinds with a bound of at least 2. The word 0 (t + 2) has
exactly the size of F nested `K` times more. A bound 0 or 1 below a later one from 2 on does not count. -/
theorem start_eq {t} (ht : 0 < t) (h2 : 2 ≤ m t) {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn (lv (big m) t)).D (Fin 2) E) :
    (ends_bd m (start t)).rank = typeLT E := by
  refine le_antisymm ?_ (RoadFootRankTable.below (I := big m) (fun i hi => hi) rfl K)
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [lv_in (I := big m) h2] at K
  exact upper m s K
/-- The same, against the system without bounds. -/
theorem same {t} (ht : 0 < t) (h2 : 2 ≤ m t) : (ends_bd m (start t)).rank = (ends (start (lv (big m) t))).rank := by
  obtain ⟨E, _, _, ⟨K⟩⟩ := ex_fn (lv (big m) t) (Fin 2)
  rw [start_eq ht h2 K, RoadFootRankAll.start_eq _ K]
/-- A limit that counts: none, or at least 2. -/
def Cn (o : Option ℕ) : Prop := ∀ b, o = some b → 2 ≤ b
theorem cn_iff {m : ℕ → Option ℕ} {i} : i + 1 ∈ big (RoadFootWords.bound m) ↔ Cn (m (i + 2)) := by
  simp only [big, Set.mem_setOf_eq, RoadFootWords.bound]
  cases h : m (i + 2) with
  | none => simp [Cn]
  | some b => simp [Cn]
/-- **For plain words** (definitions of `RoadFootWords`). Limits `m j` for the jumps j = 2, …, t + 1, the last one at least 2 or none. Then 0 (t + 2)
has the rank that 0 (K + 2) has without any limit, `K` the number of these jumps with a limit of at least 2 or none. -/
theorem same_words (m : ℕ → Option ℕ) {t} (ht : 0 < t) (h : Cn (m (t + 1))) :
    (RoadFootWords.ends m (N := t + 2) (by omega)).rank =
      (RoadFootWords.ends (fun _ => none) (N := ((Finset.Icc 2 (t + 1)).filter fun j => Cn (m j)).card + 2) (by omega)).rank := by
  have e : ∀ t, lv (big (RoadFootWords.bound m)) t = ((Finset.Icc 2 (t + 1)).filter fun j => Cn (m j)).card := by
    intro t
    induction t with
    | zero => simp [lv]
    | succ t ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 2 ≤ t + 1 + 1), Finset.filter_insert]
      by_cases q : Cn (m (t + 1 + 1))
      · rw [if_pos q, Finset.card_insert_of_notMem (by simp), lv_in _ (cn_iff.2 q), ih]
      · rw [if_neg q, lv_out _ (fun h => q (cn_iff.1 h)), ih]
  rw [RoadFootWords.rank_start m t, RoadFootWords.rank_start _ _, RoadFootOne.no_bound (m := RoadFootWords.bound fun _ => none) (fun i => rfl), ← e t]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  exact same ht (cn_iff.2 h)
/-- The smallest cases that were open: (0, none, none), start 0 5, and (1, none, 0, none), start 0 6. Both have the rank of 0 4 without limits. -/
theorem zero_none_none : (RoadFootWords.ends (fun j => if j = 2 then some 0 else none) (N := 5) (by omega)).rank =
    (RoadFootWords.ends (fun _ => none) (N := 4) (by omega)).rank := by
  rw [RoadFootWords.rank_start _ 3, RoadFootWords.rank_start _ 2, RoadFootOne.no_bound (m := RoadFootWords.bound fun _ => none) (fun i => rfl),
    same (by omega) (cn_iff.2 (by simp [Cn]))]
  have h1 : (1 : ℕ) ∉ big (RoadFootWords.bound fun j => if j = 2 then some 0 else none) := fun h => absurd (cn_iff.1 h 0 (by simp)) (by omega)
  rw [lv_in _ (cn_iff.2 (by simp [Cn])), lv_in _ (cn_iff.2 (by simp [Cn])), lv_out _ h1]; rfl
theorem one_none_zero_none : (RoadFootWords.ends (fun j => if j = 2 then some 1 else if j = 4 then some 0 else none) (N := 6) (by omega)).rank =
    (RoadFootWords.ends (fun _ => none) (N := 4) (by omega)).rank := by
  rw [RoadFootWords.rank_start _ 4, RoadFootWords.rank_start _ 2, RoadFootOne.no_bound (m := RoadFootWords.bound fun _ => none) (fun i => rfl),
    same (by omega) (cn_iff.2 (by simp [Cn]))]
  have h1 : (1 : ℕ) ∉ big (RoadFootWords.bound fun j => if j = 2 then some 1 else if j = 4 then some 0 else none) := fun h => absurd (cn_iff.1 h 1 (by simp)) (by omega)
  have h3 : (2 + 1 : ℕ) ∉ big (RoadFootWords.bound fun j => if j = 2 then some 1 else if j = 4 then some 0 else none) := fun h => absurd (cn_iff.1 h 0 (by simp)) (by omega)
  rw [lv_in _ (cn_iff.2 (by simp [Cn])), lv_out _ h3, lv_in _ (cn_iff.2 (by simp [Cn])), lv_out _ h1]; rfl
end lists
end LogicUnity.CrossRepo.RoadFootRule

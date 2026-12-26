import LogicUnity.CrossRepo.RoadFootAllTerms
import LogicUnity.CrossRepo.RoadFootRule
import LogicUnity.CrossRepo.RoadFootOnesSize

/-!
# Any list of bounds that ends in 0 or 1: the upper half

One row, changed at the end; kinds 1, …, N, each with a bound (how many points a leaf of this kind may pass). `lam` is the last kind with a bound from 2
on (or 0), l the number of such kinds. Behind `lam` there are only bounds 0 and 1. `start_le`: the word 0 (N + 2) has at most the size that the list "none, l times,
then the bounds behind `lam`" gives. So a bound 0 or 1 that stands below a later bound from 2 on does not count here either.

*Up to `lam`*: the relations of `RoadFootRule` (rows seen from a level, debts, a row that becomes a number), but the values are sums in Buchholz's notation
(`RoadFootAllTerms`), and a child as seen from a closed kind is one term of the next level, D_(q+1) (Ω · grade + collapse), not a power at the top level: otherwise
the bound would be too large. *Behind `lam`*: as in `RoadFootOnesUp`, the entry of a point is D_l (M + Ω^(ofs + contents)), M with the parts of what stands
before the point.
-/

namespace LogicUnity.CrossRepo.RoadFootAll
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds RoadFootReachCount Relation Ordinal
open RnDilatorIteratedCollapse (CNF)
open RoadFootBuchholz (Bz nl sg pl lt_pl pl_lt pl_sg_lt sg_lt nl_le mem_pl nl_lt_sg le_pl' os os_mono os_pl os_sg pw_add pw_lt)
open RoadFootBuchholz.Bz (tp_lt lv_tp tp_mono)
open RoadFootAllTerms
open RoadFootRule (Bk)
open RoadFootOnesUp (Nu gr gr_lt gr_grade gr_bd ofs ofs_le lt_sg_of)
open RoadFootZerosUp (H H_spec om dn lt_of_arg arg_of_lt arg_le ma)
open RoadFootTwoAll (start)

variable {X : Type} [LinearOrder X] [WellFoundedLT X] {l lam t : ℕ} {B : Bz (l + 1) X} [hB : Tp B]

/-- The grade of a kind: the number of bounds 1 behind `lam` up to it. -/
def gd (l lam : ℕ) (ν : ℕ → ℕ) (k : ℕ) : ℕ := ν (l + (k - lam))
theorem gd_mono (ν) [hν : Nu l ν] {j k} (h : j ≤ k) : gd l lam ν j ≤ gd l lam ν k := hν.mono (by omega)
variable (B) in
/-- The value of the empty row: above all children of closed kinds. -/
noncomputable abbrev Rb (lam : ℕ) : Vl B := A (nv B) (ome l le_rfl (lam + 1))
/-- Rows seen from level k, as in `RoadFootRule`. -/
inductive Lw (lam : ℕ) (p : Vl B → Prop) (a : ℕ → Vl B → Prop) : ℕ → Vl B → Prop
  | of {k Y Y'} (h : p Y) (g : Le l Y Y') : Lw lam p a k Y'
  | ap {k Y Y'} (h : a k Y) (g : Le l Y Y') : Lw lam p a k Y'
  | dn {k j x Y Y'} (c : k < j) (d : j ≤ l) (h : Lw lam p a j Y) (e : Le l (Rb B lam) x) (g : Le l (A x (dG j Y)) Y') : Lw lam p a k Y'
  | hd {k x Y Y'} (c : k < l) (h : Lw lam p a k Y) (e : Le l (Rb B lam) x) (g : Le l (A x (dG k Y)) Y') : Lw lam p a k Y'
variable (B) in
structure Dq where
  ph : Vl B → Prop
  ex : ℕ → Vl B → Prop
  et : ℕ → Vt B → Prop
  ap : ℕ → Vl B → Prop
variable (b : Bk l lam t) (ν : ℕ → ℕ)
/-- s is an entry of a point of kind j behind M. -/
def Nt0 (d : Dq B) (j : ℕ) (M : Vl B) (s : En B) : Prop :=
  (j ≤ lam ∧ ∃ E, d.ex j E ∧ s = dG (b.ev j) E) ∨ (lam < j ∧ ∃ E, d.et j E ∧ s = dT ν (j - lam - 1) M E)
open Classical in
variable (B) in
noncomputable def DE : F → Dq B
  | nil => ⟨fun Y => Le l (Rb B lam) Y, fun k E => if b.Co k then Le (l + 1) (A (nv B) (ek (b.q k) k)) E else Lw lam (fun Y => Le l (Rb B lam) Y) (fun _ _ => False) (b.q k) E,
      fun _ _ => True, fun _ _ => False⟩
  | pt S j X =>
    let Q : Vl B → Prop := fun Y => ∃ M s, (DE S).ph M ∧ Nt0 b ν (DE X) j M s ∧ Le l (A M s) Y
    let a : ℕ → Vl B → Prop := fun k Y => (j ≤ lam ∧ b.ev j ≤ k + 1) ∧ ∃ M E, Lw lam (DE S).ph (DE S).ap k M ∧ (DE X).ex j E ∧ Le l (A M (dG (b.ev j) E)) Y
    ⟨Q, fun k E => if b.Co k then ∃ E0 V, (DE S).ex k E0 ∧ Lw lam Q a (b.q k) V ∧ Le (l + 1) (A E0 (gc (b.q k) (min j k) V)) E else Lw lam Q a (b.q k) E,
      fun k E => ∃ E0 V, (DE S).et k E0 ∧ Q V ∧ LeT (At E0 (gd l lam ν (min j k)) (dG l V)) E, a⟩
def Ph (W : F) (Y : Vl B) : Prop := (DE B b ν W).ph Y
/-- Contents of kinds up to `lam`. -/
def Ex (k : ℕ) (W : F) (Y : Vl B) : Prop := (DE B b ν W).ex k Y
/-- Contents of kinds behind `lam`. -/
def Et (k : ℕ) (W : F) (Y : Vt B) : Prop := (DE B b ν W).et k Y
def Ap (W : F) (k : ℕ) (Y : Vl B) : Prop := (DE B b ν W).ap k Y
def Rw (W : F) (k : ℕ) (Y : Vl B) : Prop := Lw lam (Ph b ν W) (Ap b ν W) k Y
def Nt (j : ℕ) (W : F) (M : Vl B) (s : En B) : Prop := Nt0 b ν (DE B b ν W) j M s
variable {b ν}
theorem ph_nil {Y : Vl B} : Ph b ν nil Y ↔ Le l (Rb B lam) Y := Iff.rfl
theorem ph_pt {S j X} {Y : Vl B} : Ph b ν (pt S j X) Y ↔ ∃ M s, Ph b ν S M ∧ Nt b ν j X M s ∧ Le l (A M s) Y := Iff.rfl
theorem ap_pt {S j X k} {Y : Vl B} : Ap b ν (pt S j X) k Y ↔ (j ≤ lam ∧ b.ev j ≤ k + 1) ∧ ∃ M E, Rw b ν S k M ∧ Ex b ν j X E ∧ Le l (A M (dG (b.ev j) E)) Y := Iff.rfl
theorem ex_tp {k W} {Y : Vl B} (h : ¬ b.Co k) : Ex b ν k W Y ↔ Rw b ν W (b.q k) Y := by
  cases W with
  | nil => exact iff_of_eq (if_neg h)
  | pt S j X => exact iff_of_eq (if_neg h)
theorem ex_nc {k} {Y : Vl B} (h : b.Co k) : Ex b ν k nil Y ↔ Le (l + 1) (A (nv B) (ek (b.q k) k)) Y := iff_of_eq (if_pos h)
theorem ex_co {k S j X} {Y : Vl B} (h : b.Co k) : Ex b ν k (pt S j X) Y ↔ ∃ E0 V, Ex b ν k S E0 ∧ Rw b ν (pt S j X) (b.q k) V ∧
    Le (l + 1) (A E0 (gc (b.q k) (min j k) V)) Y := iff_of_eq (if_pos h)
theorem et_nil {k} {Y : Vt B} : Et b ν k nil Y := trivial
theorem et_pt {k S j X} {Y : Vt B} : Et b ν k (pt S j X) Y ↔ ∃ E0 V, Et b ν k S E0 ∧ Ph b ν (pt S j X) V ∧ LeT (At E0 (gd l lam ν (min j k)) (dG l V)) Y := Iff.rfl
omit hB [LinearOrder X] [WellFoundedLT X] in
theorem ql {b : Bk l lam t} {k} (h : k ≤ lam) (q : b.Co k) : b.q k < l := by have := b.q_co q; have := b.lo h; omega
theorem Ph.up {W} {Y Y' : Vl B} (h : Ph b ν W Y) (g : Le l Y Y') : Ph b ν W Y' := by
  cases W with
  | nil => exact Le.trans (ph_nil.1 h) g
  | pt S j X => obtain ⟨M, s, a, c, d⟩ := ph_pt.1 h; exact ph_pt.2 ⟨M, s, a, c, d.trans g⟩
theorem Ph.left {S j X} {Y : Vl B} (h : Ph b ν (pt S j X) Y) : Ph b ν S Y := by
  obtain ⟨M, s, a, _, d⟩ := ph_pt.1 h; exact a.up ((le_A _ _).trans d)
theorem Ph.eb {W} {Y : Vl B} (h : Ph b ν W Y) : Le l (Rb B lam) Y := by
  induction W with
  | nil => exact h
  | pt S j X ih _ => exact ih h.left
theorem Rw.eb {W} : ∀ {k} {Y : Vl B}, Rw b ν W k Y → Le l (Rb B lam) Y := by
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

variable (b ν) in
/-- Rows fall, up to the parts of z. -/
structure Rf (z : En B) (R' R : F) : Prop where
  c : ∀ Y, Ph b ν R Y → ∃ Y', Ph b ν R' Y' ∧ Fa l z Y' Y
  a : ∀ k Y, Ap b ν R k Y → ∃ Y', Rw b ν R' k Y' ∧ Fa l z Y' Y
theorem Rf.im {z : En B} {R' R} (H : Rf b ν z R' R) {k Y} (h : Rw b ν R k Y) :
    (∀ j, k ≤ j → j ≤ l → Sz z j) → ∃ Y', Rw b ν R' k Y' ∧ Fa l z Y' Y := by
  induction h with
  | of h g => intro _; obtain ⟨Y', a, f⟩ := H.c _ h; exact ⟨Y', .of a (.refl _), f.le g⟩
  | ap h g => intro _; obtain ⟨Y', a, f⟩ := H.a _ _ h; exact ⟨Y', a, f.le g⟩
  | @dn k j x Y Y1 c d h e g ih =>
    intro hz
    obtain ⟨Y', a, f⟩ := ih fun j' q => hz j' (by omega)
    exact ⟨A x (dG j Y'), .dn c d a e (.refl _), ((ent d (hz j c.le d) f).fa x).le g⟩
  | @hd k x Y Y1 c h e g ih =>
    intro hz
    obtain ⟨Y', a, f⟩ := ih hz
    exact ⟨A x (dG k Y'), .hd c a e (.refl _), ((ent c.le (hz k le_rfl c.le) f).fa x).le g⟩
theorem ph_left (S j X) : Rf b ν (oG (B := B)) S (pt S j X) := by
  refine ⟨fun Y hY => ?_, fun k Y hY => ?_⟩
  · obtain ⟨M, s, a, _, d⟩ := ph_pt.1 hY; exact ⟨M, a, (fa_A _ _).le d⟩
  · obtain ⟨_, M, E, a, _, d⟩ := ap_pt.1 hY; exact ⟨M, a, (fa_A _ _).le d⟩
variable (b ν) in
/-- The outermost step is not `hd`. -/
def Nh (W : F) (k : ℕ) (Y : Vl B) : Prop := (∃ Y0, Ph b ν W Y0 ∧ Le l Y0 Y) ∨ (∃ Y0, Ap b ν W k Y0 ∧ Le l Y0 Y) ∨
  ∃ j x Y0, k < j ∧ j ≤ l ∧ Rw b ν W j Y0 ∧ Le l (Rb B lam) x ∧ Le l (A x (dG j Y0)) Y
theorem Nh.rw {W k} {Y : Vl B} (h : Nh b ν W k Y) : Rw b ν W k Y := by
  rcases h with ⟨Y0, a, g⟩ | ⟨Y0, a, g⟩ | ⟨j, x, Y0, c, d, a, e, g⟩
  exacts [.of a g, .ap a g, .dn c d a e g]
theorem co_left {k S j X} {Y : Vl B} (hk : b.Co k) (h : Ex b ν k (pt S j X) Y) : ∃ Y', Ex b ν k S Y' ∧ Fa (l + 1) oG Y' Y := by
  obtain ⟨E0, V, a, c, d⟩ := (ex_co hk).1 h; exact ⟨E0, a, (fa_A _ _).le d⟩

/-! ## Frames -/
variable (b ν) in
def Qf (z : En B) (k : ℕ) (R' R : F) : Prop := ∀ V, Rw b ν R k V → ∃ V', Rw b ν R' k V' ∧ Sf z (dG k V') (dG k V)
variable (b ν) in
/-- What a call gives inside the frames that it passes, seen from the kinds in `P`. -/
structure Im (P : ℕ → Prop) (z : En B) (R' R : F) : Prop where
  c : Rf b ν z R' R
  x : ∀ k ≤ lam, P k → b.Co k → ∀ E, Ex b ν k R E → ∃ E', Ex b ν k R' E' ∧ Fa (l + 1) z E' E
  t : ∀ k, lam < k → ∀ E, Et b ν k R E → ∃ E', Et b ν k R' E' ∧ FaT z E' E
variable {P : ℕ → Prop}
theorem Im.ex {z : En B} {R' R} (h : Im b ν P z R' R) {j} (jl : j ≤ lam) (hj : P j) (hz : ∀ k, b.ev j ≤ k → k ≤ l → Sz z k) :
    ∀ E, Ex b ν j R E → ∃ E', Ex b ν j R' E' ∧ Fa l z E' E := by
  intro E hE
  by_cases q : b.Co j
  · obtain ⟨E', a, f⟩ := h.x j jl hj q E hE; exact ⟨E', a, f.wk (Nat.le_succ l)⟩
  · obtain ⟨E', a, f⟩ := h.c.im ((ex_tp q).1 hE) (by rw [b.q_tp q]; exact hz)
    exact ⟨E', (ex_tp q).2 a, f⟩
theorem Im.nt {z : En B} {R' R} (h : Im b ν P z R' R) {j} (hj : P j) (hz : ∀ k, b.ev j ≤ k → k ≤ l → Sz z k) (ht : Szt z) {M s} (hs : Nt b ν j R M s) :
    ∃ s', Nt b ν j R' M s' ∧ Sf z s' s := by
  rcases hs with ⟨jl, E, hE, rfl⟩ | ⟨jl, E, hE, rfl⟩
  · obtain ⟨E', a, f⟩ := h.ex jl hj hz E hE
    exact ⟨_, .inl ⟨jl, E', a, rfl⟩, ent (b.lo jl) (hz _ le_rfl (b.lo jl)) f⟩
  · obtain ⟨E', a, f⟩ := h.t j jl E hE
    exact ⟨_, .inr ⟨jl, E', a, rfl⟩, t_fall ht f M⟩
theorem Im.ph {z : En B} {R' R} (h : Im b ν P z R' R) (S) {j} (hj : P j) (hz : ∀ k, b.ev j ≤ k → k ≤ l → Sz z k) (ht : Szt z) : Rf b ν z (pt S j R') (pt S j R) := by
  refine ⟨fun Y hY => ?_, fun k Y hY => ?_⟩
  · obtain ⟨M, s, a, c, d⟩ := ph_pt.1 hY
    obtain ⟨s', c', f⟩ := h.nt hj hz ht c
    exact ⟨_, ph_pt.2 ⟨M, s', a, c', .refl _⟩, (f.fa M).le d⟩
  · obtain ⟨u, M, E, a, c, d⟩ := ap_pt.1 hY
    obtain ⟨E', c', f⟩ := h.ex u.1 hj hz E c
    exact ⟨_, .ap (ap_pt.2 ⟨u, M, E', a, c', .refl _⟩) (.refl _), ((ent (b.lo u.1) (hz _ le_rfl (b.lo u.1)) f).fa M).le d⟩
theorem et_fall [Nu l ν] {z : En B} (hz : Sz z l) {S R' R j j'} (k) (hj : j' ≤ j) (h : ∀ Y, Ph b ν (pt S j R) Y → ∃ Y', Ph b ν (pt S j' R') Y' ∧ Fa l z Y' Y) :
    ∀ E, Et b ν k (pt S j R) E → ∃ E', Et b ν k (pt S j' R') E' ∧ FaT z E' E := fun E hE => by
  obtain ⟨E0, V, a, c, d⟩ := et_pt.1 hE
  obtain ⟨V', c', f⟩ := h V c
  exact ⟨_, et_pt.2 ⟨E0, V', a, c', .refl _⟩, (at_fa (d_lv le_rfl V').le (ent le_rfl hz f) (gd_mono ν (min_le_min_right k hj)) (fa_At _ _ _)).le d⟩
theorem ex_fall {z : En B} {S R' R j j' k} (kl : k ≤ lam) (q : b.Co k) (hj : min j' k ≤ min j k) (h : Qf b ν z (b.q k) (pt S j' R') (pt S j R)) :
    ∀ E, Ex b ν k (pt S j R) E → ∃ E', Ex b ν k (pt S j' R') E' ∧ Fa (l + 1) z E' E := fun E hE => by
  obtain ⟨E0, V, a, c, d⟩ := (ex_co q).1 hE
  obtain ⟨V', c', f⟩ := h V c
  exact ⟨_, (ex_co q).2 ⟨E0, V', a, c', .refl _⟩, ((Sf.gc (ql kl q) f hj).fa E0).le d⟩
theorem Im.up [Nu l ν] {z : En B} {R' R} (h : Im b ν P z R' R) (S) {j} (hj : P j) (hz : ∀ k, b.ev j ≤ k → k ≤ l → Sz z k) (ht : Szt z) (hl : Sz z l)
    (hC : ∀ k ≤ lam, P k → b.Co k → Qf b ν z (b.q k) (pt S j R') (pt S j R)) : Im b ν P z (pt S j R') (pt S j R) :=
  ⟨h.ph S hj hz ht, fun k kl hk q => ex_fall kl q le_rfl (hC k kl hk q), fun k _ => et_fall hl k le_rfl (h.ph S hj hz ht).c⟩
theorem Qf.of {z : En B} {R' R} {k} (hk : k ≤ l) (hc : Rf b ν z R' R) (hz : ∀ j, k ≤ j → j ≤ l → Sz z j) : Qf b ν z k R' R := fun V hV => by
  obtain ⟨V', a, f⟩ := hc.im hV hz
  exact ⟨V', a, ent hk (hz k le_rfl hk) f⟩
abbrev Tt : ℕ → Prop := fun _ => True
/-- A row that falls, with the same beginning. -/
theorem im_of [Nu l ν] {S R' R j j'} (hj : j' ≤ j) (h : Rf b ν (oG (B := B)) (pt S j' R') (pt S j R)) : Im b ν Tt (oG (B := B)) (pt S j' R') (pt S j R) :=
  ⟨h, fun k kl _ q => ex_fall kl q (min_le_min_right k hj) (.of (b.q_le k) h fun _ _ h => sz_o h), fun k _ => et_fall (sz_o le_rfl) k hj h.c⟩
theorem Im.upo [Nu l ν] {R' R} (h : Im b ν Tt (oG (B := B)) R' R) (S j) : Im b ν Tt (oG (B := B)) (pt S j R') (pt S j R) :=
  im_of le_rfl (h.ph S trivial (fun _ _ h => sz_o h) szt_o)
theorem Im.plug [Nu l ν] (A' : Ctx) : ∀ {R' R}, Im b ν Tt (oG (B := B)) R' R → Im b ν Tt (oG (B := B)) (plug A' R') (plug A' R) := by
  induction A' with
  | nil => exact fun h => h
  | cons f A' ih => exact fun h => ih (h.upo f.1 f.2)
variable (B b ν) in
/-- A call that closes at kind `i`. -/
def Cl (i : ℕ) (R' R : F) : Prop := ∀ k ≤ i, ∀ Y : Vl B, Ex b ν k R Y → ∃ Y', Ex b ν k R' Y' ∧ Sf oG (dG (b.ev k) Y') (dG (b.ev k) Y)
theorem Im.cl {R' R} (h : Im b ν Tt (oG (B := B)) R' R) : Cl B b ν 0 R' R := fun k hk Y hY => by
  have kl : k ≤ lam := by omega
  obtain ⟨Y', a, f⟩ := h.ex kl trivial (fun _ _ h => sz_o h) Y hY; exact ⟨Y', a, ent (b.lo kl) (sz_o (b.lo kl)) f⟩
/-- An outer frame whose contents fall. -/
theorem up1 [Nu l ν] {R' R} (S) {j} (hj' : j ≤ lam) (h : ∀ E : Vl B, Ex b ν j R E → ∃ E', Ex b ν j R' E' ∧ Sf oG (dG (b.ev j) E') (dG (b.ev j) E)) :
    Im b ν Tt (oG (B := B)) (pt S j R') (pt S j R) := by
  refine im_of le_rfl ⟨fun Y hY => ?_, fun k Y hY => ?_⟩
  · obtain ⟨M, s, a, c, d⟩ := ph_pt.1 hY
    rcases c with ⟨_, E, c, rfl⟩ | ⟨q, _⟩
    · obtain ⟨E', c', f⟩ := h E c
      exact ⟨_, ph_pt.2 ⟨M, _, a, .inl ⟨hj', E', c', rfl⟩, .refl _⟩, (f.fa M).le d⟩
    · omega
  · obtain ⟨u, M, E, a, c, d⟩ := ap_pt.1 hY
    obtain ⟨E', c', f⟩ := h E c
    exact ⟨_, .ap (ap_pt.2 ⟨u, M, E', a, c', .refl _⟩) (.refl _), (f.fa M).le d⟩

/-! ## A leaf of kind 0 -/
theorem left_im (S j X) : Im b ν Tt (oG (B := B)) S (pt S j X) :=
  ⟨ph_left S j X, fun _ _ _ q _ hE => co_left q hE, fun k _ E hE => by obtain ⟨E0, V, a, _, d⟩ := et_pt.1 hE; exact ⟨E0, a, (fa_At _ _ _).le d⟩⟩
theorem zero_im [Nu l ν] (P j S n) : Im b ν Tt (oG (B := B)) (rep P j S n) (pt P j (pt S 0 nil)) := by
  have L := left_im (B := B) (b := b) (ν := ν) S 0 nil
  have ha : ∀ n, Rf b ν (oG (B := B)) (rep P j S n) (pt P j (pt S 0 nil)) := by
    intro n
    refine ⟨fun Y hY => ?_, fun k Y hY => ?_⟩
    · obtain ⟨M, s, a, c, d⟩ := ph_pt.1 hY
      let J : Vl B → Prop := fun Y' => Fa l oG Y' (A M s) ∧ (lam < j → ∀ e ∈ Y'.p, B.lv e = l → B.arg e < B.arg s.x)
      have st : ∀ Y', (Y' = M ∨ J Y') → ∃ s', Nt b ν j S Y' s' ∧ J (A Y' s') := by
        intro Y' h
        have fY : Fa l oG Y' (A M s) := h.elim (fun h => h ▸ fa_A _ _) (·.1)
        rcases c with ⟨jl, E, hE, rfl⟩ | ⟨jl, E, hE, rfl⟩
        · obtain ⟨E', a, f⟩ := L.ex jl trivial (fun _ _ h => sz_o h) E hE
          exact ⟨_, .inl ⟨jl, E', a, rfl⟩, (ent (b.lo jl) (sz_o (b.lo jl)) f).fa2 fY, fun q => by omega⟩
        · obtain ⟨E', a, f⟩ := L.t j jl E hE
          have gY : ∀ e ∈ Y'.p, B.lv e = l → B.arg e < B.arg (dT ν (j - lam - 1) M E).x := h.elim (fun h e he q => t_ge (.inl (h ▸ he)) q) (·.2 jl)
          have x0 : (dT ν (j - lam - 1) Y' E').x < (dT ν (j - lam - 1) M E).x := by
            refine t_lt t_lv (fun e he q => he.elim (fun he => gY e he q) fun he => ?_) t_arg ((tp_lt B hB.le).2 (pl_lt.2 f.1))
            rcases (f.2 e he) with c | c
            · exact t_cvlt (c.sub fun _ a => List.mem_append_right _ a) q
            · exact t_cvlt c.o q
          have low : ∀ e ∈ Y'.p, B.lv e < l → Cv B (dT ν (j - lam - 1) M E).p e := fun e he q => by
            rcases fY.2 e he with c | c | c
            · refine c.trans fun y hy e' => ?_
              rcases mem_A.1 hy with hy | hy
              · exact .of (t_mem.2 (.inr ⟨.inl hy, by omega⟩))
              · exact .of hy
            · exact c.o
            · omega
          refine ⟨_, .inr ⟨jl, E', a, rfl⟩, Sf.fa2 ⟨x0, fun e he => ?_⟩ fY, fun _ e he q => ?_⟩
          · rcases t_mem.1 he with rfl | ⟨he | he, q⟩
            · exact .inl (.inl ⟨_, (dT ν (j - lam - 1) M E).mem, t_lv.trans t_lv.symm, x0.le⟩)
            · exact .inl (low e he q)
            · exact .inl ((f.2 e he).elim (fun c => t_cv (c.sub fun _ a => List.mem_append_right _ a) q.le) fun c => c.o)
          · rcases mem_A.1 he with he | he
            · exact gY e he q
            · rcases t_mem.1 he with rfl | ⟨_, q'⟩
              · exact arg_of_lt (t_lv.trans t_lv.symm) x0
              · omega
      have : ∃ Y', Ph b ν (rep P j S n) Y' ∧ J Y' := by
        clear hY d
        induction n with
        | zero => obtain ⟨s', h1, h2⟩ := st M (.inl rfl); exact ⟨_, ph_pt.2 ⟨M, s', a, h1, .refl _⟩, h2⟩
        | succ n ih => obtain ⟨Y', h, hJ⟩ := ih; obtain ⟨s', h1, h2⟩ := st Y' (.inr hJ); exact ⟨_, ph_pt.2 ⟨Y', s', h, h1, .refl _⟩, h2⟩
      obtain ⟨Y', h1, h2⟩ := this
      exact ⟨Y', h1, h2.1.le d⟩
    · obtain ⟨u, M, E, a, c, d⟩ := ap_pt.1 hY
      obtain ⟨E', c', f⟩ := L.ex u.1 trivial (fun _ _ h => sz_o h) E c
      have f := ent (b.lo u.1) (sz_o (b.lo u.1)) f
      have : ∃ Y', Rw b ν (rep P j S n) k Y' ∧ Fa l oG Y' (A M (dG (b.ev j) E)) := by
        clear hY d
        induction n with
        | zero => exact ⟨_, .ap (ap_pt.2 ⟨u, M, E', a, c', .refl _⟩) (.refl _), f.fa M⟩
        | succ n ih => obtain ⟨Y', h1, h2⟩ := ih; exact ⟨_, .ap (ap_pt.2 ⟨u, Y', E', h1, c', .refl _⟩) (.refl _), f.fa2 h2⟩
      obtain ⟨Y', h1, h2⟩ := this
      exact ⟨Y', h1, h2.le d⟩
  refine ⟨ha n, fun k kl _ q E hE => ?_, fun k _ E hE => ?_⟩
  · obtain ⟨E0, V, a, c, d⟩ := (ex_co q).1 hE
    have hv := fun n => Qf.of (b.q_le k) (ha n) (fun _ _ h => sz_o h) V c
    have : ∃ Y', Ex b ν k (rep P j S n) Y' ∧ Fa (l + 1) oG Y' (A E0 (gc (b.q k) (min j k) V)) := by
      clear hE d
      induction n with
      | zero => obtain ⟨V', c', f⟩ := hv 0; exact ⟨_, (ex_co q).2 ⟨E0, V', a, c', .refl _⟩, (Sf.gc (ql kl q) f le_rfl).fa E0⟩
      | succ n ih =>
        obtain ⟨Y', h1, h2⟩ := ih
        obtain ⟨V', c', f⟩ := hv (n + 1)
        exact ⟨_, (ex_co q).2 ⟨Y', V', h1, c', .refl _⟩, (Sf.gc (ql kl q) f le_rfl).fa2 h2⟩
    obtain ⟨Y', h1, h2⟩ := this
    exact ⟨Y', h1, h2.le d⟩
  · obtain ⟨E0, V, a, c, d⟩ := et_pt.1 hE
    have hv := fun n => (ha n).c V c
    have : ∃ Y', Et b ν k (rep P j S n) Y' ∧ FaT oG Y' (At E0 (gd l lam ν (min j k)) (dG l V)) := by
      clear hE d
      induction n with
      | zero => obtain ⟨V', c', f⟩ := hv 0; exact ⟨_, et_pt.2 ⟨E0, V', a, c', .refl _⟩, at_fa (d_lv le_rfl V').le (ent le_rfl (sz_o le_rfl) f) le_rfl (fa_At _ _ _)⟩
      | succ n ih =>
        obtain ⟨Y', h1, h2⟩ := ih
        obtain ⟨V', c', f⟩ := hv (n + 1)
        exact ⟨_, et_pt.2 ⟨Y', V', h1, c', .refl _⟩, at_fa (d_lv le_rfl V').le (ent le_rfl (sz_o le_rfl) f) le_rfl h2⟩
    obtain ⟨Y', h1, h2⟩ := this
    exact ⟨Y', h1, h2.le d⟩

/-! ## Reading off the contents -/
theorem cv_lv {k} (hk : k ≤ l) {V : Vl B} {e} (h : Cv B (dG k V).p e) : B.lv e ≤ k := by
  rcases cv_d hk h with ⟨a, _⟩ | ⟨a, _⟩ | a
  · exact a.le
  · exact a.le
  · rw [(o1_arg a).1]; exact Nat.zero_le _
theorem up_in {k} (hk : k ≤ l) {V : Vl B} {e} (h : Cv B V.p e ∨ l ≤ B.lv e ∧ e < (dG (B.lv e) V).x) (he : B.lv e ≤ k) : Cv B (dG k V).p e := by
  rcases he.lt_or_eq with r | r
  · exact cv_d2 hk r (h.resolve_right (by omega))
  · have := h.elim (fun h => h.lt (by omega)) (·.2)
    exact cv_d1 hk r (by rw [← r]; exact this.le)
theorem cv_lift {p : List X} {V : Vl B} (H : ∀ e ∈ p, Cv B V.p e ∨ l ≤ B.lv e ∧ e < (dG (B.lv e) V).x) {e} (h : Cv B p e) :
    Cv B V.p e ∨ l ≤ B.lv e ∧ e < (dG (B.lv e) V).x := by
  rcases h with ⟨e', a, b, c⟩ | c
  · rcases H e' a with h | h
    · exact .inl (Cv.trans (.inl ⟨e', List.mem_singleton_self e', b, c⟩ : Cv B [e'] e) fun y hy _ => by rw [List.mem_singleton.1 hy]; exact h)
    · rw [← b] at h; exact .inr ⟨h.1, c.trans_lt h.2⟩
  · exact .inl (.inr c)
/-- A term that holds the collapse of `V1`, to level `q`, gives a value seen from each level `k ≤ q`. -/
theorem held {p : Vl B → Prop} {a k q} (hk : k ≤ q) (hq : q ≤ l) {V1 W x : Vl B} (h : Lw lam p a q V1) (hx : Le l (Rb B lam) x) {s : En B}
    (g : Le l (A x s) W) (hs : (dG q V1).x ≤ s.x) (hp : ∀ e ∈ (dG q V1).p, Cv B W.p e ∨ l ≤ B.lv e ∧ e < (dG (B.lv e) W).x) :
    ∃ V, Lw lam p a k V ∧ Ld k V W := by
  have lq : (dG q V1).x < (dG q W).x := by
    have := (hp _ (dG q V1).mem).elim (fun h => h.lt (by rw [d_lv hq]; exact hq)) (·.2)
    rwa [d_lv hq] at this
  rcases hk.lt_or_eq with r | rfl
  · refine ⟨A x (dG q V1), .dn r hq h hx (.refl _), Le.ld ⟨(A_le hs).trans g.1, fun e he => ?_⟩ (by omega)⟩
    rcases mem_A.1 he with he | he
    · exact (g.cv (Cv.of he).lf).imp_right fun h => ⟨by omega, h.2⟩
    · exact (hp e he).imp_right fun h => ⟨by omega, h.2⟩
  · exact ⟨V1, h, lq.le, fun e he r => (hp e ((d_mem hq).2 (.inr ⟨he, r⟩))).resolve_right (by omega)⟩
theorem ld_nil {k W} (hk : k ≤ l) {E' : Vl B} (h : Rw b ν W k E') : ∃ V, Rw b ν nil k V ∧ Ld k V E' :=
  ⟨Rb B lam, .of (ph_nil.2 (.refl _)) (.refl _), Le.ld (h.eb.wk hk) hk⟩
/-- What contents of a closed kind hold of the row. -/
theorem co_held {j X} {E' : Vl B} (jl : j ≤ lam) (hj : b.Co j) (h : Ex b ν j X E') : X = nil ∨
    ∃ V1 : Vl B, Rw b ν X (b.q j) V1 ∧ ∀ e ∈ (dG (b.q j) V1).p, Cv B E'.p e := by
  cases X with
  | nil => exact .inl rfl
  | pt S' j' X' =>
    obtain ⟨E0, V1, _, c1, d1⟩ := (ex_co hj).1 h
    refine .inr ⟨V1, c1, fun e he => (d1.cv (Cv.rt (.of ((gc_mem (ql jl hj)).2 (.inr he))))).resolve_right fun h => ?_⟩
    have := (dG (b.q j) V1).ok.lev e he; omega
theorem lam_of {j} (h : b.ev j ≤ l) : j ≤ lam := by by_contra r; have := b.hi j (by omega); omega
theorem inner {P j X k} {E : Vl B} (h : Rw b ν (pt P j X) k E) : b.ev j ≤ k → k ≤ l → ∃ E' : Vl B, Ex b ν j X E' ∧
    ∀ e ∈ (dG (b.ev j) E').p, Cv B E.p e ∨ l ≤ B.lv e ∧ e < (dG (B.lv e) E).x := by
  induction h with
  | of h g =>
    intro hj hk
    obtain ⟨M, s, _, c, d⟩ := ph_pt.1 h
    rcases c with ⟨_, E', c, rfl⟩ | ⟨r, _⟩
    · exact ⟨E', c, fun e he => (d.trans g).cv (Cv.of he).rt⟩
    · have := lam_of (b := b) (hj.trans hk); omega
  | ap h g =>
    intro hj hk
    obtain ⟨_, M, E', _, c, d⟩ := ap_pt.1 h
    exact ⟨E', c, fun e he => (d.trans g).cv (Cv.of he).rt⟩
  | dn a b0 h _ g ih =>
    intro hj hk
    obtain ⟨E', c, d⟩ := ih (by omega) b0
    exact ⟨E', c, fun e he => g.cv (up_in b0 (d e he) (by have := cv_lv (hj.trans hk) (.of he); omega)).rt⟩
  | hd a h _ g ih =>
    intro hj hk
    obtain ⟨E', c, d⟩ := ih hj hk
    exact ⟨E', c, fun e he => g.cv (up_in hk (d e he) ((cv_lv (hj.trans hk) (.of he)).trans hj)).rt⟩
theorem out_pt {P j X k} {M Y' : Vl B} {s : En B} (hY' : Rw b ν (pt P j X) k Y') (em : Le l (Rb B lam) M) (c : Nt b ν j X M s)
    (d : Le l (A M s) Y') (hj : k < b.ev j) (hk : k ≤ l) : ∃ V, Rw b ν X k V ∧ Ld k V Y' := by
  rcases c with ⟨jl, E1, c, rfl⟩ | ⟨jl, E1, c, rfl⟩
  · by_cases q : b.Co j
    · rcases co_held jl q c with rfl | ⟨V1, c1, pts⟩
      · exact ld_nil hk hY'
      · have e1 := b.q_co q
        refine held (by omega) (b.q_le j) c1 em d (lt_lv (B := B) (by rw [d_lv (b.q_le j), d_lv (b.lo jl)]; omega)).le fun e he => ?_
        exact d.cv (Cv.rt (cv_d2 (b.lo jl) (by have := cv_lv (b.q_le j) (.of he); omega) (pts e he)))
    · have c := (ex_tp q).1 c
      rw [b.q_tp q] at c
      exact ⟨Y', .dn hj (b.lo jl) c em d, .refl _⟩
  · cases X with
    | nil => exact ld_nil hk hY'
    | pt S' j' X' =>
      obtain ⟨E0, V, _, hV, g⟩ := et_pt.1 c
      have p : ∀ e ∈ (dG l V).p, Cv B (M.p ++ E1.p) e := fun e he => (g.cv (.of (mem_At.2 (.inr he)))).sub fun _ a => List.mem_append_right _ a
      refine held hk le_rfl (.of hV (.refl _)) em d (lt_of_arg (B := B) ((d_lv le_rfl V).trans t_lv.symm) (t_cvlt (p _ (dG l V).mem) (d_lv le_rfl V))).le fun e he => ?_
      exact d.cv (Cv.rt (t_cv (p e he) ((dG l V).ok.lev e he)))
theorem out1 {P j X k} {E : Vl B} (h : Rw b ν (pt P j X) k E) : k < b.ev j → k ≤ l → ∃ V, Rw b ν X k V ∧ Ld k V E := by
  induction h with
  | @of k Y Y' h g =>
    intro hj hk
    obtain ⟨M, s, a, c, d⟩ := ph_pt.1 h
    exact out_pt (.of h g) a.eb c (d.trans g) hj hk
  | @ap k Y Y' h g =>
    intro hj hk
    obtain ⟨⟨r, _⟩, M, E1, a, c, d⟩ := ap_pt.1 h
    exact out_pt (.ap h g) (Rw.eb a) (.inl ⟨r, E1, c, rfl⟩) (d.trans g) hj hk
  | @hd k x E1 Y' a h e0 g ih =>
    intro hj hk
    obtain ⟨V1, c, d⟩ := ih hj hk
    exact ⟨A x (dG k V1), .hd a c e0 (.refl _), Le.ld (le_in hk g d.1 fun e he => .inl (cv_z hk d (.of he))) hk⟩
  | @dn k j2 x E1 Y' a b0 h e0 g ih =>
    intro hj hk
    have hY' : Rw b ν (pt P j X) k Y' := .dn a b0 h e0 g
    rcases Nat.lt_or_ge j2 (b.ev j) with q | q
    · obtain ⟨V1, c, d⟩ := ih q b0
      exact ⟨A x (dG j2 V1), .dn a b0 c e0 (.refl _), Le.ld (le_in hk g d.1 fun e he => .inl (cv_z b0 d (.of he))) hk⟩
    · obtain ⟨E', c, H⟩ := inner h q b0
      have jl : b.ev j ≤ l := q.trans b0
      by_cases cj : b.Co j
      · have e1 := b.q_co cj
        rcases co_held (lam_of jl) cj c with rfl | ⟨V1, c1, pts⟩
        · exact ld_nil hk hY'
        · refine held (by omega) (b.q_le j) c1 e0 g (lt_lv (B := B) (by rw [d_lv (b.q_le j), d_lv b0]; omega)).le fun e he => ?_
          have u := cv_lv (b.q_le j) (.of he)
          exact g.cv (Cv.rt (up_in b0 (cv_lift H (cv_d2 jl (by omega) (pts e he))) (by omega)))
      · have c := (ex_tp cj).1 c
        rw [b.q_tp cj] at c
        refine held hj.le jl c e0 g ?_ fun e he => g.cv (Cv.rt (up_in b0 (H e he) ((cv_lv jl (.of he)).trans q)))
        rcases q.lt_or_eq with r | r
        · exact (lt_lv (B := B) (by rw [d_lv jl, d_lv b0]; exact r)).le
        · have := (H _ (dG _ _).mem).elim (fun h => h.lt (by rw [d_lv jl]; exact jl)) (·.2)
          rw [d_lv jl] at this; rw [← r]; exact this.le
/-- **From the value of a word to the values of the contents of its last points**, as far as the collapse to level `k` sees them. -/
theorem out {k X} (hk : k ≤ l) (A2 : Ctx) (hA : ∀ f ∈ A2, k < b.ev f.2) : ∀ {E : Vl B}, Rw b ν (plug A2 X) k E → ∃ V, Rw b ν X k V ∧ Ld k V E := by
  induction A2 generalizing X with
  | nil => exact fun h => ⟨_, h, .refl _⟩
  | cons f A2 ih =>
    intro E h
    obtain ⟨V1, a, b0⟩ := ih (X := pt f.1 f.2 X) (fun g hg => hA g (by simp [hg])) h
    obtain ⟨V, c, d⟩ := out1 a (hA f (by simp)) hk
    exact ⟨V, c, d.trans b0⟩

/-! ## A leaf of a kind up to `lam` -/
theorem big_in {q i} (hq : q < l) {x : Vl B} {s : En B} (hs : Big B q i s.x) {e} (h1 : B.lv e = q + 1) (h2 : B.arg e < B.arg s.x) :
    q + 1 ≤ B.lv e ∧ e < (dG (B.lv e) (A x s)).x := by
  refine ⟨h1.ge, lt_of_arg (by rw [d_lv (by omega)]) ?_⟩
  rw [d_arg (by omega)]
  exact (h2.trans_le (RoadFootZerosUp.le_ma B (mem_A.2 (.inr s.mem)) (h1 ▸ hs.1))).trans (lt_pl _ _)
/-- A row whose value is known, as contents of a closed kind: small, with the collapse of the value as the only new part. -/
theorem mk_ex {W} {V Vs : Vl B} {i} (il : i ≤ lam) (hi : b.Co i) (h : Rw b ν W (b.q i) V) (hd : Ld (b.q i) V Vs) {x : Vl B} {s : En B} (hs : Big B (b.q i) i s.x) :
    ∃ E0, Ex b ν i W E0 ∧ Fa (b.q i + 1) (dG (b.q i) Vs) E0 (A x s) := by
  have hq := ql il hi
  induction W generalizing V with
  | nil =>
    refine ⟨_, (ex_nc hi).2 (.refl _), .mk' (lt_of_big (ek_lv hq i) hs.1 (by rw [ek_arg hq]; exact hs.2.2)) ((nl_le _).trans_lt (lt_pl _ _))
      (fun e he => absurd he List.not_mem_nil) fun e he => .inr (.inr ?_)⟩
    rw [(ek_mem hq).1 he]
    exact big_in hq hs (ek_lv hq i) (by rw [ek_arg hq]; exact hs.2.2)
  | pt S j X ih _ =>
    obtain ⟨V', c, f⟩ := (ph_left (B := B) (ν := ν) (b := b) S j X).im h fun _ _ h => sz_o h
    have f' : Ld (b.q i) V' V := (f.toLe.wk (b.q_le i)).ld (b.q_le i)
    obtain ⟨E0, a, f⟩ := ih c (f'.trans hd)
    have u : B.arg (gc (b.q i) (min j i) V).x < B.arg s.x := by rw [gc_arg hq]; exact hs.2.1 _ (min_le_right _ _) V
    refine ⟨_, (ex_co hi).2 ⟨E0, V, a, h, .refl _⟩, .mk' (lt_of_big (gc_lv hq _ V) hs.1 u) f.1 f.2 fun e he => ?_⟩
    rcases (gc_mem hq).1 he with rfl | he
    · exact .inr (.inr (big_in hq hs (gc_lv hq _ V) u))
    · exact .inr (.inl (cv_z (b.q_le i) hd (.of he)))
/-- Rows seen from level `q` fall, up to parts of levels from `q` on below the collapse. The three ways to be seen are kept apart. -/
structure Cm (B : Bz (l + 1) X) [Tp B] (b : Bk l lam t) (ν : ℕ → ℕ) (q : ℕ) (R' R : F) : Prop where
  p : ∀ Y : Vl B, Ph b ν R Y → ∃ Y', Ph b ν R' Y' ∧ Fa q oG Y' Y
  d : ∀ j, q < j → j ≤ l → ∀ x Y : Vl B, Le l (Rb B lam) x → Rw b ν R j Y → ∃ Y', Rw b ν R' j Y' ∧ Fa q oG (A x (dG j Y')) (A x (dG j Y))
  a : ∀ Y : Vl B, Ap b ν R q Y → ∃ Y', Rw b ν R' q Y' ∧ Fa q oG Y' Y
theorem Cm.of_rf {q R' R} (hq : q ≤ l) (h : Rf b ν (oG (B := B)) R' R) : Cm B b ν q R' R := by
  refine ⟨fun Y hY => ?_, fun j c d x Y e hY => ?_, fun Y hY => ?_⟩
  · obtain ⟨Y', a, f⟩ := h.c Y hY; exact ⟨Y', a, f.wk hq⟩
  · obtain ⟨Y', a, f⟩ := h.im hY fun _ _ h => sz_o h
    exact ⟨Y', a, (ent d (sz_o d) f).fa x⟩
  · obtain ⟨Y', a, f⟩ := h.a q Y hY; exact ⟨Y', a, f.wk hq⟩
theorem Cm.rw {q R' R} (hq : q ≤ l) (H : Cm B b ν q R' R) : ∀ {Y : Vl B}, Rw b ν R q Y → ∃ Y', Rw b ν R' q Y' ∧ Fa q oG Y' Y := by
  have : ∀ {k} {Y : Vl B}, Rw b ν R k Y → k = q → ∃ Y', Rw b ν R' q Y' ∧ Fa q oG Y' Y := by
    intro k Y h
    induction h with
    | of h g => intro _; obtain ⟨Y', a, f⟩ := H.p _ h; exact ⟨Y', .of a (.refl _), f.le (g.wk hq)⟩
    | ap h g => rintro rfl; obtain ⟨Y', a, f⟩ := H.a _ h; exact ⟨Y', a, f.le (g.wk hq)⟩
    | dn c d h e g _ => rintro rfl; obtain ⟨Y', a, f⟩ := H.d _ c d _ _ e h; exact ⟨_, .dn c d a e (.refl _), f.le (g.wk hq)⟩
    | hd c h e g ih =>
      rintro rfl; obtain ⟨Y', a, f⟩ := ih rfl
      exact ⟨_, .hd c a e (.refl _), ((Fa.dq le_rfl hq f).fa _).le (g.wk hq)⟩
  exact fun {Y} h => this h rfl
theorem Cm.low {q R' R} (hq : q ≤ l) (H : Cm B b ν q R' R) (na : ∀ k < q, ∀ Y : Vl B, ¬ Ap b ν R k Y) {k} {Y : Vl B} (h : Rw b ν R k Y) :
    k ≤ q → ∃ Y', Rw b ν R' k Y' ∧ Fa q oG Y' Y := by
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
/-- What a number holds counts for the row. -/
theorem nh_of {R k} {Y : Vl B} (h : Rw b ν R k Y) : k ≤ l → ∃ Y2, Nh b ν R k Y2 ∧ Ld k Y2 Y := by
  induction h with
  | of h g => exact fun _ => ⟨_, .inl ⟨_, h, g⟩, .refl _⟩
  | ap h g => exact fun _ => ⟨_, .inr (.inl ⟨_, h, g⟩), .refl _⟩
  | dn c d h e g _ => exact fun _ => ⟨_, .inr (.inr ⟨_, _, _, c, d, h, e, g⟩), .refl _⟩
  | @hd k x Y Y' c h e g ih =>
    intro hk
    obtain ⟨Y2, a, f⟩ := ih hk
    have u : (dG k Y).x < (dG k Y').x := by
      have := (g.cv (Cv.of (dG k Y).mem).rt).elim (fun h => h.lt (by rw [d_lv hk]; exact hk)) (·.2)
      rwa [d_lv hk] at this
    exact ⟨Y2, a, f.trans ⟨u.le, fun e he q => (g.cv (cv_d2 hk q (.of he)).rt).resolve_right (by omega)⟩⟩
/-- The contents of the last point in a value that is not a number. -/
theorem nh_ex {P j X q} {Y : Vl B} (h : Nh b ν (pt P j X) q Y) (hj : b.ev j = q + 1) (hq : q < l) : ∃ (x : Vl B) (s : En B) (E1 : Vl B), Le l (Rb B lam) x ∧ Le l (A x s) Y ∧
    Ex b ν j X E1 ∧ (dG (b.ev j) E1).x ≤ s.x ∧ ∀ e, Cv B (dG (b.ev j) E1).p e → Cv B Y.p e ∨ q ≤ B.lv e ∧ e < (dG (B.lv e) Y).x := by
  have wk : ∀ {e}, (Cv B Y.p e ∨ l ≤ B.lv e ∧ e < (dG (B.lv e) Y).x) → Cv B Y.p e ∨ q ≤ B.lv e ∧ e < (dG (B.lv e) Y).x := fun h => h.imp_right fun h => ⟨by omega, h.2⟩
  have jl : b.ev j ≤ l := by omega
  rcases h with ⟨Y0, a, g⟩ | ⟨Y0, a, g⟩ | ⟨j2, x, Y0, c, d, a, e0, g⟩
  · obtain ⟨M, s, a, c, d⟩ := ph_pt.1 a
    rcases c with ⟨_, E1, c, rfl⟩ | ⟨r, _⟩
    · exact ⟨M, _, E1, a.eb, d.trans g, c, le_rfl, fun e he => wk ((d.trans g).cv he.rt)⟩
    · have := lam_of jl; omega
  · obtain ⟨_, M, E1, a, c, d⟩ := ap_pt.1 a
    exact ⟨M, _, E1, Rw.eb a, d.trans g, c, le_rfl, fun e he => wk ((d.trans g).cv he.rt)⟩
  · obtain ⟨E1, c1, H⟩ := inner a (by omega) d
    refine ⟨x, dG j2 Y0, E1, e0, g, c1, ?_, fun e he => wk (g.cv (Cv.rt (up_in d (cv_lift H he) (by have := cv_lv jl he; omega))))⟩
    rcases Nat.lt_or_ge (b.ev j) j2 with r | r
    · exact (lt_lv (B := B) (by rw [d_lv jl, d_lv d]; exact r)).le
    · have := (H _ (dG _ _).mem).elim (fun h => h.lt (by rw [d_lv jl]; exact jl)) (·.2)
      rw [d_lv jl] at this; rw [show j2 = b.ev j by omega]; exact this.le
theorem sf_new {q i} (hq : q < l) (V V0 : Vl B) : Sf (dG q V) (gc q i V) (gc q (i + 1) V0) := by
  have f := gc_gc hq V V0 (Nat.lt_succ_self i)
  refine ⟨f, fun e he => ?_⟩
  rcases (gc_mem hq).1 he with rfl | he
  · exact .inl (.inl ⟨_, (gc_mem hq).2 (.inl rfl), by rw [gc_lv hq, gc_lv hq], f.le⟩)
  · exact .inr (.of he)
/-- Frames that see more than level `q i`. -/
def Hf (b : Bk l lam t) (i k : ℕ) : Prop := i < k ∧ (b.Co k → b.q i < b.q k)
section low
variable [Nu l ν] {S : F} {i : ℕ} (hi : i < lam)
include hi
omit hB [LinearOrder X] [WellFoundedLT X] [Nu l ν] in
theorem qi_lt : b.q i < l := by have := b.q_su hi.le; have := b.lo (show i + 1 ≤ lam from hi); omega
omit [Nu l ν] in
theorem sz_z (V : Vl B) {k} (hk : b.q i < k) (kl : k ≤ l) : Sz (dG (b.q i) V) k := sz_d hk kl V
theorem im_free {V : Vl B} (C : Ctx) : ∀ {R' R}, Im b ν (Hf b i) (dG (b.q i) V) R' R → (∀ f ∈ C, Hf b i f.2) →
    Im b ν (Hf b i) (dG (b.q i) V) (plug C R') (plug C R) := by
  induction C with
  | nil => exact fun h _ => h
  | cons f C ih =>
    intro R' R h hC
    have hf := hC f (by simp)
    have hz : ∀ k, b.ev f.2 ≤ k → k ≤ l → Sz (dG (b.q i) V) k := fun k h kl => sz_z hi V ((b.q_lt hf.1 hi.le).trans_le h) kl
    have ht := szt_d (qi_lt (b := b) hi) V
    exact ih (h.up f.1 hf hz ht (sz_z hi V (qi_lt hi) le_rfl) fun k _ hk q => .of (b.q_le k) (h.ph f.1 hf hz ht) fun j h kl => sz_z hi V ((hk.2 q).trans_le h) kl)
      fun g hg => hC g (by simp [hg])
/-- **Paying.** Each value of the row bounds the collapse of some admissible new point. -/
theorem cm_free {R' R} (D : Vl B → Prop) (base : ∀ V, D V → Im b ν (Hf b i) (dG (b.q i) V) R' R) (C : Ctx) (hC : ∀ f ∈ C, Hf b i f.2)
    (py : ∀ Y, Rw b ν (plug C R) (b.q i) Y → ∃ V, D V ∧ Gq (b.q i) (dG (b.q i) V) Y) : Cm B b ν (b.q i) (plug C R') (plug C R) := by
  have im := fun V hV => im_free hi C (base V hV) hC
  refine ⟨fun Y hY => ?_, fun j c d x Y e hY => ?_, fun Y hY => ?_⟩
  · obtain ⟨V, hV, g⟩ := py Y (.of hY (.refl _))
    obtain ⟨Y', a, f⟩ := (im V hV).c.c Y hY
    exact ⟨Y', a, f.shut g (b.q_le i)⟩
  · obtain ⟨V, hV, g⟩ := py _ (.dn c d hY e (.refl _))
    obtain ⟨Y', a, f⟩ := (im V hV).c.im hY fun k h kl => sz_z hi V (c.trans_le h) kl
    exact ⟨Y', a, ((ent d (sz_z hi V c d) f).fa (q := l) x).shut g (b.q_le i)⟩
  · obtain ⟨V, hV, g⟩ := py Y (.ap hY (.refl _))
    obtain ⟨Y', a, f⟩ := (im V hV).c.a _ Y hY
    exact ⟨Y', a, f.shut g (b.q_le i)⟩
/-- All frames: one that sees no more than level `q i` closes. -/
theorem cm_all {W} (A' : Ctx) (h : ∀ C : Ctx, (∀ f ∈ C, Hf b i f.2) → Cm B b ν (b.q i) (plug C (plug A' (pt S i W))) (plug C (plug A' (pt S (i + 1) nil)))) (C : Ctx)
    (hC : ∀ f ∈ C, i < f.2) : Cm B b ν (b.q i) (plug C (plug A' (pt S i W))) (plug C (plug A' (pt S (i + 1) nil))) := by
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
      have := b.q_hi (show lam < j by omega); have := qi_lt (b := b) hi; omega
    have e : ∀ X, plug (C1 ++ (P, j) :: C2) X = plug C2 (pt P j (plug C1 X)) := fun X => by rw [plug_app]; rfl
    have H := h C1 h'
    rw [e, e]
    refine .of_rf (b.q_le i) (((up1 P jl fun E hE => ?_).plug C2).c)
    have low : Qf b ν (oG (B := B)) (b.q j) (plug C1 (plug A' (pt S i W))) (plug C1 (plug A' (pt S (i + 1) nil))) := fun V hV => by
      rw [qj] at hV ⊢
      obtain ⟨V', a, f⟩ := H.rw (b.q_le i) hV
      exact ⟨V', a, Fa.dq le_rfl (b.q_le i) f⟩
    have : ∃ E', Ex b ν j (plug C1 (plug A' (pt S i W))) E' ∧ Fa (l + 1) oG E' E := by
      rw [← plug_app, ← plug_app] at low
      rw [← plug_app] at hE ⊢
      rcases List.eq_nil_or_concat (A' ++ C1) with h | ⟨C, ⟨P, j'⟩, h⟩
      · rw [h] at low hE ⊢
        exact ex_fall jl cj (by omega) low E hE
      · rw [List.concat_eq_append] at h
        have e : ∀ X, plug (A' ++ C1) X = pt P j' (plug C X) := fun X => by rw [h, plug_app]; rfl
        rw [e] at hE ⊢
        rw [e, e] at low
        exact ex_fall jl cj le_rfl low E hE
    obtain ⟨E', a, f⟩ := this
    exact ⟨E', a, ent (b.lo jl) (sz_o (b.lo jl)) (f.wk (Nat.le_succ l))⟩
/-- An entry that falls, in a row. -/
theorem rf_nt {z : En B} {P X' X j' j} (hj' : j' ≤ j) (jl : j ≤ lam)
    (key : ∀ E1, Ex b ν j X E1 → ∃ E', Ex b ν j' X' E' ∧ Sf z (dG (b.ev j') E') (dG (b.ev j) E1)) : Rf b ν z (pt P j' X') (pt P j X) := by
  refine ⟨fun Y hY => ?_, fun k Y hY => ?_⟩
  · obtain ⟨M, s, a, c, d⟩ := ph_pt.1 hY
    rcases c with ⟨_, E1, c, rfl⟩ | ⟨r, _⟩
    · obtain ⟨E', c', f⟩ := key E1 c
      exact ⟨_, ph_pt.2 ⟨M, _, a, .inl ⟨hj'.trans jl, E', c', rfl⟩, .refl _⟩, (f.fa M).le d⟩
    · omega
  · obtain ⟨⟨_, u'⟩, M, E1, a, c, d⟩ := ap_pt.1 hY
    obtain ⟨E', c', f⟩ := key E1 c
    exact ⟨_, .ap (ap_pt.2 ⟨⟨hj'.trans jl, (b.mono hj').trans u'⟩, M, E', a, c', .refl _⟩) (.refl _), (f.fa M).le d⟩
theorem im_nt {V : Vl B} {P X' X j' j} (hj' : j' ≤ j) (jl : j ≤ lam)
    (key : ∀ E1, Ex b ν j X E1 → ∃ E', Ex b ν j' X' E' ∧ Sf (dG (b.q i) V) (dG (b.ev j') E') (dG (b.ev j) E1)) :
    Im b ν (Hf b i) (dG (b.q i) V) (pt P j' X') (pt P j X) := by
  have hc := rf_nt (P := P) hi hj' jl key
  exact ⟨hc, fun k kl hk q => ex_fall kl q (min_le_min_right k hj') (.of (b.q_le k) hc fun j h kl => sz_z hi V ((hk.2 q).trans_le h) kl),
    fun k _ => et_fall (sz_z hi V (qi_lt hi) le_rfl) k hj' hc.c⟩
theorem ent' {V : Vl B} {x y : Vl B} (h : Fa (b.q i + 1) (dG (b.q i) V) x y) : Sf (dG (b.q i) V) (dG (b.q i + 1) x) (dG (b.q i + 1) y) :=
  h.d le_rfl (qi_lt hi) fun e a c d => (sz_z hi V (Nat.lt_succ_self _) (qi_lt hi)).2 e c d y a
/-- The new point in a row. -/
theorem base1 {W} {V : Vl B} (hV : Rw b ν W (b.q i) V) : Im b ν (Hf b i) (dG (b.q i) V) (pt S i W) (pt S (i + 1) nil) := by
  have e1 := b.q_su hi.le
  have l1 := b.lo (show i + 1 ≤ lam from hi)
  have hq := qi_lt (b := b) hi
  refine im_nt hi (Nat.le_succ i) hi fun E1 c => ?_
  by_cases q : b.Co i
  · have q' := b.q_co q
    have : ∃ s : En B, Big B (b.q i) i s.x ∧ Le l (A (nv B) s) E1 := by
      by_cases r : b.Co (i + 1)
      · have r' := b.q_co r
        refine ⟨_, ?_, ((ex_nc r).1 c).wk (Nat.le_succ l)⟩
        rw [show b.q (i + 1) = b.q i by omega]; exact big_ek hq (Nat.lt_succ_self i)
      · exact ⟨_, big_ome hq (by omega), Rw.eb ((ex_tp r).1 c)⟩
    obtain ⟨s, hs, hE⟩ := this
    obtain ⟨E', h1, h2⟩ := mk_ex hi.le q hV (.refl _) (x := nv B) hs
    refine ⟨E', h1, ?_⟩
    rw [e1, ← q']
    exact ent' hi (h2.le (hE.wk hq))
  · refine ⟨V, (ex_tp q).2 hV, ?_⟩
    rw [← b.q_tp q]
    exact ⟨(sz_z hi V (by omega) l1).1 E1, fun _ he => .inr (.of he)⟩
/-- A point that sees no more than level `q i`, passed: the new point is the collapse of the row with the copy. -/
theorem base2 {W} {V : Vl B} {P j} (hj : i < j) (cj : b.Co j) (qj : b.q j = b.q i) (hV : Rw b ν (pt S i W) (b.q i) V) :
    Im b ν (Hf b i) (dG (b.q i) V) (pt P j (pt S i W)) (pt P j (pt S (i + 1) nil)) := by
  have hq := qi_lt (b := b) hi
  have ej := b.q_co cj
  have jl : j ≤ lam := lam_of (b := b) (by omega)
  refine im_nt hi le_rfl jl fun E1 hE => ?_
  obtain ⟨E0, V0, a, c, d⟩ := (ex_co cj).1 hE
  rw [min_eq_left (show i + 1 ≤ j from hj), qj] at d
  refine ⟨_, (ex_co cj).2 ⟨E0, V, a, by rw [qj]; exact hV, .refl _⟩, ?_⟩
  rw [min_eq_left hj.le, qj, ← ej, qj]
  exact ent' hi (((sf_new hq V V0).fa E0).le (d.wk (by omega)))
/-- **The row with the copy, rebuilt from what is seen of it.** Of `S` only its collapse is known, and that is enough. -/
theorem pay2 {W P j} {Y : Vl B} (hj : i < j) (cj : b.Co j) (qj : b.q j = b.q i) (hY : Nh b ν (pt P j (pt S (i + 1) nil)) (b.q i) Y)
    {V} (hV : Rw b ν W (b.q i) V) (fV : Fa (b.q i) oG V Y) : ∃ V', Rw b ν (pt S i W) (b.q i) V' ∧ Fa (b.q i) oG V' Y := by
  have e1 := b.q_su hi.le
  have ej := b.q_co cj
  have hq := b.q_le i
  have ql' := qi_lt (b := b) hi
  have jl : j ≤ lam := lam_of (b := b) (by omega)
  obtain ⟨x, s, E1, ex, g, c, o1', pts⟩ := nh_ex hY (by omega) ql'
  obtain ⟨E0, V1, _, c1, d1⟩ := (ex_co cj).1 c
  rw [qj] at c1 d1
  rw [min_eq_left (show i + 1 ≤ j from hj)] at d1
  obtain ⟨M, m1, m2⟩ := (ph_left (B := B) (b := b) (ν := ν) S (i + 1) nil).im c1 fun _ _ h => sz_o h
  have ee : b.ev j = b.q i + 1 := by omega
  have key : ∃ E', Ex b ν i W E' ∧ Sf (dG (b.q i) V) (dG (b.ev i) E') (dG (b.ev j) E1) := by
    by_cases q : b.Co i
    · have q' := b.q_co q
      obtain ⟨E', h1, h2⟩ := mk_ex hi.le q hV (.refl _) (x := E0) (big_gc ql' i V1)
      refine ⟨E', h1, ?_⟩
      rw [ee, ← q']
      exact ent' hi (h2.le (d1.wk (by omega)))
    · refine ⟨V, (ex_tp q).2 hV, ?_⟩
      rw [← b.q_tp q]
      exact ⟨(sz_z hi V (by omega) (b.lo jl)).1 E1, fun _ he => .inr (.of he)⟩
  obtain ⟨E', h1, h2⟩ := key
  have p1 : ∀ e, Cv B (dG (b.q i) V1).p e → Cv B Y.p e ∨ b.q i ≤ B.lv e ∧ e < (dG (B.lv e) Y).x := fun e he => by
    have u := cv_lv hq he
    have : Cv B E1.p e := (d1.cv (Cv.rt (he.sub fun y hy => (gc_mem ql').2 (.inr hy)))).resolve_right (by omega)
    exact pts e (cv_d2 (b.lo jl) (by omega) this)
  have dM : Sf oG (dG (b.q i) M) (dG (b.q i) V1) := Fa.dq hq le_rfl m2
  have eY : Le l (Rb B lam) Y := ex.trans ((le_A _ _).trans g)
  refine ⟨A (A (Rb B lam) (dG (b.q i) M)) (dG (b.ev i) E'), .ap (ap_pt.2 ⟨⟨hi.le, (b.mono (Nat.le_succ i)).trans e1.le⟩, _, E', .hd ql' m1 (.refl _) (.refl _), h1, .refl _⟩) (.refl _), ?_, fun e he => ?_⟩
  · exact (A_lt (h2.1.trans_le o1') (A_lt (((sz_z hi M (by omega) (b.lo jl)).1 E1).trans_le o1') (ex.1.trans_lt (lt_A _ _)))).trans_le g.1
  · rcases mem_A.1 he with he | he
    · rcases mem_A.1 he with he | he
      · exact (eY.2 e he).imp_right fun h => .inr ⟨by omega, h.2⟩
      · rcases dM.2 e he with h | h
        · exact (p1 e h).imp_right .inr
        · exact .inl h.o
    · rcases h2.2 e he with h | h
      · exact (pts e h).imp_right .inr
      · exact (gq_d hq fV e h).imp_right .inr
/-- **A leaf up to `lam`, all copies**: any bound for a top, at most 1 for the other kinds. -/
theorem low_cm {A' : Ctx} (hA : ∀ f ∈ A', i < f.2) (hh : b.tp (i + 1) ∨ A'.length ≤ 1) (n) :
    ∀ C : Ctx, (∀ f ∈ C, i < f.2) → Cm B b ν (b.q i) (plug C (plug A' (it S i A' n))) (plug C (plug A' (pt S (i + 1) nil))) := by
  induction n with
  | zero => exact fun C _ => .of_rf (b.q_le i) (((left_im (b := b) (B := B) (ν := ν) S (i + 1) nil).plug A').plug C).c
  | succ n ih =>
    refine cm_all (S := S) (W := plug A' (it S i A' n)) hi A' fun C hC => ?_
    have hC' : ∀ f ∈ C, i < f.2 := fun f hf => (hC f hf).1
    by_cases q : ∀ f ∈ A', Hf b i f.2
    · refine cm_free hi (Rw b ν (plug A' (it S i A' n)) (b.q i)) (fun V hV => im_free hi A' (base1 hi hV) q) C hC fun Y hY => ?_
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
      refine cm_free hi (Rw b ν (pt S i (plug [f] (it S i [f] n))) (b.q i)) (fun V hV => base2 hi hf' q'.1 qe hV) C hC fun Y hY => ?_
      obtain ⟨Y0, a, d⟩ := out (b.q_le i) C (fun f hf => b.q_lt (hC' f hf) hi.le) hY
      obtain ⟨Y1, a1, d1⟩ := nh_of a (b.q_le i)
      obtain ⟨V, hV, fV⟩ := (ih [] (by simp)).rw (b.q_le i) a1.rw
      obtain ⟨V', h1, h2⟩ := pay2 hi hf' q'.1 qe a1 hV fV
      exact ⟨V', h1, gq_ld (b.q_le i) h2 (d1.trans d)⟩
theorem low_cl {A' A2 : Ctx} (hA : ∀ f ∈ A', i < f.2) (hA2 : ∀ f ∈ A2, i < f.2) (hh : b.tp (i + 1) ∨ A'.length ≤ 1) (n) :
    Cl B b ν i (plug (A' ++ A2) (it S i A' n)) (plug (A' ++ A2) (pt S (i + 1) nil)) := by
  intro k hk E hE
  have kl : k ≤ lam := hk.trans hi.le
  have H := low_cm (B := B) (b := b) (ν := ν) (S := S) hi hA hh n A2 hA2
  rw [← plug_app, ← plug_app] at H
  have hAA : ∀ f ∈ A' ++ A2, i < f.2 := fun f hf => (List.mem_append.1 hf).elim (hA f) (hA2 f)
  have na : ∀ k < b.q i, ∀ Y : Vl B, ¬ Ap b ν (plug (A' ++ A2) (pt S (i + 1) nil)) k Y := by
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
  have low : ∀ V : Vl B, Rw b ν (plug (A' ++ A2) (pt S (i + 1) nil)) (b.q k) V → ∃ V', Rw b ν (plug (A' ++ A2) (it S i A' n)) (b.q k) V' ∧
      Sf oG (dG (b.q k) V') (dG (b.q k) V) := fun V hV => by
    obtain ⟨V', a, f⟩ := H.low (b.q_le i) na hV (b.q_mono hk (by omega))
    exact ⟨V', a, Fa.dq (b.q_mono hk (by omega)) (b.q_le i) f⟩
  by_cases q : b.Co k
  · have : ∃ E', Ex b ν k (plug (A' ++ A2) (it S i A' n)) E' ∧ Fa (l + 1) oG E' E := by
      rcases List.eq_nil_or_concat (A' ++ A2) with h | ⟨C, ⟨P, j⟩, h⟩
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h
        cases n with
        | zero => exact co_left q hE
        | succ n => exact ex_fall kl q (by omega) low E hE
      · rw [List.concat_eq_append] at h
        have e : ∀ X, plug (A' ++ A2) X = pt P j (plug C X) := fun X => by rw [h, plug_app]; rfl
        rw [e] at hE ⊢
        rw [e, e] at low
        exact ex_fall kl q le_rfl low E hE
    obtain ⟨E', a, f⟩ := this
    exact ⟨E', a, ent (b.lo kl) (sz_o (b.lo kl)) (f.wk (Nat.le_succ l))⟩
  · obtain ⟨E', a, f⟩ := low E ((ex_tp q).1 hE)
    rw [b.q_tp q] at f
    exact ⟨E', (ex_tp q).2 a, f⟩
end low

/-! ## A leaf of a kind above `lam` -/
/-- What stands in p lies below the entry s. -/
def Bl (s : En B) (p : List X) : Prop := ∀ e ∈ p, (B.lv e = l → B.arg e < B.arg s.x) ∧ (B.lv e < l → Cv B s.p e)
theorem bl_d {s : En B} {a y} (hs : B.arg s.x = pl a (sg y)) (hy : B.lv y = l + 1) {V : Vl B} (h : Bl s V.p) : Bl s (dG l V).p := fun e he => by
  rcases (d_mem le_rfl).1 he with rfl | ⟨a', b'⟩
  · refine ⟨fun _ => ?_, fun q => by rw [d_lv le_rfl] at q; omega⟩
    have : ma B l V.p < B.arg s.x := ma_lt (by rw [hs]; exact (nl_le _).trans_lt (lt_pl _ _)) fun y hy q => (h y hy).1 (le_antisymm (V.ok.lev y hy) q)
    rw [d_arg le_rfl]
    rw [hs] at this ⊢
    exact pl_sg_lt this (lt_lv (B := B) (by rw [hy, (H_spec B hB.le V.v).1]; exact Nat.lt_succ_self l))
  · exact ⟨fun q => by omega, (h e a').2⟩
theorem bl_t {M : Vl B} {E : Vt B} {r} : Bl (dT ν r M E) (M.p ++ E.p) := fun _ he =>
  ⟨t_ge (List.mem_append.1 he), fun q => .of (t_mem.2 (.inr ⟨List.mem_append.1 he, q⟩))⟩
theorem bl_new {s : En B} {a y} (ls : B.lv s.x = l) (hs : B.arg s.x = pl a (sg y)) {r} {M : Vl B} {E : Vt B} (h : Bl s (M.p ++ E.p))
    (hy : B.tp hB.le (pl (ofs B hB.le ν r) E.v) < y) : (dT ν r M E).x < s.x ∧ Bl s (dT ν r M E).p := by
  have f := t_lt (ν := ν) (r' := r) (M' := M) (E' := E) ls (fun e he q => (h e (List.mem_append.2 he)).1 q) hs hy
  refine ⟨f, fun e he => ?_⟩
  rcases t_mem.1 he with rfl | ⟨a, q⟩
  · exact ⟨fun _ => arg_of_lt (t_lv.trans ls.symm) f, fun q => by rw [t_lv] at q; omega⟩
  · exact ⟨fun q' => by omega, (h e (List.mem_append.2 a)).2⟩
theorem Bl.sf {s' s : En B} (f : s'.x < s.x) (ls : B.lv s.x = l) (ls' : B.lv s'.x = l) (h : Bl s s'.p) (z : En B) : Sf z s' s := ⟨f, fun e he => by
  rcases (s'.ok.lev e he).lt_or_eq with q | q
  · exact .inl ((h e he).2 q)
  · exact .inl (.inl ⟨_, s.mem, q.trans ls.symm, (lt_of_arg (q.trans ls.symm) ((h e he).1 q)).le⟩)⟩
/-- Contents of a row for a kind `k` behind `lam`, read off from one value of the row: all grades at most that of `k`. -/
theorem et_at [Nu l ν] (k) {W} {M : Vl B} (h : Ph b ν W M) : ∃ E : Vt B, Et b ν k W E ∧ E.v < sg (B.tp hB.le (om B hB.le (gd l lam ν k))) ∧ ∀ e ∈ E.p, e ∈ (dG l M).p := by
  induction W with
  | nil => exact ⟨nt B, trivial, nl_lt_sg _, fun e he => absurd he List.not_mem_nil⟩
  | pt S j X ih _ =>
    obtain ⟨E0, a, c, d⟩ := ih h.left
    refine ⟨_, et_pt.2 ⟨E0, M, a, h, .refl _⟩, ?_, fun e he => (mem_At.1 he).elim (d e) id⟩
    have := pl_sg_lt (a := E0.v) (a' := nl) (by rw [RoadFootZerosDown.nl_pl]; exact c) (gr_bd B hB.le (d_lv le_rfl M).le (gd_mono ν (min_le_right j k)))
    rwa [RoadFootZerosDown.nl_pl] at this
/-- The exponent of the new point is smaller. -/
theorem ofs_lt [Nu l ν] {i e} (hi : lam < i) (he : i < e) {v w : CNF X} (hv : v < sg (B.tp hB.le (om B hB.le (gd l lam ν i)))) :
    B.tp hB.le (pl (ofs B hB.le ν (i - lam - 1)) v) < B.tp hB.le (pl (ofs B hB.le ν (e - lam - 1)) w) := by
  refine (tp_lt B hB.le).2 (lt_of_lt_of_le ?_ ((ofs_le B hB.le ν (show i - lam - 1 + 1 ≤ e - lam - 1 by omega)).trans (le_pl' _ _)))
  rw [ofs, show l + 1 + (i - lam - 1) = l + (i - lam) by omega]
  exact pl_lt.2 hv
section high
variable [Nu l ν] {S : F} {i : ℕ} (hi : lam ≤ i)
include hi
/-- The new point: the row `Z` has a value D below the entry s; then the point of kind i with contents Z behind M lies below s too. -/
theorem new_nt {s : En B} {a : CNF X} {e : ℕ} {w : CNF X} (he : i < e) (ls : B.lv s.x = l) (hs : B.arg s.x = pl a (sg (B.tp hB.le (pl (ofs B hB.le ν (e - lam - 1)) w))))
    {M : Vl B} (hM : Bl s M.p) {Z} {D : Vl B} (hD : Ph b ν Z D) (bD : Bl s D.p) : ∃ s', Nt b ν i Z M s' ∧ B.lv s'.x = l ∧ s'.x < s.x ∧ Bl s s'.p := by
  have bd := bl_d hs (lv_tp B hB.le _) bD
  rcases hi.lt_or_eq with hi | rfl
  · obtain ⟨E, c1, c2, c3⟩ := et_at i hD
    obtain ⟨f, g⟩ := bl_new (ν := ν) (r := i - lam - 1) (M := M) (E := E) ls hs (fun e he => (List.mem_append.1 he).elim (hM e) fun he => bd e (c3 e he)) (ofs_lt hi he c2)
    exact ⟨_, .inr ⟨hi, E, c1, rfl⟩, t_lv, f, g⟩
  · have nc : ¬ b.Co lam := fun h => (h.resolve_left (lt_irrefl _)) b.tl
    refine ⟨_, .inl ⟨le_rfl, D, (ex_tp nc).2 (.of hD (.refl _)), rfl⟩, by rw [b.la]; exact d_lv le_rfl D, ?_, by rw [b.la]; exact bd⟩
    rw [b.la]
    exact lt_of_arg ((d_lv le_rfl D).trans ls.symm) ((bd _ (dG l D).mem).1 (d_lv le_rfl D))
theorem rf_hi {R' P j X} (hj : lam < j) (h : ∀ Y : Vl B, Ph b ν (pt P j X) Y → ∃ Y', Ph b ν R' Y' ∧ Fa l oG Y' Y) : Rf b ν (oG (B := B)) R' (pt P j X) :=
  ⟨h, fun k Y hY => by have := (ap_pt.1 hY).1.1; omega⟩
/-- Bound 0: the leaf passes nothing. -/
theorem high0 (n) : Im b ν Tt (oG (B := B)) (it S i [] n) (pt S (i + 1) nil) := by
  cases n with
  | zero => exact left_im S (i + 1) nil
  | succ n =>
    refine im_of (Nat.le_succ i) (rf_hi hi (by omega) fun Y hY => ?_)
    obtain ⟨M, s, a, c, d⟩ := ph_pt.1 hY
    rcases c with ⟨r, _⟩ | ⟨_, E1, _, rfl⟩
    · omega
    have b0 : Bl (dT ν (i + 1 - lam - 1) M E1) M.p := fun e he => bl_t e (List.mem_append_left _ he)
    have : ∃ D : Vl B, Ph b ν (it S i [] n) D ∧ Bl (dT ν (i + 1 - lam - 1) M E1) D.p := by
      induction n with
      | zero => exact ⟨M, a, b0⟩
      | succ n ih =>
        obtain ⟨D, h1, h2⟩ := ih
        obtain ⟨s', k1, _, _, k4⟩ := new_nt hi (Nat.lt_succ_self i) t_lv t_arg b0 h1 h2
        exact ⟨_, ph_pt.2 ⟨M, s', a, k1, .refl _⟩, fun e he => (mem_A.1 he).elim (b0 e) (k4 e)⟩
    obtain ⟨D, h1, h2⟩ := this
    obtain ⟨s', k1, k2, k3, k4⟩ := new_nt hi (Nat.lt_succ_self i) t_lv t_arg b0 h1 h2
    exact ⟨_, ph_pt.2 ⟨M, s', a, k1, .refl _⟩, ((k4.sf k3 t_lv k2 oG).fa M).le d⟩
/-- Bound 1: the leaf passes one point. -/
theorem high1 {P e} (he : i < e) (hg : gd l lam ν i < gd l lam ν (i + 1)) (n) : Im b ν Tt (oG (B := B)) (pt P e (it S i [(P, e)] n)) (pt P e (pt S (i + 1) nil)) := by
  refine im_of le_rfl (rf_hi hi (by omega) fun Y hY => ?_)
  obtain ⟨M, s, a, c, d⟩ := ph_pt.1 hY
  rcases c with ⟨r, _⟩ | ⟨_, E1, hE, rfl⟩
  · omega
  obtain ⟨E0, V, e0, hV, g⟩ := et_pt.1 hE
  rw [min_eq_left (show i + 1 ≤ e from he)] at g
  obtain ⟨MS, sS, m1, _, m3⟩ := ph_pt.1 hV
  set s := dT ν (e - lam - 1) M E1 with hs
  have cv : ∀ {e}, B.lv e ≤ l → Cv B E1.p e → (B.lv e = l → B.arg e < B.arg s.x) ∧ (B.lv e < l → Cv B s.p e) := fun q c =>
    have c := c.sub fun _ a => List.mem_append_right M.p a
    ⟨t_cvlt c, fun _ => t_cv c q⟩
  have b0 : Bl s M.p := fun e he => bl_t e (List.mem_append_left _ he)
  have b1 : Bl s E0.p := fun e he => cv (E0.ok.lev e he) (g.cv (.of (mem_At.2 (.inl he))))
  have b2 : Bl s (dG l V).p := fun e he => cv ((dG l V).ok.lev e he) (g.cv (.of (mem_At.2 (.inr he))))
  have b3 : Bl s MS.p := fun e he => by
    have c := m3.cv (Cv.of he).lf
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have u := c.elim (fun h => h.lt q.le) (·.2)
      rw [q] at u
      exact (arg_le (q.trans (d_lv le_rfl V).symm) u.le).trans_lt ((b2 _ (dG l V).mem).1 (d_lv le_rfl V))
    · exact (cv_d2 le_rfl q (c.resolve_right (by omega))).trans fun y hy r => (b2 y hy).2 (r ▸ q)
  have : ∃ E' : Vt B, Et b ν e (it S i [(P, e)] n) E' ∧ E'.v < E1.v ∧ Bl s E'.p := by
    induction n with
    | zero => exact ⟨E0, e0, (lt_pl _ _).trans_le g.1, b1⟩
    | succ n ih =>
      obtain ⟨E', h1, h2, h3⟩ := ih
      obtain ⟨f, k⟩ := bl_new (ν := ν) (r := e - lam - 1) (M := M) (E := E') t_lv t_arg (fun e he => (List.mem_append.1 he).elim (b0 e) (h3 e)) ((tp_lt B hB.le).2 (pl_lt.2 h2))
      have hD : Ph b ν (pt P e (it S i [(P, e)] n)) (A M (dT ν (e - lam - 1) M E')) := ph_pt.2 ⟨M, _, a, .inr ⟨by omega, E', h1, rfl⟩, .refl _⟩
      obtain ⟨s', k1, _, _, k4⟩ := new_nt hi he t_lv t_arg b3 hD fun e he => (mem_A.1 he).elim (b0 e) (k e)
      have hV' : Ph b ν (it S i [(P, e)] (n + 1)) (A MS s') := ph_pt.2 ⟨MS, s', m1, k1, .refl _⟩
      have bV := bl_d t_arg (lv_tp B hB.le _) (V := A MS s') fun e he => (mem_A.1 he).elim (b3 e) (k4 e)
      refine ⟨_, et_pt.2 ⟨E0, _, e0, hV', .refl _⟩, lt_of_lt_of_le ?_ g.1, fun e he => (mem_At.1 he).elim (b1 e) (bV e)⟩
      rw [min_eq_left he.le]
      exact pl_lt.2 (sg_lt (gr_grade B hB.le (d_lv le_rfl _).le (d_lv le_rfl _).le hg))
  obtain ⟨E', h1, h2, h3⟩ := this
  obtain ⟨f, k⟩ := bl_new (ν := ν) (r := e - lam - 1) (M := M) (E := E') t_lv t_arg (fun e he => (List.mem_append.1 he).elim (b0 e) (h3 e)) ((tp_lt B hB.le).2 (pl_lt.2 h2))
  exact ⟨_, ph_pt.2 ⟨M, _, a, .inr ⟨by omega, E', h1, rfl⟩, .refl _⟩, ((k.sf f t_lv t_lv oG).fa M).le d⟩
end high

/-! ## The ranks -/
theorem Cl.up1 [Nu l ν] {i R' R} (h : Cl B b ν i R' R) (hi : i ≤ lam) (P) {j} (hj : j ≤ i) : Im b ν Tt (oG (B := B)) (pt P j R') (pt P j R) :=
  RoadFootAll.up1 P (hj.trans hi) (h j hj)
theorem Cl.dn {i i' R' R} (h : Cl B b ν i R' R) (hi : i' ≤ i) : Cl B b ν i' R' R := fun k hk => h k (hk.trans hi)
variable {m : ℕ → ℕ∞}
/-- **Every call falls.** -/
theorem call [Nu l ν] (h1 : ∀ i, 0 < i → i ≤ lam → b.tp i ∨ m i ≤ 1) (h2 : ∀ i, lam ≤ i → m (i + 1) = 0 ∨ m (i + 1) = 1 ∧ gd l lam ν i < gd l lam ν (i + 1)) {w v}
    (s : Step (Bd m) w v) : Cl B b ν 0 v w := by
  cases s with
  | top => exact (left_im v 0 nil).cl
  | zero P j B' S n => exact ((zero_im P j S n).plug B').cl
  | go A' B' S i n g =>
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
      have hh : b.tp (i + 1) ∨ A'.length ≤ 1 := (h1 (i + 1) (Nat.succ_pos i) q).imp_right fun h => by
        have := g.2.1.trans h; exact_mod_cast this
      rcases cut B' with h | ⟨C1, P, j, C2, rfl, h, hj⟩
      · exact (low_cl (b := b) (B := B) (ν := ν) q g.1 h hh n).dn (Nat.zero_le _)
      · have e : ∀ X, plug (A' ++ (C1 ++ (P, j) :: C2)) X = plug C2 (pt P j (plug (A' ++ C1) X)) := fun X => by
          rw [← List.append_assoc, plug_app]; rfl
        rw [e, e]
        exact (((low_cl (b := b) (B := B) (ν := ν) q g.1 h hh n).up1 q.le P hj).plug C2).cl
    · rw [plug_app, plug_app]
      refine (Im.plug B' ?_).cl
      rcases h2 i q with r | ⟨r, hg⟩
      · have : A' = [] := by
          have := g.2.1; rw [r] at this
          exact List.length_eq_zero_iff.1 (by exact_mod_cast nonpos_iff_eq_zero.1 this)
        subst this
        exact high0 q n
      · have : A'.length ≤ 1 := by have := g.2.1; rw [r] at this; exact_mod_cast this
        match A', g, this with
        | [], _, _ => exact high0 q n
        | [(P, e)], g, _ => exact high1 q (g.1 (P, e) (by simp)) hg n
theorem rank_le [Nu l ν] (h1 : ∀ i, 0 < i → i ≤ lam → b.tp i ∨ m i ≤ 1) (h2 : ∀ i, lam ≤ i → m (i + 1) = 0 ∨ m (i + 1) = 1 ∧ gd l lam ν i < gd l lam ν (i + 1)) {w} {E : ℕ}
    (a : Acc (Dn (Bd m)) w) : ∀ Y : Vl B, Ex b ν 0 w Y → ∀ q : B.arg (dG 0 Y).x < sg (B.tp hB.le (ofs B hB.le ν E)),
      a.rank ≤ typein (α := RoadFootOnesUp.Ze B hB.le ν E) (· < ·) ⟨(dG 0 Y).x, d_lv (Nat.zero_le _) Y, q⟩ := by
  induction a with
  | intro w a ih =>
    intro Y hY q
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ?_
    obtain ⟨Y', a, f⟩ := call h1 h2 s 0 le_rfl Y hY
    have f := f.1
    rw [b.ev0] at f
    exact (ih v s Y' a ((arg_of_lt ((d_lv (Nat.zero_le _) Y').trans (d_lv (Nat.zero_le _) Y).symm) f).trans q)).trans_lt ((typein_lt_typein _).2 f)
section ex
variable [Nu l ν] (hl : lam < t)
/-- All arguments below ω^τ, τ the exponent for all kinds up to t. -/
def Sm (B : Bz (l + 1) X) [h : Tp B] (ν : ℕ → ℕ) (E : ℕ) (p : List X) : Prop := ∀ e ∈ p, B.arg e < sg (B.tp h.le (ofs B h.le ν E))
variable {E : ℕ}
omit [Nu l ν] in
theorem sm_app {p p'} (h : Sm B ν E p) (h' : Sm B ν E p') : Sm B ν E (p ++ p') := fun e he => (List.mem_append.1 he).elim (h e) (h' e)
theorem pl_sm {a : CNF X} {x τ : X} (h : a < sg τ) (h' : x < τ) : pl a (sg x) < sg τ := by
  have := pl_sg_lt (a := a) (a' := nl) (by rw [RoadFootZerosDown.nl_pl]; exact h) h'
  rwa [RoadFootZerosDown.nl_pl] at this
omit [Nu l ν] in
theorem sm_d (j) {Y : Vl B} (hj : j ≤ l) (h : Sm B ν E Y.p) : Sm B ν E (dG j Y).p := fun e he => by
  rcases (d_mem hj).1 he with rfl | ⟨a, _⟩
  · rw [d_arg hj]
    exact pl_sm (ma_lt (nl_lt_sg _) fun y hy _ => h y hy) (lt_lv (B := B) (by rw [lv_tp, (H_spec B hB.le Y.v).1]; exact Nat.lt_succ_self l))
  · exact h e a
omit [Nu l ν] in
theorem om_sm (a) (hE : 0 < E) : om B hB.le a < sg (B.tp hB.le (ofs B hB.le ν E)) := by
  have key : B.tp hB.le nl < B.tp hB.le (ofs B hB.le ν E) := (tp_lt B hB.le).2 (by
    obtain ⟨E, rfl⟩ : ∃ e, E = e + 1 := ⟨E - 1, by omega⟩
    rw [ofs]; exact (nl_le _).trans_lt (lt_pl _ _))
  induction a with
  | zero => exact nl_lt_sg _
  | succ a ih => rw [RoadFootZerosDown.om_s]; exact pl_sm ih key
/-- Each word with kinds up to t has values with small arguments. -/
theorem ex_sm {W} (hw : Kd t W) (hl : lam < t) : (∃ Y : Vl B, Ph b ν W Y ∧ Sm B ν (t - lam) Y.p) ∧ ∀ k ≤ lam, ∃ E : Vl B, Ex b ν k W E ∧ Sm B ν (t - lam) E.p := by
  have fin : ∀ W, (∃ Y : Vl B, Ph b ν W Y ∧ Sm B ν (t - lam) Y.p) → (∀ k ≤ lam, b.Co k → ∃ E : Vl B, Ex b ν k W E ∧ Sm B ν (t - lam) E.p) → ∀ k ≤ lam, ∃ E : Vl B, Ex b ν k W E ∧ Sm B ν (t - lam) E.p :=
    fun W ⟨Y, hY, h'⟩ h k hk => by
      by_cases q : b.Co k
      · exact h k hk q
      · exact ⟨Y, (ex_tp q).2 (.of hY (.refl _)), h'⟩
  have E0 : 0 < t - lam := by omega
  induction W with
  | nil =>
    have r : Sm B ν (t - lam) (Rb B lam).p := fun e he => by
      rcases mem_A.1 he with he | he
      · exact absurd he List.not_mem_nil
      · rw [List.mem_singleton.1 he, (om_spec le_rfl _).2]; exact om_sm _ E0
    refine ⟨⟨_, ph_nil.2 (.refl _), r⟩, fin _ ⟨_, ph_nil.2 (.refl _), r⟩ fun k kl q => ⟨_, (ex_nc q).2 (.refl _), fun e he => ?_⟩⟩
    rcases mem_A.1 he with he | he
    · exact absurd he List.not_mem_nil
    · rw [(ek_mem (ql kl q)).1 he, ek_arg (ql kl q)]; exact om_sm _ E0
  | pt S j X i1 i2 =>
    obtain ⟨⟨M, a1, s1⟩, b1⟩ := i1 hw.1
    obtain ⟨⟨D, a2, s2⟩, b2⟩ := i2 hw.2.2
    have : ∃ s, Nt b ν j X M s ∧ Sm B ν (t - lam) s.p := by
      rcases Nat.lt_or_ge lam j with r | r
      · obtain ⟨E, c1, c2, c3⟩ := et_at (b := b) (ν := ν) j a2
        refine ⟨_, .inr ⟨r, E, c1, rfl⟩, fun e he => ?_⟩
        have sE : Sm B ν (t - lam) E.p := fun e he => sm_d l le_rfl s2 e (c3 e he)
        rcases t_mem.1 he with rfl | ⟨he, _⟩
        · rw [t_arg]
          refine pl_sm (ma_lt (nl_lt_sg _) fun y hy _ => sm_app s1 sE y hy) ((tp_lt B hB.le).2 (lt_of_lt_of_le ?_ (ofs_le B hB.le ν (show j - lam - 1 + 1 ≤ t - lam by have := hw.2.1; omega))))
          rw [ofs, show l + 1 + (j - lam - 1) = l + (j - lam) by omega]
          exact pl_lt.2 c2
        · exact he.elim (s1 e) (sE e)
      · obtain ⟨E, c, d⟩ := b2 j r
        exact ⟨_, .inl ⟨r, E, c, rfl⟩, sm_d _ (b.lo r) d⟩
    obtain ⟨s, h1, h2⟩ := this
    have hY : Ph b ν (pt S j X) (A M s) := ph_pt.2 ⟨M, s, a1, h1, .refl _⟩
    have sY : Sm B ν (t - lam) (A M s).p := sm_app s1 h2
    refine ⟨⟨_, hY, sY⟩, fin _ ⟨_, hY, sY⟩ fun k kl q => ?_⟩
    obtain ⟨E0', e0, f0⟩ := b1 k kl
    have qq := ql kl q
    refine ⟨_, (ex_co q).2 ⟨E0', _, e0, .of hY (.refl _), .refl _⟩, sm_app f0 fun e he => ?_⟩
    rcases (gc_mem qq).1 he with rfl | he
    · rw [gc_arg qq]
      exact pl_sm (om_sm _ E0) (lt_lv (B := B) (by rw [lv_tp, d_lv qq.le]; omega))
    · exact sm_d _ qq.le sY e he
end ex
/-- **From above, for any blocks**: the kinds up to `lam` count only by the number l of bounds from 2 on. -/
theorem start_le [Nu l ν] (hl : lam < t) (h1 : ∀ i, 0 < i → i ≤ lam → b.tp i ∨ m i ≤ 1)
    (h2 : ∀ i, lam ≤ i → m (i + 1) = 0 ∨ m (i + 1) = 1 ∧ gd l lam ν i < gd l lam ν (i + 1)) :
    (ends_bd m (start t)).rank ≤ typeLT (RoadFootOnesUp.Ze B hB.le ν (t - lam)) := by
  refine RoadFootOne.rank_up _ fun v s => ?_
  obtain ⟨k, rfl⟩ := RoadFootOne.first s rfl
  obtain ⟨Y, hY, hs⟩ := (ex_sm (B := B) (b := b) (ν := ν) (W := pt nil 0 (it nil t [] k)) ⟨trivial, Nat.zero_le _, RoadFootSwallow.kd_it k⟩ hl).2 0 (Nat.zero_le _)
  exact (rank_le (b := b) (B := B) (ν := ν) h1 h2 _ Y hY (sm_d 0 (Nat.zero_le _) hs _ (dG 0 Y).mem)).trans_lt (typein_lt_type _ _)
end LogicUnity.CrossRepo.RoadFootAll

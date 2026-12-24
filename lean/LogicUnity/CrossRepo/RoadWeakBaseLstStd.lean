import LogicUnity.CrossRepo.RoadWeakBaseOmrRep

/-!
# WEAK BASE: on ℕ least copies of closed tuples are the least copies of `rep S`, for ω·ξ and for ξ ↦ β + ξ

On the model ℕ, for well-orders Y = (D, L) on sets of numbers with rank function φ and order type κ. The world is ω^(ω + κ) for ω·ξ over ω + Y, and ω^κ for ξ ↦ β + ξ with β < ω^κ.

* `Sys.cop_core`, `Sys.least_core`: once for both maps, from the family `Sys S` of `RoadWeakBaseOmrSys`.
* `patM_of`, `patB_of`: the values of a closed tuple y are a copy of a pattern P of `rep S`, place by place.
* **`copM_level`, `copB_level`**: let y be a closed tuple whose values are a copy of P. Then c is a copy of y (`CopM`, `CopB`) iff c names a copy of P. Here c is any number; that it is closed is not assumed.
* **`leastM_true`, `leastB_true`**: under the same hypothesis c is the least copy of y (`LeastM`, `LeastB`) iff c names the least copy of P (`LeastCopy`).
* `leastM_self`, `leastB_self`: starting from the pattern: a copy of a pattern with at least one place is the least one iff its name is the least copy of itself.
-/

namespace LogicUnity.CrossRepo.WeakBase.Lst
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Omr LogicUnity.CrossRepo.WeakBase.Std Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp (rep ClS IsoS CopyE)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Once for both maps -/

section
variable {S : Ordinal.{0} → Ordinal.{0}} (hS : StrictMono S) (W : Sys S) {i : W.I}

/-- c is a copy of y, by data. -/
def Cp (i : W.I) (y c : ℕ) : Prop := (Inct (W.D i) (W.L i) c ∧ ln c = ln y) ∧ ∃ P, W.Dat i P y ∧ W.Dat i P c

/-- An increasing tuple of points has an increasing tuple of names. -/
theorem pn_inct {m s : ℕ} {ρ : Fin m → Iio (ω ^ W.κ i)} (n : W.Pn i s ρ) (h : StrictMono ρ) : Inct (W.D i) (W.L i) s := by
  obtain ⟨⟨n1, n2, n3⟩, n4⟩ := n
  have n2 : ln s = m := n2
  refine ⟨n1, rfl, fun p hp => n3 p (show p < m from n2 ▸ hp), fun p hp q hq => lexL.mpr ?_⟩
  have hp : (show ℕ from p) < m := n2 ▸ hp
  have hq : (show ℕ from q) < p := hq
  refine (ev_lt (W.l i) (W.R i) (n3 q (hq.trans hp)) (n3 p hp)).mpr ?_
  have a := n4 ⟨p, hp⟩; have b := n4 ⟨q, hq.trans hp⟩
  rw [show ev (W.φ i) (ent (𝔐 := standard) s q) = _ from b, show ev (W.φ i) (ent (𝔐 := standard) s p) = _ from a]
  exact h (show (⟨q, hq.trans hp⟩ : Fin m) < ⟨p, hp⟩ from hq)

/-- The points of an increasing tuple of names increase. -/
theorem inct_pn {m s : ℕ} {ρ : Fin m → Iio (ω ^ W.κ i)} (n : W.Pn i s ρ) (h : Inct (W.D i) (W.L i) s) : StrictMono ρ := by
  intro a b k
  have e : ln s = m := n.1.2.1
  have hb : b.1 < ln s := e.symm ▸ b.2
  have ha : a.1 < ln s := e.symm ▸ a.2
  have := (ev_lt (W.l i) (W.R i) (h.dom a.1 ha) (h.dom b.1 hb)).mp (lexL.mp (h.inc b.1 hb a.1 k))
  rw [show ev (W.φ i) (ent (𝔐 := standard) s a.1) = _ from n.2 a, show ev (W.φ i) (ent (𝔐 := standard) s b.1) = _ from n.2 b] at this
  exact this

include hS
/-- The values of a closed tuple are a copy of a pattern. -/
theorem pat_core {y : ℕ} (hy : W.Cl i y) : ∃ (P : (rep S).Pat) (a : Fin ((rep S).size P) → Iio (ω ^ W.κ i)), (rep S).Copy P (ω ^ W.κ i : Ordinal.{0}) a ∧ W.Pn i y a := by
  obtain ⟨P, d⟩ := W.ex hy
  obtain ⟨Q, a, -, ⟨ha, -⟩, -, e, h, -⟩ := W.pat_ex hS hy hy ⟨P, d, d⟩
  exact ⟨Q, a, ha, ⟨(W.tup hy).seq, e.symm, fun p hp => (W.tup hy).dom p (show p < ln y from e ▸ hp)⟩, fun k => (h k).symm⟩

/-- **Copies by names are copies of the pattern.** -/
theorem cop_core {y c : ℕ} (hy : W.Cl i y) {P : (rep S).Pat} {a : Fin ((rep S).size P) → Iio (ω ^ W.κ i)} (ha : (rep S).Copy P (ω ^ W.κ i : Ordinal.{0}) a) (n : W.Pn i y a) :
    Cp W i y c ↔ ∃ d, (rep S).Copy P (ω ^ W.κ i : Ordinal.{0}) d ∧ W.Pn i c d := by
  have ey : ln y = (rep S).size P := n.1.2.1
  have ry : W.V i y = range a := W.vs_range ey n.2
  have cy := (W.cl (W.tup hy)).mp hy
  constructor
  · rintro ⟨⟨T, e⟩, Q, d, d'⟩
    have hc := W.tw hy d T d'
    obtain ⟨ρ, m⟩ := W.pn_of (i := i) (s := c) (m := (rep S).size P) ⟨T.seq, e.trans ey, fun p hp => T.dom p (show p < ln c from (e.trans ey).symm ▸ hp)⟩
    have rc : W.V i c = range ρ := W.vs_range (e.trans ey) m.2
    have I := (W.iso hy hc).mp ⟨Q, d, d'⟩
    have cc := (W.cl T).mp hc
    rw [show vs (W.φ i) (W.κ i) y = _ from ry, show vs (W.φ i) (W.κ i) c = _ from rc] at I
    rw [show vs (W.φ i) (W.κ i) c = _ from rc] at cc
    exact ⟨ρ, copy_of_iso hS ha (inct_pn W m T) (.inr cc) I, m⟩
  · rintro ⟨d, hd, m⟩
    have hd' : CopyE S P.1 d := hd
    have T := pn_inct W m hd'.1.1.1.1
    have ec : ln c = (rep S).size P := m.1.2.1
    have rc : W.V i c = range d := W.vs_range ec m.2
    have p0 : 0 < P.1.1.1 := by
      obtain ⟨q, hq, -⟩ : (⟨0, MainMeasSum.pw_pos _⟩ : Iio (ω ^ W.κ i)) ∈ W.V i y := cy.2.1 _ rfl
      have hq : q < (rep S).size P := ey ▸ hq
      exact Nat.zero_lt_of_lt hq
    have cc := MainBenchMrp.copyE_closed hS P.2 p0 hd'
    have hc : W.Cl i c := (W.cl T).mpr (by rw [show vs (W.φ i) (W.κ i) c = _ from rc]; exact cc)
    have I := (MainBenchMrp.rep_iso hS (finite_range a) (.inr (by rw [← ry]; exact cy)) (.inr cc)).mp ⟨P, a, d, ha, hd, rfl, rfl⟩
    exact ⟨⟨T, ec.trans ey.symm⟩, (W.iso hy hc).mpr (by rw [show vs (W.φ i) (W.κ i) y = _ from ry, show vs (W.φ i) (W.κ i) c = _ from rc]; exact I)⟩

/-- **Least copies by names are least copies of the pattern.** -/
theorem least_core {y c : ℕ} (hy : W.Cl i y) {P : (rep S).Pat} {a : Fin ((rep S).size P) → Iio (ω ^ W.κ i)} (ha : (rep S).Copy P (ω ^ W.κ i : Ordinal.{0}) a) (n : W.Pn i y a) :
    (Cp W i y c ∧ ∀ c', Cp W i y c' → ∀ p : standard.N, p < len y → ¬ LexS (𝔐 := standard) (W.L i) (ent c' p) (ent c p)) ↔ ∃ d, (rep S).LeastCopy P (ω ^ W.κ i : Ordinal.{0}) d ∧ W.Pn i c d := by
  have ey : ln y = (rep S).size P := n.1.2.1
  constructor
  · rintro ⟨C, H⟩
    obtain ⟨d, hd, m⟩ := (cop_core hS W hy ha n).mp C
    refine ⟨d, ⟨hd, fun d' hd' => ?_⟩, m⟩
    obtain ⟨c', m'⟩ := W.pn_ex d'
    exact (W.abv_iff m m').mp fun p hp => H c' ((cop_core hS W hy ha n).mpr ⟨d', hd', m'⟩) p (show p < ln y from ey.symm ▸ hp)
  · rintro ⟨d, ⟨hd, H⟩, m⟩
    refine ⟨(cop_core hS W hy ha n).mpr ⟨d, hd, m⟩, fun c' C' p hp => ?_⟩
    obtain ⟨d', hd', m'⟩ := (cop_core hS W hy ha n).mp C'
    exact (W.abv_iff m m').mpr (H d' hd') p (show p < (rep S).size P from ey ▸ hp)

/-- The name of a copy of a pattern with a place is closed. -/
theorem cl_core {P : (rep S).Pat} (p0 : 0 < (rep S).size P) {d : Fin ((rep S).size P) → Iio (ω ^ W.κ i)} (hd : (rep S).Copy P (ω ^ W.κ i : Ordinal.{0}) d) {c : ℕ} (m : W.Pn i c d) : W.Cl i c := by
  have hd' : CopyE S P.1 d := hd
  refine (W.cl (pn_inct W m hd'.1.1.1.1)).mpr ?_
  rw [show vs (W.φ i) (W.κ i) c = _ from W.vs_range m.1.2.1 m.2]; exact MainBenchMrp.copyE_closed hS P.2 p0 hd'

theorem self_core {P : (rep S).Pat} (p0 : 0 < (rep S).size P) {d : Fin ((rep S).size P) → Iio (ω ^ W.κ i)} (hd : (rep S).Copy P (ω ^ W.κ i : Ordinal.{0}) d) {c : ℕ} (m : W.Pn i c d) :
    (rep S).LeastCopy P (ω ^ W.κ i : Ordinal.{0}) d ↔ Cp W i c c ∧ ∀ c', Cp W i c c' → ∀ p : standard.N, p < len c → ¬ LexS (𝔐 := standard) (W.L i) (ent c' p) (ent c p) := by
  rw [least_core hS W (cl_core hS W p0 hd m) hd m]
  constructor
  · exact fun h => ⟨d, h, m⟩
  · rintro ⟨d', h, m'⟩; rwa [(W.pn_eq m m').mp rfl]
end

/-! ### The two maps -/

section
variable {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Rk D L φ κ)
include l R

/-- `CopM` by data. -/
theorem cpM {y c : ℕ} (hy : ClosedM (𝔐 := standard) D L y) : CopM (𝔐 := standard) D L y c ↔ Cp sysM ⟨((D, L), (φ, κ)), l, R⟩ y c := by
  obtain ⟨P, d⟩ := datM_ex (𝔐 := standard) l hy.1.tup.dom
  constructor
  · intro h
    have e : len (𝔐 := standard) c = len y := h.cop.tup.len
    have T : Tup (𝔐 := standard) (Pw (FD D) (FL L)) (LexL (FL L)) (len c) c := e.symm ▸ h.cop.tup
    exact ⟨⟨T, e⟩, P, d, (datM_iff (𝔐 := standard) d T).mpr h⟩
  · rintro ⟨⟨T, -⟩, Q, k, k'⟩; exact (datM_iff (𝔐 := standard) k T).mp k'

/-- `CopB` by data. -/
theorem cpB {B y c : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L) (hy : ClosedB (𝔐 := standard) D L B y) : CopB (𝔐 := standard) D L B y c ↔ Cp (sysB (ev φ B)) ⟨((D, L), ((φ, κ), B)), l, R, hB, rfl⟩ y c := by
  obtain ⟨P, d⟩ := datB_ex (𝔐 := standard) l hB hy.tup.dom
  constructor
  · intro h
    have e : len (𝔐 := standard) c = len y := h.tup.len
    have T : Tup (𝔐 := standard) (Pw D L) (LexL L) (len c) c := e.symm ▸ h.tup
    exact ⟨⟨T, e⟩, P, d, (dat_iff (𝔐 := standard) d T).mpr h⟩
  · rintro ⟨⟨T, -⟩, Q, k, k'⟩; exact (dat_iff (𝔐 := standard) k T).mp k'

/-- The values of a closed tuple over ω + Y are a copy of a pattern of `rep (ω · ·)`. -/
theorem patM_of {y : ℕ} (hy : ClosedM (𝔐 := standard) D L y) : ∃ (P : (rep fun x : Ordinal.{0} => ω * x).Pat) (a : Fin ((rep fun x : Ordinal.{0} => ω * x).size P) → Iio (ω ^ (ω + κ))),
    (rep fun x : Ordinal.{0} => ω * x).Copy P (ω ^ (ω + κ) : Ordinal.{0}) a ∧ Omr.Nam (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) y a :=
  pat_core mul_strict sysM (i := ⟨((D, L), (φ, κ)), l, R⟩) hy

/-- The values of a closed tuple are a copy of a pattern of `rep (β + ·)`. -/
theorem patB_of {B y : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L) (hy : ClosedB (𝔐 := standard) D L B y) : ∃ (P : (rep fun x => ev φ B + x).Pat) (a : Fin ((rep fun x => ev φ B + x).size P) → Iio (ω ^ κ)),
    (rep fun x => ev φ B + x).Copy P (ω ^ κ : Ordinal.{0}) a ∧ Omr.Nam D L φ y a :=
  pat_core (add_strict _) (sysB (ev φ B)) (i := ⟨((D, L), ((φ, κ), B)), l, R, hB, rfl⟩) hy

section
variable {P : (rep fun x : Ordinal.{0} => ω * x).Pat} {a : Fin ((rep fun x : Ordinal.{0} => ω * x).size P) → Iio (ω ^ (ω + κ))}

/-- **For ω·ξ: c is a copy of y iff c names a copy of the pattern of y.** -/
theorem copM_level {y c : ℕ} (hy : ClosedM (𝔐 := standard) D L y) (ha : (rep fun x : Ordinal.{0} => ω * x).Copy P (ω ^ (ω + κ) : Ordinal.{0}) a) (n : Omr.Nam (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) y a) :
    CopM (𝔐 := standard) D L y c ↔ ∃ d, (rep fun x : Ordinal.{0} => ω * x).Copy P (ω ^ (ω + κ) : Ordinal.{0}) d ∧ Omr.Nam (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) c d :=
  (cpM l R hy).trans (cop_core mul_strict sysM (i := ⟨((D, L), (φ, κ)), l, R⟩) hy ha n)

/-- **For ω·ξ over ω + Y: `LeastM` is `LeastCopy` of `rep (ω · ·)`** in the world ω^(ω + κ): c is the least copy of the closed tuple y iff c names the least copy of the pattern of y. -/
theorem leastM_true {y c : ℕ} (hy : ClosedM (𝔐 := standard) D L y) (ha : (rep fun x : Ordinal.{0} => ω * x).Copy P (ω ^ (ω + κ) : Ordinal.{0}) a) (n : Omr.Nam (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) y a) :
    LeastM (𝔐 := standard) D L y c ↔ ∃ d, (rep fun x : Ordinal.{0} => ω * x).LeastCopy P (ω ^ (ω + κ) : Ordinal.{0}) d ∧ Omr.Nam (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) c d :=
  (and_congr (cpM l R hy) (forall_congr' fun _ => imp_congr (cpM l R hy) Iff.rfl)).trans (least_core mul_strict sysM (i := ⟨((D, L), (φ, κ)), l, R⟩) hy ha n)

/-- The same from the side of the pattern: a copy d of P, with the name c, is the least copy of P iff c is the least copy of itself. -/
theorem leastM_self (p0 : 0 < (rep fun x : Ordinal.{0} => ω * x).size P) {c : ℕ} (ha : (rep fun x : Ordinal.{0} => ω * x).Copy P (ω ^ (ω + κ) : Ordinal.{0}) a) (n : Omr.Nam (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) c a) :
    (rep fun x : Ordinal.{0} => ω * x).LeastCopy P (ω ^ (ω + κ) : Ordinal.{0}) a ↔ LeastM (𝔐 := standard) D L c c := by
  have hc : ClosedM (𝔐 := standard) D L c := cl_core mul_strict sysM (i := ⟨((D, L), (φ, κ)), l, R⟩) p0 ha n
  exact (self_core mul_strict sysM (i := ⟨((D, L), (φ, κ)), l, R⟩) p0 ha n).trans (and_congr (cpM l R hc) (forall_congr' fun _ => imp_congr (cpM l R hc) Iff.rfl)).symm
end

section
variable {B : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L) {P : (rep fun x => ev φ B + x).Pat} {a : Fin ((rep fun x => ev φ B + x).size P) → Iio (ω ^ κ)}
include hB

/-- **For ξ ↦ β + ξ: c is a copy of y iff c names a copy of the pattern of y.** -/
theorem copB_level {y c : ℕ} (hy : ClosedB (𝔐 := standard) D L B y) (ha : (rep fun x => ev φ B + x).Copy P (ω ^ κ : Ordinal.{0}) a) (n : Omr.Nam D L φ y a) :
    CopB (𝔐 := standard) D L B y c ↔ ∃ d, (rep fun x => ev φ B + x).Copy P (ω ^ κ : Ordinal.{0}) d ∧ Omr.Nam D L φ c d :=
  (cpB l R hB hy).trans (cop_core (add_strict _) (sysB (ev φ B)) (i := ⟨((D, L), ((φ, κ), B)), l, R, hB, rfl⟩) hy ha n)

/-- **For ξ ↦ β + ξ: `LeastB` is `LeastCopy` of `rep (β + ·)`** in the world ω^κ. -/
theorem leastB_true {y c : ℕ} (hy : ClosedB (𝔐 := standard) D L B y) (ha : (rep fun x => ev φ B + x).Copy P (ω ^ κ : Ordinal.{0}) a) (n : Omr.Nam D L φ y a) :
    LeastB (𝔐 := standard) D L B y c ↔ ∃ d, (rep fun x => ev φ B + x).LeastCopy P (ω ^ κ : Ordinal.{0}) d ∧ Omr.Nam D L φ c d :=
  (and_congr (cpB l R hB hy) (forall_congr' fun _ => imp_congr (cpB l R hB hy) Iff.rfl)).trans (least_core (add_strict _) (sysB (ev φ B)) (i := ⟨((D, L), ((φ, κ), B)), l, R, hB, rfl⟩) hy ha n)

/-- The same from the side of the pattern. -/
theorem leastB_self (p0 : 0 < (rep fun x => ev φ B + x).size P) {c : ℕ} (ha : (rep fun x => ev φ B + x).Copy P (ω ^ κ : Ordinal.{0}) a) (n : Omr.Nam D L φ c a) :
    (rep fun x => ev φ B + x).LeastCopy P (ω ^ κ : Ordinal.{0}) a ↔ LeastB (𝔐 := standard) D L B c c := by
  have hc : ClosedB (𝔐 := standard) D L B c := cl_core (add_strict _) (sysB (ev φ B)) (i := ⟨((D, L), ((φ, κ), B)), l, R, hB, rfl⟩) p0 ha n
  exact (self_core (add_strict _) (sysB (ev φ B)) (i := ⟨((D, L), ((φ, κ), B)), l, R, hB, rfl⟩) p0 ha n).trans (and_congr (cpB l R hB hc) (forall_congr' fun _ => imp_congr (cpB l R hB hc) Iff.rfl)).symm
end
end

end LogicUnity.CrossRepo.WeakBase.Lst

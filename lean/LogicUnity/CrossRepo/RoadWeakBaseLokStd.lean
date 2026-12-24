import LogicUnity.CrossRepo.RoadWeakBaseLsnLie
import LogicUnity.CrossRepo.RoadWeakBaseLstStd

/-!
# WEAK BASE: on ℕ "look the same" of the models is `Same` of the level `rep S`

`Lsn.LookM` and `Lsn.LookB` say of two tuples y, y′ of names, in two worlds: at the same places they have closed tuples with the same data. `Level.Same` says of two tuples of points: after each choice of places they are copies of the same patterns.

* `Look`: `LookM` and `LookB` at once, for a family of worlds `Sys S`. **`look_core`**: if y, y′ name the points ρ, ρ′, then `Look` is `Same ρ ρ′`.
* **`lookM_true`** for ω·ξ, **`lookB_true`** for ξ ↦ β + ξ. There B and B′ have to name the same ordinal β, since a level has one map. The tuples need not be closed, and not increasing.
-/

namespace LogicUnity.CrossRepo.WeakBase.Lok
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Omr LogicUnity.CrossRepo.WeakBase.Std LogicUnity.CrossRepo.WeakBase.Lsn LogicUnity.CrossRepo.WeakBase.Lst Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp (rep ClS IsoS CopyE)

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {S : Ordinal.{0} → Ordinal.{0}} (hS : StrictMono S) (W : Sys S) {i j : W.I} {n : ℕ} {y y' : ℕ} {ρ : Fin n → Iio (ω ^ W.κ i)} {ρ' : Fin n → Iio (ω ^ W.κ j)}

/-- y in the world i and y′ in the world j look the same. -/
def Look (i j : W.I) (y y' : ℕ) : Prop := ln y' = ln y ∧ ∀ u c c' Q : ℕ, Sub (𝔐 := standard) y u c → Sub (𝔐 := standard) y' u c' → ((W.Cl i c ∧ W.Dat i Q c) ↔ (W.Cl j c' ∧ W.Dat j Q c'))

/-- The members at the places u name the points ρ ∘ u. -/
theorem sub_pn {m : ℕ} (N : W.Pn i y ρ) {u c : ℕ} (s : Sub (𝔐 := standard) y u c) {v : Fin m → Fin n} (e : ln u = m) (h : ∀ k : Fin m, en u k = v k) : W.Pn i c (ρ ∘ v) := by
  have at' (k : Fin m) : en c k = en y (v k) := by rw [← h k]; exact (s.2.2 k.1 (show k.1 < ln u from e.symm ▸ k.2)).2
  exact ⟨⟨s.1, s.2.1.trans e, fun p hp => by rw [show ent (𝔐 := standard) c p = _ from at' ⟨p, hp⟩]; exact N.1.2.2 _ (v ⟨p, hp⟩).2⟩, fun k => by rw [at' k]; exact N.2 (v k)⟩

/-- Each choice of places is a list. -/
theorem code_v {m : ℕ} (v : Fin m → Fin n) : ∃ u : ℕ, ln u = m ∧ ∀ k : Fin m, en u k = v k := by
  let P (k z : standard.N) : Prop := ∀ hk : (show ℕ from k) < m, z = (v ⟨k, hk⟩ : ℕ)
  obtain ⟨u, -, u2, u3⟩ := exists_seq (𝔐 := standard) (R := P) ((Fn0.memF (𝔐 := standard) (X := relSet P) (Set.mem_univ _) (.pair (.var 0) (.var 1))).of_iff fun v => mem_relSet.symm) m
    fun k hk => ⟨(v ⟨k, hk⟩ : ℕ), fun _ => rfl⟩
  exact ⟨u, u2, fun k => u3 k.1 k.2 k.2⟩

theorem sub_ex {m : ℕ} (N : W.Pn i y ρ) {u : ℕ} {v : Fin m → Fin n} (e : ln u = m) (h : ∀ k : Fin m, en u k = v k) : ∃ c, Sub (𝔐 := standard) y u c := by
  obtain ⟨c, c1, c2, c3⟩ := seq_fn (𝔐 := standard) (g := fun k => ent y (ent u k)) (by bdd [Fn0.ent]) (len u)
  exact ⟨c, c1, c2, fun k hk => ⟨by have hk : (show ℕ from k) < m := e ▸ hk; rw [show ent (𝔐 := standard) u k = _ from h ⟨k, hk⟩, show len (𝔐 := standard) y = n from N.1.2.1]; exact (v ⟨k, hk⟩).2, c3 k hk⟩⟩

include hS
/-- The level `Same` gives the closed tuples of y′. -/
theorem look_of (N : W.Pn i y ρ) (N' : W.Pn j y' ρ') (H : (rep S).Same ρ ρ') {u c c' Q : ℕ} (s : Sub (𝔐 := standard) y u c) (s' : Sub (𝔐 := standard) y' u c') (h : W.Cl i c ∧ W.Dat i Q c) : W.Cl j c' ∧ W.Dat j Q c' := by
  obtain ⟨P, a, ha, m⟩ := pat_core hS W h.1
  have e : ln u = (rep S).size P := s.2.1.symm.trans m.1.2.1
  let v (k : Fin ((rep S).size P)) : Fin n := ⟨en u k, by have := (s.2.2 k.1 (show k.1 < ln u from e.symm ▸ k.2)).1; rwa [show len (𝔐 := standard) y = n from N.1.2.1] at this⟩
  have M := sub_pn W N s e (v := v) fun _ => rfl
  have M' := sub_pn W N' s' e (v := v) fun _ => rfl
  obtain rfl : a = ρ ∘ v := (W.pn_eq m M).mp rfl
  have hc := (H P v).mp ha
  have p0 : 0 < (rep S).size P := by
    obtain ⟨q, hq, -⟩ : (⟨0, MainMeasSum.pw_pos _⟩ : Iio (ω ^ W.κ i)) ∈ W.V i c := ((W.cl (W.tup h.1)).mp h.1).2.1 _ rfl
    exact Nat.zero_lt_of_lt (show q < (rep S).size P from m.1.2.1 ▸ hq)
  have cc := cl_core hS W p0 hc M'
  have r : W.V i c = range (ρ ∘ v) := W.vs_range M.1.2.1 M.2
  have r' : W.V j c' = range (ρ' ∘ v) := W.vs_range M'.1.2.1 M'.2
  have I := (MainBenchMrp.rep_iso hS (finite_range (ρ ∘ v)) (.inr (r ▸ (W.cl (W.tup h.1)).mp h.1)) (.inr (r' ▸ (W.cl (W.tup cc)).mp cc))).mp ⟨P, _, _, ha, hc, rfl, rfl⟩
  obtain ⟨Q', d, d'⟩ := (W.iso h.1 cc).mpr (by rw [show vs (W.φ i) (W.κ i) c = _ from r, show vs (W.φ j) (W.κ j) c' = _ from r']; exact I)
  exact ⟨cc, W.uq h.2 d ▸ d'⟩

/-- `Look` gives the copies among the points of y′. -/
theorem same_of (N : W.Pn i y ρ) (N' : W.Pn j y' ρ') (H : ∀ u c c' Q : ℕ, Sub (𝔐 := standard) y u c → Sub (𝔐 := standard) y' u c' → (W.Cl i c ∧ W.Dat i Q c) → (W.Cl j c' ∧ W.Dat j Q c'))
    {P : (rep S).Pat} {v : Fin ((rep S).size P) → Fin n} (h : (rep S).Copy P (ω ^ W.κ i : Ordinal.{0}) (ρ ∘ v)) : (rep S).Copy P (ω ^ W.κ j : Ordinal.{0}) (ρ' ∘ v) := by
  rcases Nat.eq_zero_or_pos ((rep S).size P) with p0 | p0
  · haveI : IsEmpty (Fin ((rep S).size P)) := by rw [p0]; infer_instance
    exact copy_of_iso hS h (fun a => isEmptyElim a) (.inl (range_eq_empty _)) (iso_empty (range_eq_empty _) (range_eq_empty _))
  obtain ⟨u, e, hu⟩ := code_v v
  obtain ⟨c, s⟩ := sub_ex W N e hu
  obtain ⟨c', s'⟩ := sub_ex W N' e hu
  have M := sub_pn W N s e hu; have M' := sub_pn W N' s' e hu
  have hc := cl_core hS W p0 h M
  obtain ⟨Q, d⟩ := W.ex hc
  obtain ⟨hc', d'⟩ := H u c c' Q s s' ⟨hc, d⟩
  have r : W.V i c = range (ρ ∘ v) := W.vs_range M.1.2.1 M.2
  have r' : W.V j c' = range (ρ' ∘ v) := W.vs_range M'.1.2.1 M'.2
  have I := (W.iso hc hc').mp ⟨Q, d, d'⟩
  rw [show vs (W.φ i) (W.κ i) c = _ from r, show vs (W.φ j) (W.κ j) c' = _ from r'] at I
  exact copy_of_iso hS h (inct_pn W M' (W.tup hc')) (.inr (r' ▸ (W.cl (W.tup hc')).mp hc')) I

/-- **"Look the same" by names is `Same` of the level**, in two worlds. -/
theorem look_core (N : W.Pn i y ρ) (N' : W.Pn j y' ρ') : Look W i j y y' ↔ (rep S).Same ρ ρ' := by
  constructor
  · rintro ⟨-, H⟩ P v
    exact ⟨same_of hS W N N' fun u c c' Q s s' => (H u c c' Q s s').mp, same_of hS W N' N fun u c c' Q s s' => (H u c' c Q s' s).mpr⟩
  · intro H
    exact ⟨N'.1.2.1.trans N.1.2.1.symm, fun u c c' Q s s' => ⟨look_of hS W N N' H s s', look_of hS W N' N (fun P v => (H P v).symm) s' s⟩⟩
end

/-! ### The two maps -/

section
variable {D L D' L' : Set ℕ} {φ φ' : ℕ → Ordinal.{0}} {κ κ' : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Rk D L φ κ) (l' : Lin (𝔐 := standard) D' L') (R' : Rk D' L' φ' κ') {n y y' : ℕ}
include l R l' R'

/-- **ω·ξ: `LookM` is `Same` of `rep (ω · ·)`**, in the worlds ω^(ω + κ) and ω^(ω + κ′). -/
theorem lookM_true {ρ : Fin n → Iio (ω ^ (ω + κ))} {ρ' : Fin n → Iio (ω ^ (ω + κ'))} (N : Omr.Nam (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) y ρ) (N' : Omr.Nam (FD (𝔐 := standard) D') (FL (𝔐 := standard) L') (rks φ') y' ρ') :
    LookM (𝔐 := standard) D L D' L' y y' ↔ (rep fun x : Ordinal.{0} => ω * x).Same (w := (ω ^ (ω + κ) : Ordinal.{0})) (w' := (ω ^ (ω + κ') : Ordinal.{0})) ρ ρ' :=
  look_core mul_strict sysM (i := ⟨((D, L), (φ, κ)), l, R⟩) (j := ⟨((D', L'), (φ', κ')), l', R'⟩) N N'

/-- **ξ ↦ β + ξ: `LookB` is `Same` of `rep (β + ·)`**, in the worlds ω^κ and ω^κ′, if B and B′ name the same ordinal β. -/
theorem lookB_true {B B' : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L) (hB' : B' ∈ Pw (𝔐 := standard) D' L') (β : ev φ' B' = ev φ B) {ρ : Fin n → Iio (ω ^ κ)} {ρ' : Fin n → Iio (ω ^ κ')} (N : Omr.Nam D L φ y ρ) (N' : Omr.Nam D' L' φ' y' ρ') :
    LookB (𝔐 := standard) D L B D' L' B' y y' ↔ (rep fun x => ev φ B + x).Same (w := (ω ^ κ : Ordinal.{0})) (w' := (ω ^ κ' : Ordinal.{0})) ρ ρ' :=
  look_core (add_strict _) (sysB (ev φ B)) (i := ⟨((D, L), ((φ, κ), B)), l, R, hB, rfl⟩) (j := ⟨((D', L'), ((φ', κ'), B')), l', R', hB', β⟩) N N'
end

end LogicUnity.CrossRepo.WeakBase.Lok

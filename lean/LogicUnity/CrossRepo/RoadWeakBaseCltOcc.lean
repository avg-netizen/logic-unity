import LogicUnity.CrossRepo.RoadWeakBaseCltHull

/-!
# WEAK BASE: uniqueness and occurrence of patterns, in every model of RCA₀

* `tup_ext`: an increasing tuple is determined by its set of entries.
* `uniq_names`: **a closed set of names has only one pattern**; `iso_names`: two copies have the same pattern if and only if the relations agree place by place.
* `SdN D m`: D has m seeds. `sdN_ex`: this number exists and is unique.
* `occ_names`: **D has a copy along a linear order if and only if the order has `m` elements, as a coded increasing tuple.** m may be nonstandard.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Uniqueness -/

theorem tup_ext {D L : Set 𝔐.N} (l : Lin D L) {n m x y : 𝔐.N} (hx : Tup D L n x) (hy : Tup D L m y) (e : ∀ z, (∃ i, i < n ∧ ent x i = z) ↔ ∃ i, i < m ∧ ent y i = z) : n = m ∧ x = y := by
  have key {n m x y : 𝔐.N} (hx : Tup D L n x) (hy : Tup D L m y) (e : ∀ z, (∃ i, i < n ∧ ent x i = z) ↔ ∃ i, i < m ∧ ent y i = z) : ∀ i, i < n → i < m ∧ ent x i = ent y i := by
    refine strongF (by bdd [Fn0.ent]) fun i ih hi => ?_
    obtain ⟨j, hj, ej⟩ := (e _).mp ⟨i, hi, rfl⟩
    have ij : i ≤ j := not_lt.mp fun c => RCA0.irrefl i (((hx.eq_iff l (c.trans hi) hi).mp ((ih j c (c.trans hi)).2.trans ej)) ▸ c)
    have hm := ij.trans_lt hj
    refine ⟨hm, ?_⟩
    obtain ⟨k, hk, ek⟩ := (e _).mpr ⟨i, hm, rfl⟩
    rcases lt_trichotomy k i with c | rfl | c
    · exact absurd ((hy.eq_iff l (c.trans hm) hm).mp ((ih k c hk).2.symm.trans ek)) c.ne
    · exact ek
    · have h1 := hx.inc k hk i c
      rw [ek, ← ej] at h1
      exact absurd ((hy.lt_iff l hj hm).mp h1) (not_lt.mpr ij)
  have h1 := key hx hy e
  have h2 := key hy hx fun z => (e z).symm
  have le : n = m := le_antisymm (not_lt.mp fun c => RCA0.irrefl _ (h1 _ c).1) (not_lt.mp fun c => RCA0.irrefl _ (h2 _ c).1)
  exact ⟨le, seq_ext hx.seq hy.seq (hx.len.trans (le.trans hy.len.symm)) fun i hi => (h1 i (hx.len ▸ hi)).2⟩

section
variable {D' L : Set 𝔐.N} (l : Lin D' L)
include l

/-- **Uniqueness**: two data with the same set of names are equal, and the copies are equal. -/
theorem uniq_names {D E x y : 𝔐.N} (hD : Fm D) (hE : Fm E) (hx : CopD D' L D x) (hy : CopD D' L E y) (e : ∀ z, (∃ i, i < fst D ∧ ent x i = z) ↔ ∃ i, i < fst E ∧ ent y i = z) : D = E ∧ x = y := by
  obtain ⟨e1, rfl⟩ := tup_ext (names_lin l) hx.1 hy.1 e
  exact ⟨dat_uniq hD hE e1 (hx.2.trans (e1 ▸ hy.2.symm)), rfl⟩

omit l in
/-- **Two copies have the same pattern if and only if their relations agree place by place.** The orders may be different. -/
theorem iso_names {D₂ L₂ : Set 𝔐.N} {D E x y : 𝔐.N} (hD : Fm D) (hE : Fm E) (hx : CopD D' L D x) (hy : CopD D₂ L₂ E y) : D = E ↔ fst D = fst E ∧ Same L L₂ (fst D) x y := by
  rw [same_iff]
  constructor
  · rintro rfl; exact ⟨rfl, hx.2.symm.trans hy.2⟩
  · rintro ⟨e, h⟩; exact dat_uniq hD hE e (hx.2.trans (h.trans (e ▸ hy.2.symm)))

/-- **Representation**: a finite set of names is closed if and only if it is the set of a copy of a datum with the list. The datum is unique. -/
theorem rep_names {y : 𝔐.N} (T : Tup (NmD D' L) (NmL L) (len y) y) : Closed (len y) y ↔ ∃ D, AxD D ∧ CopD D' L D y := by
  constructor
  · intro c; obtain ⟨D, h, -⟩ := ax_of_closed l ⟨T, c⟩; exact ⟨D, h⟩
  · rintro ⟨D, h1, h2⟩; exact (copD_closed l h1 h2).2

/-! ### Seeds of a copy -/

/-- At a seed place of D every copy has a seed. -/
theorem CopD.seed {D c p : 𝔐.N} (h : CopD D' L D c) (hp : p < fst D) (s : Sdp (datR D) p) (o : (datR D).O p ↔ p = 1) : ∃ x, x ∈ D' ∧ SeedAt x (ent c p) := by
  have h1 : len (ent c p) = 1 := (h.2.ind p hp).mp s.2.1
  have h2 := (((h.2.closed p hp).mp s.1).resolve_left fun e => zero_lt_one'.ne (e.symm.trans h1)).2
  have h3 : ¬ One (ent c p) := fun q => s.2.2 (o.mp ((h.2.one p hp).mpr q))
  rcases (nm_term (h.1.dom p hp) h1).2.1 with e | ⟨x, -, e, hx⟩
  · exact absurd ⟨h1, e, h2⟩ h3
  · exact ⟨x, hx, h1, e, h2⟩

omit l in
/-- Seeds of a copy lie only at seed places. -/
theorem CopD.sdp {D c p s : 𝔐.N} (h : CopD D' L D c) (hp : p < fst D) (k : SeedAt s (ent c p)) (o : (datR D).O p ↔ p = 1) : Sdp (datR D) p := by
  refine ⟨(h.2.closed p hp).mpr (.inr ⟨k.1, k.2.2⟩), (h.2.ind p hp).mpr k.1, fun e => ?_⟩
  exact succ_ne_zero s (k.2.1.symm.trans ((h.2.one p hp).mp (o.mpr e)).2.1)
end

/-! ### The number of seeds -/

/-- e lists the places of the seeds of D in increasing order, and their number is m. -/
def SdL (D m e : 𝔐.N) : Prop := Tup Set.univ (NLt 𝔐) m e ∧ ∀ p, p < fst D + e + 1 → ((∃ i, i < m ∧ ent e i = p) ↔ p < fst D ∧ Sdp (datR D) p)
/-- **D has m seeds.** -/
def SdN (D m : 𝔐.N) : Prop := ∃ e, SdL D m e

theorem SdL.iff {D m e : 𝔐.N} (h : SdL D m e) (p : 𝔐.N) : (∃ i, i < m ∧ ent e i = p) ↔ p < fst D ∧ Sdp (datR D) p := by
  by_cases c : p < fst D + e + 1
  · exact h.2 p c
  · refine iff_of_false (fun ⟨i, _, q⟩ => c ?_) fun q => c (q.1.trans_le ?_)
    · rw [← q]; exact (lt_succ_le _ _).mpr ((ent_le e i).trans le_add_self)
    · rw [add_assoc]; exact le_self_add

theorem sdN_ex (D : 𝔐.N) : ∃ m, SdN D m ∧ ∀ m', SdN D m' → m' = m := by
  have B := datR_bd D
  obtain ⟨e, h1, h2⟩ := sort_ex (nlt_lin (𝔐 := 𝔐)) (P := fun p => Sdp (datR D) p) (by unfold Sdp; bdd [B.C.app1, B.I.app1]) (fun _ _ => trivial) (fst D)
  refine ⟨_, ⟨e, h1, fun p _ => h2 p⟩, fun m' ⟨e', h'⟩ => ?_⟩
  exact (tup_ext nlt_lin h'.1 h1 fun p => (h'.iff p).trans (h2 p).symm).1

/-- **Occurrence.** A datum with the list and m seeds has a copy along (D', L) if and only if the order has an increasing tuple of m elements. -/
theorem occ_names {D' L : Set 𝔐.N} (l : Lin D' L) {D m : 𝔐.N} (A : AxD D) (hm : SdN D m) : (∃ c, CopD D' L D c) ↔ ∃ e, Tup D' L m e := by
  obtain ⟨p, hp⟩ := hm
  have pl {i : 𝔐.N} (hi : i < m) := (hp.iff _).mp ⟨i, hi, rfl⟩
  constructor
  · rintro ⟨c, hc⟩
    have sd {i : 𝔐.N} (hi : i < m) : sv (ent c (ent p i)) ∈ D' ∧ SeedAt (sv (ent c (ent p i))) (ent c (ent p i)) := by
      obtain ⟨x, h1, h2⟩ := hc.seed l (pl hi).1 (pl hi).2 (A.2.one _ (pl hi).1)
      rw [h2.sv]; exact ⟨h1, h2⟩
    obtain ⟨e, h1, h2, h3⟩ := seq_fn (g := fun i => sv (ent c (ent p i))) (.sv (.ent (.const _) (.ent (.const _) (.var _)))) m
    refine ⟨e, h1, h2, fun i hi => h3 i hi ▸ (sd hi).1, fun i hi j hj => ?_⟩
    rw [h3 i hi, h3 j (hj.trans hi)]
    exact (seedAt_lt (sd (hj.trans hi)).2 (sd hi).2).mp (hc.1.inc _ (pl hi).1 _ (nlt.mp (hp.1.inc i hi j hj)))
  · rintro ⟨e, he⟩
    obtain ⟨c, -, hc, -⟩ := closed_of_ax l A (τ := fun q s => ∃ i, i < m ∧ (ent p i = q ∧ s = ent e i))
      { bd := by bdd [Fn0.ent]
        ex := fun q hq s => by obtain ⟨i, hi, h⟩ := (hp.iff q).mpr ⟨hq, s⟩; exact ⟨_, i, hi, h, rfl⟩
        dom := fun q _ s ⟨i, hi, _, h⟩ => h ▸ he.dom i hi
        mono := fun q _ r _ _ _ qr s t ⟨i, hi, h, hs⟩ ⟨j, hj, k, ht⟩ => by
          subst h k hs ht
          exact he.inc j hj i ((hp.1.lt_iff nlt_lin hi hj).mp (nlt.mpr qr)) }
    exact ⟨c, hc⟩

end LogicUnity.CrossRepo.WeakBase

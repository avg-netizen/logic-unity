import LogicUnity.CrossRepo.RoadWeakBaseRebUp

/-!
# WEAK BASE: the restriction theorem for ξ ↦ β + ξ is BΣ⁰₂ together with WO(ω^(ω²)), in every model of RCA₀

* `lea_of_reb`: the restriction theorem gives a least copy of each closed tuple y. Take the points of y themselves and the set that contains only their type. So it gives BΣ⁰₂ (`lea_iff`).
* `woq_of_reb`: with β = 0 it is the theorem without named maps, over the world ω, and gives WO(ω^(ω²)) as in `rea_low`.
* **`reb_iff`**: `RebB 𝔐 ↔ BSig2 𝔐 ∧ WOq 𝔐`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Reb
open LogicUnity.CrossRepo.WeakBase Res Rea
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The type of a closed tuple whose points are all its members: the datum, and the places 0, 1, …. -/
theorem typB_self {D L : Set 𝔐.N} {B P y σ : 𝔐.N} (hy : ClosedB D L B y) (h : DatB D L B P y) (hσ : IsSeq σ ∧ len σ = len y ∧ ∀ i, i < len y → ent σ i = i) : TypB D L B y (pair P σ) :=
  ⟨y, ⟨⟨hy, fun i hi => ⟨i, hi, rfl⟩⟩, fun _ _ h p hp => h p hp⟩, by rw [fst_pair, snd_pair], by rw [fst_pair]; exact h, by rw [snd_pair]; exact ⟨hσ.1, hσ.2.1, fun i hi => by rw [hσ.2.2 i hi]; exact ⟨hi, rfl⟩⟩⟩

/-- **The restriction theorem gives least copies.** -/
theorem lea_of_reb (R : RebB 𝔐) : LeaB 𝔐 := by
  intro D L w B hB y hy
  have l := w.toLin
  obtain ⟨P, hP⟩ := datB_ex l hB hy.tup.dom
  obtain ⟨σ, s1, s2, s3⟩ := seq_fn (g := fun i : 𝔐.N => i) (.var 0) (len y)
  have pts {c : 𝔐.N} (h : Tup (Pw D L) (LexL L) (len y) c) : Pts D L (len y) c := ⟨h.seq, h.len, h.dom⟩
  have ty := typB_self hy hP ⟨s1, s2, s3⟩
  obtain ⟨T, T1, -, T3⟩ := R D L w B hB (len y) {t | t = pair P σ} (set0 (by bdd))
  obtain ⟨a, ha, ρ, ⟨⟨r1, r2⟩, r3⟩, -⟩ := T3 y (pts hy.tup) ⟨_, rfl, ty⟩
  rw [show ent T a = pair P σ from T1 a ha] at r2 r3
  obtain ⟨c, c1, -, c3, c4⟩ := r2
  rw [fst_pair] at c3; rw [snd_pair] at c4
  have K := (dat_iff hP c1.1.1.tup).mp c3
  -- ρ is this closed tuple
  obtain rfl : ρ = c := seq_ext r1.1 K.tup.seq (r1.2.1.trans K.tup.len.symm) fun i hi => by
    have := (c4.2.2 i hi).2; rw [s3 i (r1.2.1 ▸ hi)] at this; exact this.symm
  refine ⟨ρ, K, fun c' h => r3 c' (pts h.tup) ?_⟩
  have e := h.tup.len
  exact typB_self (copB_closed l hB hy h) ((dat_iff hP (e.symm ▸ h.tup)).mpr h) ⟨s1, s2.trans e.symm, fun i hi => s3 i (e ▸ hi)⟩

/-- With β = 0 the types are those without named maps. -/
theorem typB_zero {D L : Set 𝔐.N} {s t : 𝔐.N} : TypB D L 0 s t ↔ Typ D L s t := Iff.rfl

/-- **The restriction theorem gives WO(ω^(ω²))**; only β = 0 and the world ω are used. -/
theorem woq_of_reb (R : ∀ m, RebAt Set.univ (NLt 𝔐) 0 m) : WOq 𝔐 := by
  have l := nlt_lin (𝔐 := 𝔐)
  refine ⟨pw_lin e2_lin, ?_⟩
  rintro ⟨F, f, fd, fs⟩
  obtain ⟨m, hm⟩ := parts f fd fs
  obtain ⟨κ, hκ, ks⟩ := fn_ch (R := fun n y => Tpl m (f.val n) y) (by rdd [(tpl_sig m).ap2, (val_fn f).app1]) fun n => tpl_ex m (fd n)
  have κc (n : 𝔐.N) := (ks n).can (fd n)
  have drop {i j : 𝔐.N} (q : i < j) : ∃ u, u < m + 1 ∧ LexS (NLt 𝔐) (ent (κ j) u) (ent (κ i) u) := by
    obtain ⟨u, um, k⟩ := hm i j q
    exact ⟨u, um.trans (lt_succ_self m), k _ _ ((ks i).2.2.1 _ um) ((ks j).2.2.1 _ um)⟩
  obtain ⟨τ, hτ, τs⟩ := tau_ex (m + 1)
  have ts (n : 𝔐.N) := τs (κ n) (κc n).cn
  have inj {i j : 𝔐.N} (q : i < j) : ¬ τ (κ j) = τ (κ i) := fun e => by
    have := Res.can_uniq (κc j) (κc i) (ts j) (e ▸ ts i)
    obtain ⟨u, hu, k⟩ := drop q
    rw [this] at k
    exact (pw_lin l).irr _ ((κc i).1.2.2 u hu) (lexL.mpr k)
  have hσ : Fn fun w : Fin 1 → 𝔐.N => τ (κ (w 0)) := hτ.app1 hκ
  obtain ⟨h, hhm, big, hΘ⟩ := thin hσ fun _ _ => inj
  obtain ⟨T, T1, -, T3⟩ := R (m + 1) _ hΘ
  obtain ⟨a, ha, ρ, r1, r2⟩ := T3 (κ (h (T + 1))) (κc _).1 ⟨_, ⟨T + 1, (lt_succ_le _ _).mpr (big _), rfl⟩, ts _⟩
  obtain ⟨x, hx, e⟩ := T1 a ha
  have xT : x < T + 1 := hx.trans_le ((succ_le _ _).mpr ((lt_succ_le _ _).mpr (ent_le _ _)))
  have low := self_least (κc (h x)) (ts _) r1.1.1 (e ▸ typB_zero.mp r1.1.2)
  obtain ⟨u, hu, k⟩ := drop (hhm _ _ xT)
  exact abv_tr l (κc _).1 r1.1.1 (κc _).1 low r2 u hu k

/-- **The restriction theorem for ξ ↦ β + ξ, for all β, all well-orders and all numbers of points of the model, is BΣ⁰₂ together with WO(ω^(ω²))**, in every model of RCA₀. -/
theorem reb_iff : RebB 𝔐 ↔ BSig2 𝔐 ∧ WOq 𝔐 := ⟨fun R => ⟨lea_iff.mp (lea_of_reb R), woq_of_reb fun m => R _ _ nat_wo 0 pw_nil m⟩, fun h => reb_up h.2 h.1⟩

end LogicUnity.CrossRepo.WeakBase.Reb

import RoadWeakBaseOmcNam

/-!
# WEAK BASE: occurrence below a name, for the map ω·ξ over ω + Y

* **`occ_below`**: in every model of RCA₀, for each well-order Y and each name a over ω + Y one set of the model decides which data occur below a, that is, have a closed tuple all of whose members are less than a.

The name a is fixed; nothing is said about one set for all a. The proof is one distinction of cases. Let a₁ be the first exponent of a. If there are increasing tuples of every length in the part of Y below a₁, every datum that has a canonical tuple occurs below a. If not, the elements of Y that are not above a₁ form a finite list, so the increasing tuples from them are bounded, and one can try them all.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Omc
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The datum P occurs below the name a. -/
def OccLt (D L : Set 𝔐.N) (a P : 𝔐.N) : Prop := ∃ y, (ClosedM D L y ∧ DatM D L P y) ∧ ∀ p, p < len y → LexS (FL L) (ent y p) a

/-- The exponents of a smaller name are not above the first exponent. -/
theorem exp_le {D L : Set 𝔐.N} (l : Lin D L) {x a i : 𝔐.N} (hx : x ∈ Pw D L) (ha : a ∈ Pw D L) (h : LexS L x a) (hi : i < len x) : ¬ Less L (ent a 0) (ent x i) := by
  intro q
  have x0 : 0 < len x := _root_.zero_le.trans_lt hi
  have key : ¬ Less L (ent x 0) (ent x i) := by
    rcases zero_or_succ i with rfl | ⟨j, rfl⟩
    · exact l.irr _ (hx.2.1 _ hi)
    · exact hx.2.2 _ hi 0 (pos_iff_ne_zero.mpr (succ_ne_zero _))
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  rcases zero_or_succ j with rfl | ⟨j, rfl⟩
  · rcases h4 with h4 | ⟨h4, h5⟩
    · exact absurd (h4 ▸ x0) (RCA0.irrefl _)
    · exact key (l.tr _ _ _ (hx.2.1 0 x0) (ha.2.1 0 h1) (hx.2.1 i hi) h5 q)
  · exact key (h3 0 (pos_iff_ne_zero.mpr (succ_ne_zero _)) ▸ q)

/-- The increasing tuples of a good order without an increasing m-tuple are bounded. -/
theorem tup_bd {D L : Set 𝔐.N} (l : Lin D L) (G : GoodO D L) {m : 𝔐.N} (no : ∀ e, ¬ Tup D L m e) : ∃ b, ∀ r t, Tup D L r t → t < b := by
  have small {r t : 𝔐.N} (h : Tup D L r t) : r ≤ m := not_lt.mp fun q => by
    obtain ⟨e', h', -⟩ := tup_pre l (r := m) (h.len.symm ▸ h) (h.len.symm ▸ q.le); exact no e' h'
  obtain ⟨M, T, h1, h2⟩ := Mif.top_tup l G (m + 1)
  have all {u : 𝔐.N} (hu : u ∈ D) : u < T + 1 := by
    by_contra c
    obtain ⟨e, he, -⟩ := tup_insert l h1.1 hu fun i _ e => c ((lt_succ_le _ _).mpr (e ▸ ent_le _ _))
    exact absurd (h2 (M + 1) ((small he).trans (lt_succ_self m).le) ⟨e, he⟩) (not_le.mpr (lt_succ_self M))
  obtain ⟨b, hb⟩ := cert_ex (T + 1) m
  exact ⟨b, fun r t h => hb.bd h.seq (h.len.symm ▸ small h) fun i hi => all (h.dom i (h.len ▸ hi))⟩

/-- One function of the model gives the image of a canonical tuple under an increasing tuple. -/
theorem img_fn {D L : Set 𝔐.N} (l : Lin D L) : ∃ J : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => J (v 0)) ∧ ∀ P r κ t, CanP P r κ → Tup D L r t → Pts (FD D) (FL L) (len κ) (J (pair κ t)) ∧ ImgM (len κ) t κ (J (pair κ t)) := by
  have ln := nlt_lin (𝔐 := 𝔐)
  have hD := (pw_lin (sum_lin l)).dom; have hN := (pw_lin (sum_lin ln)).dom
  let Gd (κ t : 𝔐.N) : Prop := Tup D L (len t) t ∧ ((IsSeq κ ∧ ∀ i, i < len κ → ent κ i ∈ Pw (FD Set.univ) (FL (NLt 𝔐))) ∧ ∀ i, i < len κ → ∀ j, j < len (ent κ i) → fst (ent (ent κ i) j) = 1 → snd (ent (ent κ i) j) < len t)
  obtain ⟨J, hJ, h⟩ := fn_ch (R := fun w c => Gd (fst w) (snd w) → (IsSeq c ∧ (len c = len (fst w) ∧ ∀ i, i < len (fst w) → ent c i ∈ Pw (FD D) (FL L))) ∧ ∀ p, p < len (fst w) → SeqR (RM (At (snd w))) (ent (fst w) p) (ent c p))
    (by simp only [Gd]; unfold SeqR RM At; bdd [Fn0.tup l, Fn0.memF hD, Fn0.memF hN, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]) fun w => by
    by_cases g : Gd (fst w) (snd w)
    · obtain ⟨c, h1, h2⟩ := ptsM_img l g.1 (m := len (fst w)) (κ := fst w) ⟨g.2.1.1, rfl, g.2.1.2⟩ g.2.2
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun k => absurd k g⟩
  refine ⟨J, hJ, fun P r κ t C T => ?_⟩
  have k := C.1; rw [show fst (fst P) = len κ from C.1.1.2.1.symm] at k
  have := h (pair κ t)
  simp only [fst_pair, snd_pair] at this
  exact this ⟨T.len.symm ▸ T, ⟨k.1.1, k.1.2.2⟩, fun i hi j hj q => T.len.symm ▸ k.2.1 i hi j hj q⟩

/-- **One set decides which data occur below a**, for each well-order Y and each name a over ω + Y. -/
theorem occ_below {D L : Set 𝔐.N} (w : WO D L) {a : 𝔐.N} (ha : a ∈ Pw (FD D) (FL L)) : ∃ F, F ∈ 𝔐.sets ∧ ∀ P, P ∈ F ↔ OccLt D L a P := by
  have l := w.toLin
  have o := sum_lin l
  have hD := l.dom; have hL := o.graph
  obtain ⟨O, hO, ρ, k, ⟨hρ, hk⟩, h1, h2⟩ := can_fn (𝔐 := 𝔐)
  have can {P : 𝔐.N} (h : OccLt D L a P) : P ∈ O := by
    obtain ⟨y, ⟨hy, d⟩, -⟩ := h
    obtain ⟨e, κ, -, C, -⟩ := form_ex l hy d; exact (h1 P).mpr ⟨_, κ, C⟩
  rcases zero_or_succ (len a) with a0 | ⟨n, an⟩
  · refine ⟨{P | ¬ P = P}, set0 (by bdd), fun P => iff_of_false (fun h => h rfl) ?_⟩
    rintro ⟨y, ⟨hy, -⟩, h⟩
    obtain ⟨p, hp, -⟩ := hy.1.zero
    exact lexS_nil a0 (h p hp)
  have a0 : 0 < len a := an ▸ pos_iff_ne_zero.mpr (succ_ne_zero _)
  let D₁ : Set 𝔐.N := {u | u ∈ D ∧ Less (FL L) (pair 1 u) (ent a 0)}
  by_cases A : ∀ m, ∃ e, Tup D₁ L m e
  · -- infinitely many elements below the first exponent
    refine ⟨O, hO, fun P => ⟨fun hP => ?_, can⟩⟩
    have C := h2 P hP
    obtain ⟨e, he⟩ := A (ρ P)
    have T : Tup D L (ρ P) e := ⟨he.seq, he.len, fun i hi => (he.dom i hi).1, he.inc⟩
    obtain ⟨y, y1, y2⟩ := img_ex' l C T
    refine ⟨y, (cop_iff l C).mpr ⟨e, T, y1, y2⟩, fun p hp => ?_⟩
    have hp := y1.2.1 ▸ hp
    refine ⟨0, a0, _root_.zero_le, fun i hi => absurd hi (not_lt_zero i), ?_⟩
    rcases zero_or_succ (len (ent y p)) with z | ⟨j, z⟩
    · exact .inl z.symm
    · have z0 : 0 < len (ent y p) := z ▸ pos_iff_ne_zero.mpr (succ_ne_zero _)
      refine .inr ⟨z0, ?_⟩
      have r := y2 p hp
      rcases (r.2.2.2 0 (r.2.2.1 ▸ z0)).cases with ⟨m, -, e'⟩ | ⟨u, v, -, e', b1, b2⟩ <;> rw [e']
      · obtain ⟨e₁, t₁⟩ := A 1
        have := (t₁.dom 0 zero_lt_one').2
        rcases fd_cases (ha.2.1 0 a0) with ⟨m', q⟩ | ⟨u, -, q⟩ <;> rw [q] at this ⊢
        · exact absurd this fl10
        · exact fl01
      · rw [← b2]; exact (he.dom u (he.len ▸ b1)).2
  · -- finitely many
    push Not at A
    obtain ⟨m, hm⟩ := A
    let D₂ : Set 𝔐.N := {u | u ∈ D ∧ ¬ Less (FL L) (ent a 0) (pair 1 u)}
    have w₂ : WO D₂ L := w.sub (set0 (by bdd [Fn0.memF hD, Fn0.less hL])) fun _ h => h.1
    have aD := ha.2.1 0 a0
    obtain ⟨b, hb⟩ := tup_bd w₂.toLin w₂.good (m := m + 1) fun e he => by
      obtain ⟨e', t1, t2⟩ := tup_pre w₂.toLin (r := m) (he.len.symm ▸ he) (he.len.symm ▸ (lt_succ_self m).le)
      refine hm e' ⟨t1.seq, t1.len, fun i hi => ⟨(t1.dom i hi).1, ?_⟩, t1.inc⟩
      rw [t2 i hi]
      have q := fl11.mpr (he.inc m (lt_succ_self m) i hi)
      have d1 := fd1 (he.dom i (hi.trans (lt_succ_self m))).1; have d2 := fd1 (he.dom m (lt_succ_self m)).1
      rcases o.tot _ _ d2 aD with z | z | z
      · exact o.tr _ _ _ d1 d2 aD q z
      · rw [← z]; exact q
      · exact absurd z (he.dom m (lt_succ_self m)).2
    obtain ⟨J, hJ, im⟩ := img_fn l
    have tp : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Tup D L (v 0) (v 1) := Fn0.tup l (.var 0) (.var 1)
    have lx : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => LexS (FL L) (v 0) (v 1) := Fn0.lexS hL (.var 0) (.var 1)
    refine ⟨{P | P ∈ O ∧ ∃ t, t < b ∧ (Tup D L (ρ P) t ∧ ∀ p, p < len (k P) → LexS (FL L) (ent (J (pair (k P) t)) p) a)}, set0 (by rdd [Fn.memF hO, tp.ap2, lx.ap2, hρ.app1, hk.app1, hJ.app1]), fun P => ⟨?_, fun h => ⟨can h, ?_⟩⟩⟩
    · rintro ⟨hP, t, -, T, h⟩
      obtain ⟨i1, i2⟩ := im P _ _ t (h2 P hP) T
      exact ⟨_, (cop_iff l (h2 P hP)).mpr ⟨t, T, i1, i2⟩, fun p hp => h p (i1.2.1 ▸ hp)⟩
    · have C := h2 P (can h)
      obtain ⟨y, hy, lt⟩ := h
      obtain ⟨t, T, y1, y2⟩ := (cop_iff l C).mp hy
      obtain ⟨i1, i2⟩ := im P _ _ t C T
      have e : J (pair (k P) t) = y := seq_ext i1.1 y1.1 (i1.2.1.trans y1.2.1.symm) fun p hp => by
        have hp := i1.2.1 ▸ hp
        exact (rm_PI (at_PI l (T.len.symm ▸ T))).eq (i2 p hp) (y2 p hp) rfl
      refine ⟨t, hb (ρ P) t ⟨T.seq, T.len, fun v hv => ⟨T.dom v hv, ?_⟩, T.inc⟩, T, fun p hp => by rw [e]; exact lt p (y1.2.1.symm ▸ hp)⟩
      -- the elements that are used are not above the first exponent
      obtain ⟨i, hi, j, hj, q⟩ := C.1.2.2 v hv
      have hi : i < len (k P) := C.1.1.2.1.symm ▸ hi
      have r := y2 i hi
      have hj' := r.2.2.1 ▸ hj
      have := exp_le o (y1.2.2 i hi) ha (lt i (y1.2.1.symm ▸ hi)) hj'
      have s := r.2.2.2 j hj
      rw [q] at s
      rcases s.cases with ⟨_, s, -⟩ | ⟨u, x, s, s', -, s''⟩
      · exact absurd s.symm ne_pair
      · rwa [s', ← s'', ← (pair_inj s).2] at this

end LogicUnity.CrossRepo.WeakBase.Omc
#print axioms LogicUnity.CrossRepo.WeakBase.Omc.occ_below

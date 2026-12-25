import LogicUnity.CrossRepo.RoadWeakBaseResLow
import LogicUnity.CrossRepo.RoadWeakBaseResMul

/-!
# WEAK BASE: the restriction theorem for the level with ω·ξ, over ω + Y, is WO(ω^ω) for each standard number of points

* **`ResM 𝔐 m`**: as `ResB 𝔐 m`, for the level with the map ω·ξ, in the worlds ω^(ω + Y), for each well-order Y of the model. The types are those of `RoadWeakBaseResMul`.
* `goodM`: WO(ω^ω) gives good pairs for m-tuples of names over ω + ω, m standard: such a name is a pair of names below ω^ω, and if both do not decrease, the name does not.
* `resM_up`, `resM_low`, **`resM_iff`**: for each standard m ≠ 0, `ResM 𝔐 m` ⇔ WO(ω^ω), in every model of RCA₀. For the lower bound no raising is needed: a name below ω^ω is fixed by its type.
* `resM_resB`: so for standard numbers of points not 0 the theorem with ω·ξ and the one without named maps are equivalent.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Res
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The statement -/

/-- The tuple s has the property given by the set Θ of types. -/
def TypInM (D L Θ : Set 𝔐.N) (s : 𝔐.N) : Prop := ∃ t, t ∈ Θ ∧ TypM D L s t
/-- ρ is a minimal tuple of the property. -/
def MinPM (D L : Set 𝔐.N) (m : 𝔐.N) (Θ : Set 𝔐.N) (ρ : 𝔐.N) : Prop :=
  (Pts (FD D) (FL L) m ρ ∧ TypInM D L Θ ρ) ∧ ∀ s, Pts (FD D) (FL L) m s → TypInM D L Θ s → Abv (FL L) m s ρ → s = ρ
/-- ρ is the least tuple of the type t. -/
def LeaM (D L : Set 𝔐.N) (m t ρ : 𝔐.N) : Prop := (Pts (FD D) (FL L) m ρ ∧ TypM D L ρ t) ∧ ∀ s, Pts (FD D) (FL L) m s → TypM D L s t → Abv (FL L) m ρ s
variable (𝔐) in
/-- **The restriction theorem for m points, for the level with ω·ξ, in the model.** -/
def ResM (m : 𝔐.N) : Prop := ∀ Θ : Set 𝔐.N, Θ ∈ 𝔐.sets → ∃ T : 𝔐.N, (∀ a, a < len T → ent T a ∈ Θ) ∧ ∀ D L : Set 𝔐.N, WO D L →
  (∀ ρ, MinPM D L m Θ ρ ↔ ∃ a, a < len T ∧ LeaM D L m (ent T a) ρ) ∧ ∀ s, Pts (FD D) (FL L) m s → TypInM D L Θ s → ∃ a, a < len T ∧ ∃ ρ, LeaM D L m (ent T a) ρ ∧ Abv (FL L) m ρ s

/-- Φ depends only on the datum of a closed tuple around the points and on their places in it. -/
def InvM (m : 𝔐.N) (Φ : Set 𝔐.N → Set 𝔐.N → 𝔐.N → Prop) : Prop := ∀ (D L D' L' : Set 𝔐.N) (P y y' s s' σ : 𝔐.N), Lin D L → Lin D' L' → ClosedM D L y → ClosedM D' L' y' → DatM D L P y → DatM D' L' P y' →
  Pts (FD D) (FL L) m s → Pts (FD D') (FL L') m s' → Plc y s σ → Plc y' s' σ → Φ D L s → Φ D' L' s'
/-- The types of the tuples with the property Φ. -/
def TypOfM (m : 𝔐.N) (Φ : Set 𝔐.N → Set 𝔐.N → 𝔐.N → Prop) : Set 𝔐.N := {t | ∃ D L s, Lin D L ∧ Pts (FD D) (FL L) m s ∧ TypM D L s t ∧ Φ D L s}
theorem propM_iff {m : 𝔐.N} {Φ : Set 𝔐.N → Set 𝔐.N → 𝔐.N → Prop} (inv : InvM m Φ) {D L : Set 𝔐.N} (l : Lin D L) {s : 𝔐.N} (hs : Pts (FD D) (FL L) m s) : Φ D L s ↔ TypInM D L (TypOfM m Φ) s := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := typM_ex l hs
    exact ⟨t, ⟨D, L, s, l, hs, ht, h⟩, ht⟩
  · rintro ⟨t, ⟨D', L', s', l', hs', ⟨y', k1, -, k2, k3⟩, h⟩, y, h1, -, h2, h3⟩
    exact inv _ _ _ _ _ _ _ _ _ _ l' l k1.1.1 h1.1.1 k2 h2 hs' hs k3 h3 h
theorem typInM_inv (m : 𝔐.N) (Θ : Set 𝔐.N) : InvM m fun D L s => TypInM D L Θ s := fun _ _ _ _ _ _ _ _ _ _ l l' h1 h2 h3 h4 h5 h6 h7 h8 ⟨t, ht, k⟩ => ⟨t, ht, typM_inv l l' h1 h2 h3 h4 h5 h6 h7 h8 k⟩

/-! ### Good pairs over ω + ω -/

/-- The name x over ω + ω: a for the exponents in the second part, then b for the finite ones. -/
def Spl (x a b : 𝔐.N) : Prop := len x = len a + len b ∧ (∀ i, i < len a → ent x i = pair 1 (ent a i)) ∧ ∀ i, i < len b → ent x (len a + i) = pair 0 (ent b i)

theorem spl_ex {x : 𝔐.N} (hx : x ∈ Pw (FD Set.univ) (FL (NLt 𝔐))) : ∃ a b, (a ∈ Pw Set.univ (NLt 𝔐) ∧ b ∈ Pw Set.univ (NLt 𝔐)) ∧ Spl x a b := by
  obtain ⟨h, h1, h2⟩ := sig_least (P := fun h => h = len x ∨ (h < len x ∧ fst (ent x h) = 0)) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent, Fn0.fst])) (.inl rfl)
  have hl : h ≤ len x := h1.elim le_of_eq fun h => h.1.le
  obtain ⟨r, hr⟩ := le_iff_exists_add.mp hl
  have A {i : 𝔐.N} (hi : i < h) : ent x i = pair 1 (snd (ent x i)) := by
    have hi' := hi.trans_le hl
    rcases fd_cases (hx.2.1 i hi') with ⟨n, e⟩ | ⟨u, -, e⟩
    · exact absurd (.inr ⟨hi', by rw [e, fst_pair]⟩) (h2 i hi)
    · rw [e, snd_pair]
  have B {i : 𝔐.N} (hi : i < r) : ent x (h + i) = pair 0 (snd (ent x (h + i))) := by
    have hi' : h + i < len x := hr ▸ add_lt_add_right hi h
    rcases fd_cases (hx.2.1 _ hi') with ⟨n, e⟩ | ⟨u, -, e⟩
    · rw [e, snd_pair]
    · rcases h1 with q | ⟨q1, q2⟩
      · exact absurd (q ▸ le_self_add.trans_lt hi') (RCA0.irrefl _)
      · have e0 : ent x h = pair 0 (snd (ent x h)) := by
          rcases fd_cases (hx.2.1 h q1) with ⟨n, e⟩ | ⟨u, -, e⟩
          · rw [e, snd_pair]
          · rw [e, fst_pair] at q2; exact absurd q2.symm ne01
        rcases zero_or_succ i with rfl | ⟨j, rfl⟩
        · rw [_root_.add_zero] at e ⊢; exact e0
        · refine absurd ?_ (hx.2.2 _ hi' h (lt_add_of_pos_right _ (pos_iff_ne_zero.mpr (succ_ne_zero _))))
          rw [e, e0]; exact fl01
  obtain ⟨a, a1, a2, a3⟩ := seq_fn (g := fun i => snd (ent x i)) (by bdd [Fn0.ent, Fn0.snd]) h
  obtain ⟨b, b1, b2, b3⟩ := seq_fn (g := fun i => snd (ent x (h + i))) (by bdd [Fn0.ent, Fn0.snd]) r
  have A' {i : 𝔐.N} (hi : i < h) : ent x i = pair 1 (ent a i) := by rw [a3 i hi]; exact A hi
  have B' {i : 𝔐.N} (hi : i < r) : ent x (h + i) = pair 0 (ent b i) := by rw [b3 i hi]; exact B hi
  refine ⟨a, b, ⟨⟨a1, fun _ _ => Set.mem_univ _, fun i hi j hj q => ?_⟩, b1, fun _ _ => Set.mem_univ _, fun i hi j hj q => ?_⟩, by rw [a2, b2]; exact hr, fun i hi => A' (a2 ▸ hi), fun i hi => by rw [a2]; exact B' (b2 ▸ hi)⟩
  · have hi := a2 ▸ hi
    refine hx.2.2 i (hi.trans_le hl) j hj ?_
    rw [A' hi, A' (hj.trans hi)]; exact fl11.mpr q
  · have hi := b2 ▸ hi
    refine hx.2.2 (h + i) (hr ▸ add_lt_add_right hi h) (h + j) (add_lt_add_right hj h) ?_
    rw [B' hi, B' (hj.trans hi)]; exact fl00.mpr (nlt.mp q)

/-- **If a name is smaller, one of its two parts is.** -/
theorem spl_lt {x a b x' a' b' : 𝔐.N} (h : Spl x a b) (h' : Spl x' a' b') (q : LexS (FL (NLt 𝔐)) x' x) : LexS (NLt 𝔐) a' a ∨ LexS (NLt 𝔐) b' b := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨k1, k2, k3⟩ := h'
  obtain ⟨k, l1, l2, l3, l4⟩ := q
  -- where x' has a finite exponent before k, so has x
  have F {i : 𝔐.N} (hi : i < k) : i < len a ↔ i < len a' := by
    have e := l3 i hi
    constructor
    · intro c
      by_contra d
      obtain ⟨j, rfl⟩ := le_iff_exists_add.mp (not_lt.mp d)
      have hj : j < len b' := (add_lt_add_iff_left (len a')).mp (k1 ▸ hi.trans_le l2)
      rw [k3 j hj, h2 _ c] at e; exact ne_pair e
    · intro c
      by_contra d
      obtain ⟨j, rfl⟩ := le_iff_exists_add.mp (not_lt.mp d)
      have hj : j < len b := (add_lt_add_iff_left (len a)).mp (h1 ▸ hi.trans l1)
      rw [h3 j hj, k2 _ c] at e; exact ne_pair e.symm
  rcases lt_or_ge k (len a) with c | c
  · left
    have ka : k ≤ len a' := not_lt.mp fun d => RCA0.irrefl _ ((F d).mp (d.trans c))
    refine ⟨k, c, ka, fun i hi => ?_, ?_⟩
    · have e := l3 i hi
      rw [k2 i (hi.trans_le ka), h2 i (hi.trans c)] at e; exact (pair_inj e).2
    · rcases ka.eq_or_lt with d | d
      · exact .inl d
      · refine .inr ⟨d, ?_⟩
        rcases l4 with e | ⟨-, e⟩
        · exact absurd (d.trans_le (k1 ▸ le_self_add)) (e ▸ RCA0.irrefl _)
        · rw [k2 k d, h2 k c] at e; exact fl11.mp e
  · right
    obtain ⟨j, rfl⟩ := le_iff_exists_add.mp c
    have hj : j < len b := (add_lt_add_iff_left (len a)).mp (h1 ▸ l1)
    have ea : len a' = len a := by
      rcases lt_trichotomy (len a') (len a) with d | d | d
      · exact absurd ((F (d.trans_le c)).mp d) (RCA0.irrefl _)
      · exact d
      · rcases c.eq_or_lt with e | e
        · rcases l4 with g | ⟨-, g⟩
          · exact absurd (d.trans_le (k1 ▸ le_self_add : len a' ≤ len x')) (by rw [← g, ← e]; exact RCA0.irrefl _)
          · rw [h3 j hj, k2 _ (e ▸ d)] at g; exact absurd g fl10
        · exact absurd ((F e).mpr d) (RCA0.irrefl _)
    rw [ea] at k1 k3
    refine ⟨j, hj, (add_le_add_iff_left (len a)).mp (k1 ▸ l2), fun i hi => ?_, ?_⟩
    · have hb : i < len b' := hi.trans_le ((add_le_add_iff_left (len a)).mp (k1 ▸ l2))
      have e := l3 (len a + i) (add_lt_add_right hi _)
      rw [k3 i hb, h3 i (hi.trans hj)] at e; exact (pair_inj e).2
    · rcases l4 with e | ⟨e1, e2⟩
      · exact .inl (add_left_cancel (e.trans k1))
      · have hb : j < len b' := (add_lt_add_iff_left (len a)).mp (k1 ▸ e1)
        rw [k3 j hb, h3 j hj] at e2
        exact .inr ⟨hb, nlt.mpr (fl00.mp e2)⟩

/-- **WO(ω^ω) gives good pairs for m-tuples of names below ω^(ω·2)**, m standard. -/
theorem goodM (W : WOo 𝔐) (m : ℕ) : GoodP (FD Set.univ) (FL (NLt 𝔐)) (m : 𝔐.N) := by
  intro κ hκ h
  have hD := (pw_lin (sum_lin (nlt_lin (𝔐 := 𝔐)))).dom
  have hE := (pw_lin (nlt_lin (𝔐 := 𝔐))).dom
  obtain ⟨g, hg, gs⟩ := fn_ch (R := fun x z => x ∈ Pw (FD Set.univ) (FL (NLt 𝔐)) → (fst z ∈ Pw Set.univ (NLt 𝔐) ∧ snd z ∈ Pw Set.univ (NLt 𝔐)) ∧ Spl x (fst z) (snd z))
    (by unfold Spl; bdd [Fn0.memF hD, Fn0.memF hE, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]) fun x => by
      by_cases hx : x ∈ Pw (FD Set.univ) (FL (NLt 𝔐))
      · obtain ⟨a, b, h⟩ := spl_ex hx; exact ⟨pair a b, fun _ => by rw [fst_pair, snd_pair]; exact h⟩
      · exact ⟨0, fun k => absurd k hx⟩
  classical
  obtain ⟨M, hM⟩ : ∃ M : 𝔐.N, M = (m : 𝔐.N) := ⟨_, rfl⟩
  rw [← hM] at h ⊢
  let v (n c : 𝔐.N) : 𝔐.N := if c < M then fst (g (ent (κ n) c)) else snd (g (ent (κ n) (sb c M)))
  have hv : Fn fun w : Fin 2 → 𝔐.N => v (w 1) (w 0) := by simp only [v]; rdd [hg.app1, hκ.app1, fn_sb.app2]
  let V (n : 𝔐.N) : 𝔐.N := mkS (M + M) (v n)
  have hV : Fn fun w : Fin 1 → 𝔐.N => V (w 0) := Fn.mkS (B := fun _ : Fin 1 → 𝔐.N => M + M) (g := fun w c => v (w 0) c) (.const _) hv
  have Vs (n c : 𝔐.N) (hc : c < M + M) : ent (V n) c = v n c := (mkS_spec (g := v n) (hv.app2 (F := fun c x => v x c) (.var 0) (.const n)) (M + M)).2.2 c hc
  have G (n c : 𝔐.N) (hc : c < M) := gs _ ((h n).2.2 c hc)
  have V1 (n c : 𝔐.N) (hc : c < M) : ent (V n) c = fst (g (ent (κ n) c)) := by rw [Vs n c (hc.trans_le le_self_add)]; simp only [v, if_pos hc]
  have V2 (n c : 𝔐.N) (hc : c < M) : ent (V n) (M + c) = snd (g (ent (κ n) c)) := by
    rw [Vs n _ (add_lt_add_right hc M)]; simp only [v, if_neg (not_lt.mpr (le_self_add : M ≤ M + c)), sb_left]
  have eM : ((m + m : ℕ) : 𝔐.N) = M + M := by rw [Nat.cast_add, hM]
  obtain ⟨i, j, ij, a, -⟩ := prod W (m + m) 0 (v := fun _ => 0) hV (.const 0) fun n c hc => by
    rw [eM] at hc
    rcases lt_or_ge c M with q | q
    · rw [V1 n c q]; exact (G n c q).1.1
    · obtain ⟨d, rfl⟩ := le_iff_exists_add.mp q
      have hd := (add_lt_add_iff_left M).mp hc
      rw [V2 n d hd]; exact (G n d hd).1.2
  rw [eM] at a
  refine ⟨i, j, ij, fun c hc q => ?_⟩
  rcases spl_lt (G i c hc).2 (G j c hc).2 q with k | k
  · exact a c (hc.trans_le le_self_add) (by rw [V1 j c hc, V1 i c hc]; exact k)
  · exact a (M + c) (add_lt_add_right hc M) (by rw [V2 j c hc, V2 i c hc]; exact k)

/-! ### Canonical tuples over a well-order -/

theorem CanM.lt {m r r' κ : 𝔐.N} (h : CanM m r κ) (h' : CanM m r' κ) : r ≤ r' := not_lt.mp fun q => by
  obtain ⟨i, hi, j, hj, e⟩ := h.2.2 r' q
  have := h'.2.1 i hi j hj
  rw [e, fst_pair, snd_pair] at this
  exact RCA0.irrefl _ (this rfl)
theorem CanM.bd {m r κ : 𝔐.N} (h : CanM m r κ) : r < κ + 1 + 1 := by
  by_contra c
  obtain ⟨i, -, j, -, e⟩ := h.2.2 (κ + 1) ((lt_succ_self _).trans_le (not_lt.mp c))
  have : κ + 1 ≤ κ := (snd_le_pair 1 (κ + 1)).trans (e ▸ (ent_le _ _).trans (ent_le _ _))
  exact RCA0.irrefl _ ((lt_succ_self κ).trans_le this)

/-- A smaller canonical tuple has no more elements of the second part. -/
theorem canM_le {m r n c κ : 𝔐.N} (h : CanM m r c) (hκ : Pts (FD Set.univ) (FL (NLt 𝔐)) m κ) (b : ∀ i, i < m → ∀ j, j < len (ent κ i) → fst (ent (ent κ i) j) = 1 → snd (ent (ent κ i) j) < n) (a : Abv (FL (NLt 𝔐)) m c κ) : r ≤ n := by
  by_contra q
  obtain ⟨i, hi, j, hj, e⟩ := h.2.2 n (not_le.mp q)
  have c0 : 0 < len (ent c i) := _root_.zero_le.trans_lt hj
  have n0 : ∃ u, ent (ent c i) 0 = pair 1 u ∧ n ≤ u := by
    rcases zero_or_succ j with rfl | ⟨j, rfl⟩
    · exact ⟨n, e, le_rfl⟩
    · have := (h.1.2.2 i hi).2.2 _ hj 0 (pos_iff_ne_zero.mpr (succ_ne_zero _))
      rw [e] at this
      rcases fd_cases ((h.1.2.2 i hi).2.1 0 c0) with ⟨k, e'⟩ | ⟨u, -, e'⟩
      · rw [e'] at this; exact absurd fl01 this
      · rw [e', fl11] at this; exact ⟨u, e', not_lt.mp fun q => this (nlt.mpr q)⟩
  obtain ⟨u, e1, e2⟩ := n0
  refine a i hi ⟨0, c0, _root_.zero_le, fun x hx => absurd hx (not_lt_zero x), ?_⟩
  rcases zero_or_succ (len (ent κ i)) with z | ⟨k, z⟩
  · exact .inl z.symm
  · have p : 0 < len (ent κ i) := z ▸ pos_iff_ne_zero.mpr (succ_ne_zero _)
    refine .inr ⟨p, ?_⟩
    rw [e1]
    have b0 := b i hi 0 p
    rcases fd_cases ((hκ.2.2 i hi).2.1 0 p) with ⟨k, e'⟩ | ⟨w, -, e'⟩
    · rw [e']; exact fl01
    · rw [e', fst_pair, snd_pair] at b0; rw [e', fl11]; exact nlt.mpr ((b0 rfl).trans_le e2)

section
variable {D L : Set 𝔐.N}
/-- Images under lists of which one is below the other. -/
theorem img_le {e e' c ρ ρ' m : 𝔐.N} (le : ∀ x, x < len e → x < len e' → ¬ Less L (ent e' x) (ent e x)) (h : ImgM m e c ρ) (h' : ImgM m e' c ρ') : Abv (FL L) m ρ ρ' := fun i hi => by
  refine lexL.not.mp (seq_le (fun x a b ha hb => ?_) (h i hi) (h' i hi))
  rcases ha.cases with ⟨n, rfl, rfl⟩ | ⟨u, v, rfl, rfl, a1, a2⟩ <;> rcases hb.cases with ⟨n', e1, rfl⟩ | ⟨u', v', e1, rfl, b1, b2⟩
  · rw [fl00, (pair_inj e1).2]; exact RCA0.irrefl _
  · exact absurd e1 ne_pair
  · exact absurd e1.symm ne_pair
  · obtain rfl := (pair_inj e1).2
    rw [fl11, ← a2, ← b2]; exact le _ a1 b1

/-- **The least tuple of a type**: the canonical tuple with the first elements of Y. -/
theorem leaM_img (l : Lin D L) {m r c t u ρ : 𝔐.N} (h : CanM m r c) (k : TypM Set.univ (NLt 𝔐) c t) (hu : LeastTup D L r u) (hρ : Pts (FD D) (FL L) m ρ) (i : ImgM m u c ρ) : LeaM D L m t ρ := by
  refine ⟨⟨hρ, (canM_typ l hρ (LeastTup.self hu) h.1 i).mpr k⟩, fun s hs ts => ?_⟩
  obtain ⟨e, κ, e1, e2, e3⟩ := canM_ex l hs
  obtain rfl := canM_uniq e2 h ((canM_typ l hs e1 e2.1 e3).mp ts) k
  have er : len e = r := le_antisymm (e2.lt h) (h.lt e2)
  exact img_le (fun x hx _ => hu.2 e (er ▸ e1) x (hu.1.len ▸ hx)) i e3

theorem lowM_ex (w : WO D L) {m r c e κ s : 𝔐.N} (h : CanM m r c) (e1 : Tup D L (len e) e) (e2 : CanM m (len e) κ) (hs : Pts (FD D) (FL L) m s) (e3 : ImgM m e κ s) (a : Abv (FL (NLt 𝔐)) m c κ) :
    ∃ u ρ, LeastTup D L r u ∧ Pts (FD D) (FL L) m ρ ∧ ImgM m u c ρ ∧ Abv (FL L) m ρ s := by
  have l := w.toLin
  have rl : r ≤ len e := canM_le h e2.1 e2.2.1 a
  obtain ⟨e', t1, t2⟩ := tup_pre l e1 rl
  obtain ⟨u, hu⟩ := first_tuple w t1
  obtain ⟨ρ, r1, r2⟩ := ptsM_img l (LeastTup.self hu) h.1 fun i hi j hj q => hu.1.len.symm ▸ h.2.1 i hi j hj q
  obtain ⟨σ, s1, s2⟩ := ptsM_img l e1 h.1 fun i hi j hj q => (h.2.1 i hi j hj q).trans_le rl
  refine ⟨u, ρ, hu, r1, r2, abv_tr (sum_lin l) r1 s1 hs (img_le (fun x hx _ => ?_) r2 s2) fun j hj q => a j hj ?_⟩
  · rw [← t2 x (hu.1.len ▸ hx)]; exact hu.2 e' t1 x (hu.1.len ▸ hx)
  · exact lexL.mp (((rm_PI (at_PI l e1)).seq _ _ _ _ (e3 j hj) (s2 j hj)).1.mpr (lexL.mpr q))
end

/-- Canonical, for some number of elements of the second part. -/
def CnM (m κ : 𝔐.N) : Prop := ∃ r, r < κ + 1 + 1 ∧ CanM m r κ
theorem CanM.cn {m r κ : 𝔐.N} (h : CanM m r κ) : CnM m κ := ⟨r, h.bd, h⟩
theorem cnM_sig (m : 𝔐.N) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => CnM m (v 0) := by
  have hD := (pw_lin (sum_lin (nlt_lin (𝔐 := 𝔐)))).dom
  unfold CnM CanM Pts; bdd [Fn0.memF hD, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]

/-- **The type of a canonical tuple, as a function of the model.** -/
theorem tauM_ex (m : 𝔐.N) : ∃ τ : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => τ (v 0)) ∧ ∀ κ, CnM m κ → TypM Set.univ (NLt 𝔐) κ (τ κ) := by
  have l := nlt_lin (𝔐 := 𝔐)
  have o := sum_lin l
  have dn := dn_sig (𝔐 := 𝔐)
  obtain ⟨T, hT, e⟩ := datM_sig l
  -- closedness by a bounded condition
  let K (y : 𝔐.N) : Prop := ClsF (FD Set.univ) (FL (NLt 𝔐)) 0 y ∧ ∀ q, q < len y → (∀ k, k < len (ent y q) → ¬ ent (ent y q) k = pair 0 0) → ∃ r, r < len y ∧ ShR (ent y r) (ent y q)
  have hK (y : 𝔐.N) : K y ↔ ClosedM Set.univ (NLt 𝔐) y := by
    refine Iff.trans ?_ (and_congr_left' (closed_iff o pw_nil).symm)
    refine and_congr_right fun hc => ⟨fun h z hz q hq S => ?_, fun h' q hq v => ?_⟩
    · obtain ⟨r, hr, S'⟩ := h q hq ((val_no (hc.1.dom q hq)).mp ⟨z, hz, S⟩)
      exact ⟨r, hr, (sf_PI (NLt 𝔐) 1).symm.eq S'.symm S.symm rfl⟩
    · obtain ⟨z, hz, S⟩ := (val_no (hc.1.dom q hq)).mpr v
      obtain ⟨r, hr, rfl⟩ := h' z hz q hq S
      exact ⟨r, hr, S⟩
  have key : ∀ κ, ∃ x, CnM m κ → (K (snd x) ∧ Has (snd x) κ ∧ OwnM κ (snd x)) ∧ (fst x = pair (fst (fst x)) (snd (fst x)) ∧ T (fst (fst x)) (snd x) ∧ Plc (snd x) κ (snd (fst x))) := by
    intro κ
    by_cases h : CnM m κ
    · obtain ⟨r, -, h⟩ := id h
      obtain ⟨t, y, h1, h2, h3, h4⟩ := typM_ex l h.1
      obtain ⟨k1, k2, k3⟩ := (hullM_iff l h.1).mp h1
      exact ⟨pair t y, fun _ => by rw [fst_pair, snd_pair]; exact ⟨⟨(hK _).mpr k1, k2, k3⟩, h2, (e y k1.1.tup.dom _).mp h3, h4⟩⟩
    · exact ⟨0, fun k => absurd k h⟩
  obtain ⟨g, hg, hs⟩ := fn_ch (by unfold Has OwnM Plc; simp only [K]; bdd [(cnM_sig m).app1, clsF_sig o 0, hT.app2, dn.app3, sh_sig, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]) key
  refine ⟨fun κ => fst (g κ), by rdd [hg.app1], fun κ h => ?_⟩
  obtain ⟨⟨k1, k2, k3⟩, h2, h3, h4⟩ := hs κ h
  obtain ⟨r, -, h⟩ := h
  have k1 := (hK _).mp k1
  exact ⟨snd (g κ), (hullM_iff l h.1).mpr ⟨k1, k2, k3⟩, h2, (e _ k1.1.tup.dom _).mpr h3, h4⟩

/-! ### The restriction theorem -/

/-- **Good pairs over ω + ω give the restriction theorem**, for each m of the model. -/
theorem resM_of_good {m : 𝔐.N} (G : GoodP (FD Set.univ) (FL (NLt 𝔐)) m) : ResM 𝔐 m := by
  intro Θ hΘ
  have ln := nlt_lin (𝔐 := 𝔐)
  have lo := sum_lin ln
  obtain ⟨τ, hτ, τs⟩ := tauM_ex m
  let C (κ : 𝔐.N) : Prop := CnM m κ ∧ τ κ ∈ Θ
  have hC : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => C (v 0) := by
    have h1 := cnM_sig m
    have h2 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 ∈ Θ := Fn0.memF hΘ (.var 0)
    simp only [C]; rdd [h1.app1, h2.ap1, hτ.app1]
  have sub (κ : 𝔐.N) (h : C κ) : Pts (FD Set.univ) (FL (NLt 𝔐)) m κ := by obtain ⟨⟨r, -, h⟩, -⟩ := h; exact h.1
  obtain ⟨b, hb⟩ := basis lo hC sub G
  obtain ⟨bd, hM⟩ := min_sig lo hC sub hb
  obtain ⟨N, -, hN⟩ := sort_ex ln hM (fun _ _ => Set.mem_univ _) (b + 1)
  have hf : Fn fun v : Fin 1 → 𝔐.N => τ (ent N (v 0)) := by rdd [hτ.app1]
  obtain ⟨-, T1, T2⟩ := mkS_spec (g := fun a => τ (ent N a)) hf (len N)
  generalize mkS (len N) (fun a => τ (ent N a)) = T at T1 T2
  have ofT {a : 𝔐.N} (ha : a < len T) : ∃ c, MinC (FL (NLt 𝔐)) m C c ∧ ent T a = τ c := ⟨_, ((hN _).mp ⟨a, T1 ▸ ha, rfl⟩).2, T2 a (T1 ▸ ha)⟩
  have toT {c : 𝔐.N} (h : MinC (FL (NLt 𝔐)) m C c) : ∃ a, a < len T ∧ ent T a = τ c := by
    obtain ⟨a, ha, e⟩ := (hN c).mpr ⟨bd c h, h⟩
    exact ⟨a, T1 ▸ ha, by rw [T2 a ha, e]⟩
  have inT {a : 𝔐.N} (ha : a < len T) : ent T a ∈ Θ := by obtain ⟨c, h, e⟩ := ofT ha; rw [e]; exact h.1.2
  refine ⟨T, fun a ha => inT ha, fun D L w => ?_⟩
  have l := w.toLin
  have o := sum_lin l
  have low {s : 𝔐.N} (hs : Pts (FD D) (FL L) m s) (ts : TypInM D L Θ s) : ∃ c r u ρ, MinC (FL (NLt 𝔐)) m C c ∧ CanM m r c ∧ LeastTup D L r u ∧ Pts (FD D) (FL L) m ρ ∧ ImgM m u c ρ ∧ Abv (FL L) m ρ s := by
    obtain ⟨t, t1, t2⟩ := ts
    obtain ⟨e, κ, e1, e2, e3⟩ := canM_ex l hs
    have hκ : C κ := ⟨e2.cn, typM_uniq ln ((canM_typ l hs e1 e2.1 e3).mp t2) (τs κ e2.cn) ▸ t1⟩
    obtain ⟨c, c1, c2⟩ := min_below lo hC sub hb hκ
    obtain ⟨r, -, hr⟩ := c1.1.1
    obtain ⟨u, ρ, h1, h2, h3, h4⟩ := lowM_ex w hr e1 e2 hs e3 c2
    exact ⟨c, r, u, ρ, c1, hr, h1, h2, h3, h4⟩
  have P3 (s : 𝔐.N) (hs : Pts (FD D) (FL L) m s) (ts : TypInM D L Θ s) : ∃ a, a < len T ∧ ∃ ρ, LeaM D L m (ent T a) ρ ∧ Abv (FL L) m ρ s := by
    obtain ⟨c, r, u, ρ, h1, h2, h3, h4, h5, h6⟩ := low hs ts
    obtain ⟨a, ha, e⟩ := toT h1
    exact ⟨a, ha, ρ, e ▸ leaM_img l h2 (τs c h2.cn) h3 h4 h5, h6⟩
  refine ⟨fun ρ => ⟨fun h => ?_, fun ⟨a, ha, h⟩ => ?_⟩, P3⟩
  · obtain ⟨a, ha, ρ', h1, h2⟩ := P3 ρ h.1.1 h.1.2
    exact ⟨a, ha, h.2 ρ' h1.1.1 ⟨_, inT ha, h1.1.2⟩ h2 ▸ h1⟩
  · refine ⟨⟨h.1.1, _, inT ha, h.1.2⟩, fun s hs ts le => ?_⟩
    obtain ⟨c, c1, c2⟩ := ofT ha
    obtain ⟨r, -, hr⟩ := id c1.1.1
    obtain ⟨e, κ, e1, e2, e3⟩ := canM_ex l h.1.1
    obtain rfl := canM_uniq e2 hr ((canM_typ l h.1.1 e1 e2.1 e3).mp (c2 ▸ h.1.2)) (τs c hr.cn)
    obtain ⟨u, hu⟩ := first_tuple w e1
    obtain ⟨ρ0, r1, r2⟩ := ptsM_img l (LeastTup.self hu) e2.1 fun i hi j hj q => hu.1.len.symm ▸ e2.2.1 i hi j hj q
    have l0 : LeaM D L m (τ κ) ρ0 := leaM_img l e2 (τs _ hr.cn) hu r1 r2
    obtain rfl := abv_anti o h.1.1 r1 (h.2 ρ0 r1 (c2 ▸ l0.1.2)) (l0.2 ρ h.1.1 (c2 ▸ h.1.2))
    obtain ⟨c', r', u', ρ', k1, k2, k3, k4, k5, k6⟩ := low hs ts
    have le' := abv_tr o k4 hs h.1.1 k6 le
    have both : ∃ v, Tup D L (len v) v ∧ ImgM m v κ ρ ∧ ImgM m v c' ρ' := by
      have ext {a b r r' x y : 𝔐.N} (ha : LeastTup D L r a) (hb : LeastTup D L r' b) (q : r ≤ r') (h : ImgM m a x y) : ImgM m b x y := fun i hi => by
        obtain ⟨p1, p2, p3, p4⟩ := h i hi
        refine ⟨p1, p2, p3, fun j hj => ?_⟩
        rcases (p4 j hj).cases with ⟨n, a1, a2⟩ | ⟨x', y', a1, a2, q1, q2⟩ <;> rw [a1, a2]
        · exact rm0 n
        · have q1 := ha.1.len ▸ q1
          exact rm1 ⟨hb.1.len.symm ▸ q1.trans_le q, (least_agree l ha hb q _ q1).symm.trans q2⟩
      rcases le_total (len e) r' with q | q
      · exact ⟨u', LeastTup.self k3, ext hu k3 q r2, k5⟩
      · exact ⟨u, LeastTup.self hu, r2, ext k3 hu q k5⟩
    obtain ⟨v, v1, v2, v3⟩ := both
    have Q := rm_PI (at_PI l v1)
    obtain rfl := c1.2 c' k1.1 fun i hi q => le' i hi (lexL.mp ((Q.seq _ _ _ _ (v2 i hi) (v3 i hi)).1.mp (lexL.mpr q)))
    obtain rfl : ρ' = ρ := seq_ext k4.1 h.1.1.1 (k4.2.1.trans h.1.1.2.1.symm) fun i hi => Q.eq (v3 i (k4.2.1 ▸ hi)) (v2 i (k4.2.1 ▸ hi)) rfl
    exact abv_anti o hs k4 le k6

/-- **WO(ω^ω) gives the restriction theorem with ω·ξ for each standard number of points.** -/
theorem resM_up (W : WOo 𝔐) (m : ℕ) : ResM 𝔐 (m : 𝔐.N) := resM_of_good (goodM W m)

/-- **The restriction theorem with ω·ξ for some number m ≠ 0 of points gives WO(ω^ω).** -/
theorem resM_low {m : 𝔐.N} (hm : m ≠ 0) (R : ResM 𝔐 m) : WOo 𝔐 := by
  have l := nlt_lin (𝔐 := 𝔐)
  have o := sum_lin l
  have L := pw_lin l
  refine ⟨L, ?_⟩
  rintro ⟨F, f, fd, fs⟩
  have hf := val_fn f
  -- the names in the finite part
  let E (e f : 𝔐.N) : Prop := f = pair 0 e
  have hE : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => E (v 0) (v 1) := by simp only [E]; bdd
  have PE : PI (NLt 𝔐) (FL (NLt 𝔐)) E := by
    rintro e _ e' _ rfl rfl
    exact ⟨nlt.trans fl00.symm, fun h => by rw [h], fun h => (pair_inj h).2⟩
  have hS : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => SeqR E (v 0) (v 1) := Fn0.seqR hE (.var 0) (.var 1)
  obtain ⟨g, hg, gs⟩ := fn_ch (R := fun n y => SeqR E (f.val n) y) (by rdd [hS.ap2, hf.app1]) fun n => by
    obtain ⟨y, h1, h2, h3⟩ := seq_fn (g := fun i => pair 0 (ent (f.val n) i)) (by bdd [Fn0.ent]) (len (f.val n))
    exact ⟨y, (fd n).1, h1, h2.symm, h3⟩
  have gd (n : 𝔐.N) : g n ∈ Pw (FD Set.univ) (FL (NLt 𝔐)) := PI.pw PE (gs n) (fd n) fun i hi => by
    rw [show ent (g n) i = _ from (gs n).2.2.2 i ((gs n).2.2.1 ▸ hi)]; exact fd0 _
  have g0 (n i : 𝔐.N) (hi : i < len (g n)) : ∃ k, ent (g n) i = pair 0 k := ⟨_, (gs n).2.2.2 i ((gs n).2.2.1 ▸ hi)⟩
  have hl : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => LexS (NLt 𝔐) (w 0) (w 1) := Fn0.lexS l.graph (.var 0) (.var 1)
  have fm : ∀ j i, i < j → LexS (NLt 𝔐) (f.val j) (f.val i) := by
    refine indF (P := fun j => ∀ i, i < j → LexS (NLt 𝔐) (f.val j) (f.val i)) (by rdd [hl.ap2, hf.app1]) (fun i hi => absurd hi (not_lt_zero i)) fun j ih i hi => ?_
    rcases (lt_succ _ _).mp hi with q | rfl
    · exact lexL.mp (L.tr _ _ _ (fd _) (fd _) (fd _) (fs j) (lexL.mpr (ih i q)))
    · exact lexL.mp (fs i)
  have gm (j i : 𝔐.N) (h : i < j) : LexS (FL (NLt 𝔐)) (g j) (g i) := PE.lex (gs j) (gs i) (fm j i h)
  -- constant tuples
  let κ (n : 𝔐.N) : 𝔐.N := mkS m fun _ => g n
  have hκ : Fn fun w : Fin 1 → 𝔐.N => κ (w 0) := Fn.mkS (B := fun _ : Fin 1 → 𝔐.N => m) (g := fun w _ => g (w 0)) (.const _) (by rdd [hg.app1])
  have κs (n : 𝔐.N) := mkS_spec (g := fun _ => g n) (.const _) m
  have κe (n i : 𝔐.N) (hi : i < m) : ent (κ n) i = g n := (κs n).2.2 i hi
  have m0 : 0 < m := pos_iff_ne_zero.mpr hm
  have κc (n : 𝔐.N) : CanM m 0 (κ n) := by
    refine ⟨⟨(κs n).1, (κs n).2.1, fun i hi => by rw [κe n i hi]; exact gd n⟩, fun i hi j hj q => ?_, fun v hv => absurd hv (not_lt_zero v)⟩
    rw [κe n i hi] at hj q
    obtain ⟨k, e⟩ := g0 n j hj
    rw [e, fst_pair] at q; exact absurd q ne01
  obtain ⟨τ, hτ, τs⟩ := tauM_ex m
  have ts (n : 𝔐.N) := τs (κ n) (κc n).cn
  have inj (i j : 𝔐.N) (q : i < j) : ¬ τ (κ j) = τ (κ i) := fun e => by
    have := canM_uniq (κc j) (κc i) (ts j) (e ▸ ts i)
    have : g j = g i := by rw [← κe j 0 m0, this, κe i 0 m0]
    exact (pw_lin o).irr _ (gd i) (lexL.mpr (this ▸ gm j i q))
  have hσ : Fn fun w : Fin 1 → 𝔐.N => τ (κ (w 0)) := hτ.app1 hκ
  obtain ⟨h, hhm, big, hΘ⟩ := thin hσ inj
  obtain ⟨T, T1, T2⟩ := R _ hΘ
  obtain ⟨-, T3⟩ := T2 Set.univ (NLt 𝔐) nat_wo
  obtain ⟨a, ha, ρ, r1, r2⟩ := T3 (κ (h (T + 1))) (κc _).1 ⟨_, ⟨T + 1, (lt_succ_le _ _).mpr (big _), rfl⟩, ts _⟩
  obtain ⟨x, hx, e⟩ := T1 a ha
  have xT : x < T + 1 := hx.trans_le ((succ_le _ _).mpr ((lt_succ_le _ _).mpr (ent_le _ _)))
  -- the least tuple of the type is the constant tuple itself
  obtain ⟨u, κ', e1, e2, e3⟩ := canM_ex l r1.1.1
  obtain rfl := canM_uniq e2 (κc (h x)) ((canM_typ l r1.1.1 e1 e2.1 e3).mp r1.1.2) (e ▸ ts _)
  have eq : ent ρ 0 = g (h x) := by
    have b := e3 0 m0
    rw [κe _ 0 m0] at b
    refine seq_ext b.2.1 b.1 b.2.2.1.symm fun i hi => ?_
    have hi := b.2.2.1.symm ▸ hi
    obtain ⟨k, c⟩ := g0 _ i hi
    rcases (b.2.2.2 i hi).cases with ⟨n, c1, c2⟩ | ⟨_, _, c1, -⟩
    · rw [c1, c2]
    · exact absurd (c.symm.trans c1) ne_pair
  refine r2 0 m0 ?_
  rw [κe _ 0 m0, eq]
  exact gm _ _ (hhm _ _ xT)

/-- **The restriction theorem for a standard number m ≠ 0 of points, for the level with ω·ξ, is WO(ω^ω)**, in every model of RCA₀. -/
theorem resM_iff {m : ℕ} (hm : m ≠ 0) : ResM 𝔐 (m : 𝔐.N) ↔ WO (Pw Set.univ (NLt 𝔐)) (LexL (NLt 𝔐)) := by
  refine ⟨resM_low ?_, fun W => resM_up W m⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Nat.cast_succ]; exact succ_ne_zero _
/-- **With ω·ξ and without named maps: equivalent**, for standard numbers of points not 0. -/
theorem resM_resB {m m' : ℕ} (hm : m ≠ 0) (hm' : m' ≠ 0) : ResM 𝔐 (m : 𝔐.N) ↔ ResB 𝔐 (m' : 𝔐.N) := (resM_iff hm).trans (res_iff hm').symm

end LogicUnity.CrossRepo.WeakBase.Res

import LogicUnity.CrossRepo.RoadWeakBaseRebNum

/-!
# WEAK BASE: BΣ⁰₂ and WO(ω^(ω²)) give the restriction theorem for ξ ↦ β + ξ

* `goodE`: WO(ω^(ω²)) gives good pairs for m-tuples of names over n + 1 copies of ω, for all numbers m and n of the model: a name is n + 1 names below ω^ω, compared part by part.
* **`reb_up`**: BΣ⁰₂ and WO(ω^(ω²)) give `RebB`. Go through the tuples s with type in Θ and keep s if the canonical tuple of no kept r is below that of s. This compares canonical tuples only, so no set that tells the sizes of the gaps is needed, and no IΣ⁰₂.
  By `goodE` only finitely many are kept, and by `cano_low` each s is above the least tuple of the type of a kept r. BΣ⁰₂ gives these least tuples at once.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Reb
open LogicUnity.CrossRepo.WeakBase Res Rea
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Good pairs for m-tuples of names over n copies of ω.** -/
theorem goodE (W : WOq 𝔐) (m n : 𝔐.N) {κ : 𝔐.N → 𝔐.N} (hκ : Fn fun w : Fin 1 → 𝔐.N => κ (w 0)) (h : ∀ i, Pts (E2 𝔐) (L2 𝔐) m (κ i)) (bd : ∀ i c, c < m → ∀ k, k < len (ent (κ i) c) → fst (ent (ent (κ i) c) k) < n) :
    ∃ i j, i < j ∧ Abv (L2 𝔐) m (κ i) (κ j) := by
  obtain ⟨M, hM⟩ : ∃ M, M = pair m n + 1 := ⟨_, rfl⟩
  have bl := blk_sig (𝔐 := 𝔐)
  -- the parts, at the places (c, u)
  obtain ⟨V, hV, Vs⟩ := fn_ch (R := fun i z => IsSeq z ∧ (len z = M ∧ ∀ x, x < M → (fst x < m → Blk (ent (κ i) (fst x)) (snd x) (ent z x)) ∧ (¬ fst x < m → ent z x = 0))) (by rdd [bl.ap3, hκ.app1]) fun i =>
    exists_seq (R := fun x y => (fst x < m → Blk (ent (κ i) (fst x)) (snd x) y) ∧ (¬ fst x < m → y = 0)) (by bdd [bl.app3, Fn0.fst, Fn0.snd, Fn0.ent]) M fun x _ => by
      by_cases c : fst x < m
      · obtain ⟨y, hy⟩ := blk_ex ((h i).2.2 _ c) (snd x); exact ⟨y, fun _ => hy, fun k => absurd c k⟩
      · exact ⟨0, fun k => absurd k c, fun _ => rfl⟩
  obtain ⟨i, j, ij, a⟩ := good_all W M V hV fun i => ⟨(Vs i).1, (Vs i).2.1, fun x hx => by
    obtain ⟨h1, h2⟩ := (Vs i).2.2 x hx
    by_cases c : fst x < m
    · exact (h1 c).pw ((h i).2.2 _ c)
    · rw [h2 c]; exact pw_nil⟩
  refine ⟨i, j, ij, fun c hc q => ?_⟩
  obtain ⟨k, k1, k2⟩ := blk_lt ((h i).2.2 c hc) q
  have un := bd i c hc k k1
  have xM : pair c (fst (ent (ent (κ i) c) k)) < M := hM ▸ (lt_succ_le _ _).mpr (pair_mono hc.le un.le)
  have g (i' : 𝔐.N) := ((Vs i').2.2 _ xM).1 (by rwa [fst_pair])
  simp only [fst_pair, snd_pair] at g
  exact a _ xM (k2 _ _ (g i) (g j))

/-- **BΣ⁰₂ and WO(ω^(ω²)) give the restriction theorem for ξ ↦ β + ξ**, for all well-orders, all β and all numbers of points of the model. -/
theorem reb_up (W : WOq 𝔐) (S2 : BSig2 𝔐) : RebB 𝔐 := by
  intro D L w B hB m Θ hΘ
  have l := w.toLin
  have H := lea_iff.mpr S2 D L w B hB
  have Bd := bsig2_iff.mp S2
  -- the exponents of β
  obtain ⟨b, hb, eb⟩ := sort_ex l (P := fun u => ∃ k, k < len B ∧ ent B k = u) (by bdd [Fn0.len, Fn0.ent]) (by rintro _ ⟨k, hk, rfl⟩; exact hB.2.1 k hk) (B + 1)
  obtain ⟨n, hn⟩ : ∃ n, n = len b := ⟨_, rfl⟩
  rw [← hn] at hb eb
  have eB (k : 𝔐.N) (hk : k < len B) : ∃ t, t < n ∧ ent b t = ent B k := (eb _).mpr ⟨(lt_succ_le _ _).mpr (ent_le _ _), k, hk, rfl⟩
  obtain ⟨g, hg, gs⟩ := cano_fn l hb m
  obtain ⟨τ, hτ, τs⟩ := tauB_ex l hB m
  have tq {s t : 𝔐.N} (hs : Pts D L m s) (h : TypB D L B s t) : t = τ s := typB_uniq l h (τs s hs)
  have hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Pts D L m (v 0) := by
    have hW := (pw_lin l).dom
    unfold Pts; bdd [Fn0.memF hW, Fn0.isSeq, Fn0.len, Fn0.ent]
  have hT : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 ∈ Θ := Fn0.memF hΘ (.var 0)
  let C (s : 𝔐.N) : Prop := Pts D L m s ∧ τ s ∈ Θ
  have hC : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => C (v 0) := by simp only [C]; rdd [hP.app1, hT.ap1, hτ.app1]
  have cC {s : 𝔐.N} (hs : Pts D L m s) (h : TypInB D L B Θ s) : C s := by obtain ⟨t, h1, h2⟩ := h; exact ⟨hs, tq hs h2 ▸ h1⟩
  have Cc {s : 𝔐.N} (h : C s) : TypInB D L B Θ s := ⟨_, h.2, τs s h.1⟩
  have ab2 := abv_sig2 (e2_lin (𝔐 := 𝔐)) m
  have ab := abv_sig2 l m
  have K (s : 𝔐.N) (hs : Pts D L m s) := (gs s hs).pts l hs
  -- finitely many tuples are kept
  obtain ⟨N, hN⟩ : ∃ N, ∀ s, C s → ∃ r, r ≤ N ∧ C r ∧ Abv (L2 𝔐) m (g r) (g s) := by
    by_contra c
    have c (N : 𝔐.N) : ∃ s, C s ∧ ∀ r, r < N + 1 → C r → ¬ Abv (L2 𝔐) m (g r) (g s) := by
      by_contra d
      refine c ⟨N, fun s h => ?_⟩
      by_contra e
      exact d ⟨s, h, fun r h1 h2 h3 => e ⟨r, (lt_succ_le _ _).mp h1, h2, h3⟩⟩
    obtain ⟨a, ha, -⟩ := c 0
    obtain ⟨f, hf, -, fs⟩ := rec_fn (R := fun _ N s => ∀ r, r < N + 1 → C r → ¬ Abv (L2 𝔐) m (g r) (g s)) (by rdd [hC.ap1, ab2.ap2, hg.app1]) hC ha fun _ N _ => c N
    have up (i : 𝔐.N) : f i < f (i + 1) := by
      by_contra q
      exact (fs i).2 _ ((lt_succ_le _ _).mpr (not_lt.mp q)) (fs (i + 1)).1 (abv_refl e2_lin (K _ (fs (i + 1)).1.1).1)
    have mo := mono hf up
    obtain ⟨i, j, ij, h⟩ := goodE W m (n + 1) (κ := fun i => g (f i)) (by rdd [hg.app1, hf.app1]) (fun i => (K _ (fs i).1.1).1) fun i => (K _ (fs i).1.1).2
    obtain ⟨j, rfl⟩ := (zero_or_succ j).resolve_left fun e => not_lt_zero i (e ▸ ij)
    refine (fs j).2 _ ((lt_succ_le _ _).mpr ?_) (fs i).1 h
    rcases (lt_succ _ _).mp ij with q | rfl
    exacts [(mo j i q).le, le_rfl]
  -- the least tuples of their types, all at once
  obtain ⟨z, hz⟩ := Bd (fun r ρ s => C r → (Pts D L m ρ ∧ τ ρ = τ r) ∧ (Pts D L m s → τ s = τ r → Abv L m ρ s)) (by rdd [hC.ap1, hP.ap1, ab.ap2, hτ.app1]) (N + 1) fun r _ => by
    by_cases c : C r
    · obtain ⟨ρ, h1, h2⟩ := leaT_ex l hB H c.1 (τs r c.1)
      exact ⟨ρ, fun s _ => ⟨⟨h1.1, (tq h1.1 h1.2).symm⟩, fun hs e => h2 s hs (e ▸ τs s hs)⟩⟩
    · exact ⟨0, fun _ k => absurd k c⟩
  have low {s : 𝔐.N} (h : C s) : ∃ ρ, ρ ≤ z ∧ C ρ ∧ Abv L m ρ s := by
    obtain ⟨r, r1, r2, r3⟩ := hN s h
    obtain ⟨p, p1, p2, p3⟩ := cano_low l hb hB eB r2.1 h.1 (gs r r2.1) (gs s h.1) r3
    obtain ⟨ρ, k1, k2⟩ := hz r ((lt_succ_le _ _).mpr r1)
    obtain ⟨⟨k3, k4⟩, k5⟩ := k2 p r2
    exact ⟨ρ, k1.le, ⟨k3, k4 ▸ r2.2⟩, abv_tr l k3 p1 h.1 (k5 p1 (tq p1 (p3 _ (τs r r2.1))).symm) p2⟩
  have sub (s : 𝔐.N) (h : C s) : Pts D L m s := h.1
  obtain ⟨bd, hM⟩ := min_sig l hC sub (b := z) fun s h => low h
  -- a minimal tuple is the least one of its type
  have lea {c : 𝔐.N} (h : MinC L m C c) : LeaT D L B m (τ c) c := by
    obtain ⟨ρ, k⟩ := leaT_ex l hB H h.1.1 (τs c h.1.1)
    have := h.2 ρ ⟨k.1.1, tq k.1.1 k.1.2 ▸ h.1.2⟩ (k.2 c h.1.1 (τs c h.1.1))
    exact this ▸ k
  obtain ⟨M, -, eM⟩ := sort_ex (nlt_lin (𝔐 := 𝔐)) hM (fun _ _ => Set.mem_univ _) (z + 1)
  have hf : Fn fun v : Fin 1 → 𝔐.N => τ (ent M (v 0)) := by rdd [hτ.app1]
  obtain ⟨-, T1, T2⟩ := mkS_spec (g := fun a => τ (ent M a)) hf (len M)
  generalize mkS (len M) (fun a => τ (ent M a)) = T at T1 T2
  have ofT {a : 𝔐.N} (ha : a < len T) : ∃ c, MinC L m C c ∧ ent T a = τ c := ⟨_, ((eM _).mp ⟨a, T1 ▸ ha, rfl⟩).2, T2 a (T1 ▸ ha)⟩
  have toT {c : 𝔐.N} (h : MinC L m C c) : ∃ a, a < len T ∧ ent T a = τ c := by
    obtain ⟨a, ha, e⟩ := (eM c).mpr ⟨bd c h, h⟩
    exact ⟨a, T1 ▸ ha, by rw [T2 a ha, e]⟩
  have P3 {s : 𝔐.N} (h : C s) : ∃ c, MinC L m C c ∧ Abv L m c s := min_below l hC sub (b := z) (fun s h => low h) h
  refine ⟨T, fun a ha => ?_, fun ρ => ⟨fun h => ?_, fun ⟨a, ha, h⟩ => ?_⟩, fun s hs ts => ?_⟩
  · obtain ⟨c, h, e⟩ := ofT ha; rw [e]; exact h.1.2
  · obtain ⟨c, c1, c2⟩ := P3 (cC h.1.1 h.1.2)
    obtain rfl := h.2 c c1.1.1 (Cc c1.1) c2
    obtain ⟨a, ha, e⟩ := toT c1
    exact ⟨a, ha, e ▸ lea c1⟩
  · obtain ⟨c, c1, e⟩ := ofT ha
    have kc := lea c1
    rw [e] at h
    obtain rfl := abv_anti l h.1.1 kc.1.1 (h.2 _ kc.1.1 kc.1.2) (kc.2 _ h.1.1 h.1.2)
    exact ⟨⟨h.1.1, Cc c1.1⟩, fun s hs ts le => c1.2 s (cC hs ts) le⟩
  · obtain ⟨c, c1, c2⟩ := P3 (cC hs ts)
    obtain ⟨a, ha, e⟩ := toT c1
    exact ⟨a, ha, c, e ▸ lea c1, c2⟩

end LogicUnity.CrossRepo.WeakBase.Reb

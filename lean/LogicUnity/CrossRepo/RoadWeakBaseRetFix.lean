import LogicUnity.CrossRepo.RoadWeakBaseRetOne

/-!
# WEAK BASE: ξ ↦ β + ξ, β with a standard number of terms, and one number m of points of the model

* `good_fix`: WO(ω^(ω·m)) gives good pairs for m-tuples of names over n copies of ω, n standard.
* `reb_wom`: WO(ω^(ω·m)) gives `RebAt D L B m` for every well-order and every B with a standard number of terms.
* **`retF_iff`**: for each m of the model and standard n, `RebF 𝔐 m n` is WO(ω^(ω·m)). **`retF_all`**: for all m together it is WO(ω^(ω²)).

The list T in `RebAt` depends on the well-order and on β.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ret
open LogicUnity.CrossRepo.WeakBase Res Rea Reb Ref
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Good pairs for m-tuples of names over n copies of ω**, n standard, from WO(ω^(ω·m)). -/
theorem good_fix {m : 𝔐.N} (W : WOm 𝔐 m) (b : ℕ) {n : 𝔐.N} (eb : n = (b : 𝔐.N)) {κ : 𝔐.N → 𝔐.N} (hκ : Fn fun w : Fin 1 → 𝔐.N => κ (w 0)) (h : ∀ i, Pts (E2 𝔐) (L2 𝔐) m (κ i)) (bd : ∀ i c, c < m → ∀ k, k < len (ent (κ i) c) → fst (ent (ent (κ i) c) k) < n) :
    ∃ i j, i < j ∧ Abv (L2 𝔐) m (κ i) (κ j) := by
  have bl := blk_sig (𝔐 := 𝔐)
  have hE := (pw_lin (nlt_lin (𝔐 := 𝔐))).dom
  -- places m·j + c
  have uq {c c' j j' : 𝔐.N} (hc : c < m) (hc' : c' < m) (e : m * j + c = m * j' + c') : j = j' ∧ c = c' := by
    have no {c c' j j' : 𝔐.N} (hc : c < m) (e : m * j + c = m * j' + c') : ¬ j < j' := fun q => by
      obtain ⟨d, rfl⟩ := le_iff_exists_add.mp ((succ_le _ _).mpr q)
      have : m * j + c < m * (j + 1 + d) + c' := by
        rw [mul_add, mul_add, mul_one, add_assoc, add_assoc]
        exact add_lt_add_right (hc.trans_le le_self_add) _
      exact this.ne e
    obtain rfl := le_antisymm (not_lt.mp (no hc' e.symm)) (not_lt.mp (no hc e))
    exact ⟨rfl, add_left_cancel e⟩
  obtain ⟨V, hV, Vs⟩ := fn_ch (R := fun i z => IsSeq z ∧ (len z = m * n ∧ ∀ x, x < m * n → ent z x ∈ Pw Set.univ (NLt 𝔐) ∧ ∀ c, c < m → ∀ j, j < n → x = m * j + c → Rea.Blk (ent (κ i) c) j (ent z x))) (by rdd [bl.ap3, hκ.app1, (Fn0.memF hE (.var 0) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 ∈ Pw Set.univ (NLt 𝔐)).ap1]) fun i =>
    exists_seq (R := fun x y => y ∈ Pw Set.univ (NLt 𝔐) ∧ ∀ c, c < m → ∀ j, j < n → x = m * j + c → Rea.Blk (ent (κ i) c) j y) (by bdd [bl.app3, Fn0.ent, Fn0.memF hE]) (m * n) fun x _ => by
      by_cases e : ∃ c j, c < m ∧ x = m * j + c
      · obtain ⟨c, j, hc, rfl⟩ := e
        obtain ⟨y, hy⟩ := Rea.blk_ex ((h i).2.2 c hc) j
        refine ⟨y, hy.pw ((h i).2.2 c hc), fun c' hc' j' _ e => ?_⟩
        obtain ⟨rfl, rfl⟩ := uq hc hc' e
        exact hy
      · exact ⟨0, pw_nil, fun c hc j _ q => absurd ⟨c, j, hc, q⟩ e⟩
  obtain ⟨i, j, ij, a⟩ := good_wom (eb ▸ wom_mul W b : WOm 𝔐 (m * n)) V hV fun i => ⟨(Vs i).1, (Vs i).2.1, fun x hx => ((Vs i).2.2 x hx).1⟩
  refine ⟨i, j, ij, fun c hc q => ?_⟩
  obtain ⟨k, k1, k2⟩ := Rea.blk_lt ((h i).2.2 c hc) q
  have un := bd i c hc k k1
  have xM : m * fst (ent (ent (κ i) c) k) + c < m * n := by
    obtain ⟨d, hd⟩ := le_iff_exists_add.mp ((succ_le _ _).mpr un)
    rw [hd, mul_add, mul_add, mul_one, add_assoc]
    exact add_lt_add_right (hc.trans_le le_self_add) _
  exact a _ xM (k2 _ _ (((Vs i).2.2 _ xM).2 c hc _ un rfl) (((Vs j).2.2 _ xM).2 c hc _ un rfl))

/-- **WO(ω^(ω·m)) gives the restriction theorem for ξ ↦ β + ξ and m points**, for every well-order and every β with a standard number of terms. The proof is that of `Ref.reb_fix`. -/
theorem reb_wom {m : 𝔐.N} (W : WOm 𝔐 m) (q : ℕ) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) (hq : len B = (q : 𝔐.N)) : RebAt D L B m := by
  intro Θ hΘ
  have l := w.toLin
  have H := Hnd.lea_fix q w hB hq
  -- the exponents of β
  obtain ⟨b, hb, eb⟩ := sort_ex l (P := fun u => ∃ k, k < len B ∧ ent B k = u) (by bdd [Fn0.len, Fn0.ent]) (by rintro _ ⟨k, hk, rfl⟩; exact hB.2.1 k hk) (B + 1)
  obtain ⟨n, hn⟩ : ∃ n, n = len b := ⟨_, rfl⟩
  rw [← hn] at hb eb
  have eB (k : 𝔐.N) (hk : k < len B) : ∃ t, t < n ∧ ent b t = ent B k := (eb _).mpr ⟨(lt_succ_le _ _).mpr (ent_le _ _), k, hk, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ j : ℕ, n = (j : 𝔐.N) := by
    refine std q (hq ▸ ?_)
    obtain ⟨r, -, -, r1⟩ := exists_seq (R := fun t k => k < len B ∧ ent B k = ent b t) (by bdd [Fn0.len, Fn0.ent]) n fun t ht => by
      obtain ⟨k, hk, e⟩ := ((eb _).mp ⟨t, ht, rfl⟩).2; exact ⟨k, hk, e⟩
    exact inj_le (r := r) (fun t ht => (r1 t ht).1) fun t ht t' ht' a => (hb.eq_iff l ht ht').mp (by rw [← (r1 t ht).2, ← (r1 t' ht').2, a])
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
    obtain ⟨i, j, ij, h⟩ := good_fix W (n' + 1) (n := n + 1) (by rw [hn', Nat.cast_succ]) (κ := fun i => g (f i)) (by rdd [hg.app1, hf.app1]) (fun i => (K _ (fs i).1.1).1) fun i => (K _ (fs i).1.1).2
    obtain ⟨j, rfl⟩ := (zero_or_succ j).resolve_left fun e => not_lt_zero i (e ▸ ij)
    refine (fs j).2 _ ((lt_succ_le _ _).mpr ?_) (fs i).1 h
    rcases (lt_succ _ _).mp ij with q | rfl
    exacts [(mo j i q).le, le_rfl]
  -- the least tuples of their types, all at once
  obtain ⟨z, hz⟩ := lea_bd w hB q hq m N
  have low {s : 𝔐.N} (h : C s) : ∃ ρ, ρ ≤ z ∧ C ρ ∧ Abv L m ρ s := by
    obtain ⟨r, r1, r2, r3⟩ := hN s h
    obtain ⟨p, p1, p2, p3⟩ := cano_low l hb hB eB r2.1 h.1 (gs r r2.1) (gs s h.1) r3
    obtain ⟨ρ, k⟩ := leaT_ex l hB H r2.1 (τs r r2.1)
    obtain ⟨_, -, -, S, -⟩ := typ_rel l hB r2.1 k.1.1 (τs r r2.1) k.1.2
    refine ⟨ρ, (hz _ ρ k fun i hi => ?_).le, ⟨k.1.1, tq k.1.1 k.1.2 ▸ r2.2⟩, abv_tr l k.1.1 p1 h.1 (k.2 p p1 (p3 _ (τs r r2.1))) p2⟩
    rw [← (S i hi).2.2.1]
    exact ((len_le _).trans (ent_le _ _)).trans r1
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

/-- **For each m of the model and standard n the restriction theorem for ξ ↦ β + ξ, m points and all β with at most n terms is WO(ω^(ω·m))**, in every model of RCA₀. -/
theorem retF_iff {m : 𝔐.N} (n : ℕ) : RebF 𝔐 m (n : 𝔐.N) ↔ WOm 𝔐 m := by
  refine ⟨fun R => wom_of_low (lowB_reb (R _ _ (nat_wo (𝔐 := 𝔐)) 0 pw_nil (by rw [len_zero]; exact _root_.zero_le))), fun W _ _ w _ hB hn => ?_⟩
  obtain ⟨q, hq⟩ := std n hn; exact reb_wom W q w hB hq
/-- **For all m together it is WO(ω^(ω²)).** -/
theorem retF_all (n : ℕ) : (∀ m, RebF 𝔐 m (n : 𝔐.N)) ↔ WOq 𝔐 := (forall_congr' fun _ => retF_iff n).trans wom_all

end LogicUnity.CrossRepo.WeakBase.Ret

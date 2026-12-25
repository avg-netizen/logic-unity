import LogicUnity.CrossRepo.RoadWeakBaseRefOne
import LogicUnity.CrossRepo.RoadWeakBaseHndNam

/-!
# WEAK BASE: ξ ↦ β + ξ, a standard number m of points and a standard number of terms of β

* `lea_init`: the exponents of a least tuple form in each gap of β a beginning of the gap. `lea_bd`: so for β with a standard number of terms one bound serves for all least tuples with points of bounded length, without BΣ⁰₂.
* `goodF`: WO(ω^ω) gives good pairs for m-tuples of names over n + 1 copies of ω, m and n standard.
* **`reb_fix`**: WO(ω^ω) gives `RebAt D L B m` for every well-order, m standard and `len B` standard.
* **`rebF_iff`**: for standard m ≠ 0 and n, the restriction theorem for ξ ↦ β + ξ, m points and all β with at most n terms is WO(ω^ω).

The list T depends on the well-order and on β.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ref
open LogicUnity.CrossRepo.WeakBase Res Rea Reb
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Least tuples use beginnings of the gaps -/

/-- x is an exponent of a point of ρ. -/
def Ex (m ρ x : 𝔐.N) : Prop := ∃ i, i < m ∧ ∃ k, k < len (ent ρ i) ∧ ent (ent ρ i) k = x
theorem ex_sig (m ρ : 𝔐.N) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ex m ρ (v 0) := by unfold Ex; bdd [Fn0.len, Fn0.ent]

section
variable {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L)
include w hB
/-- **An element of a gap below an exponent of a least tuple in the same gap is an exponent, too.** -/
theorem lea_init {m t ρ : 𝔐.N} (h : LeaT D L B m t ρ) {j u v : 𝔐.N} (hu : u ∈ GapS D L B j) (hv : v ∈ GapS D L B j) (hx : Ex m ρ v) (q : Less L u v) : Ex m ρ u := by
  by_contra nu
  have l := w.toLin
  have hL := l.graph
  obtain ⟨⟨hρ, ty⟩, mn⟩ := h
  have xD {x : 𝔐.N} (h : Ex m ρ x) : x ∈ D := by obtain ⟨i, hi, k, hk, rfl⟩ := h; exact (hρ.2.2 i hi).2.1 k hk
  have bD {x : 𝔐.N} (h : InB B x) : x ∈ D := by obtain ⟨k, hk, rfl⟩ := h; exact hB.2.1 k hk
  obtain ⟨uD, uB, -, u1, u2⟩ := hu
  obtain ⟨vD, vB, -, v1, v2⟩ := hv
  -- the least exponent above u
  obtain ⟨z, ⟨zx, uz⟩, zm⟩ := w.min_val (S := fun x => Ex m ρ x ∧ Less L u x) (by bdd [(ex_sig m ρ).app1, Fn0.less hL]) (g := fun x => x) (.var 0) (fun x h => xD h.1) ⟨hx, q⟩
  have zD := xD zx
  have vz : ¬ Less L v z := zm v ⟨hx, q⟩
  -- u and z have the same position to the other exponents
  have pos {x : 𝔐.N} (h : InB B x ∨ Ex m ρ x) (ne : ¬ x = z) : (Less L x z ↔ Less L x u) ∧ (Less L z x ↔ Less L u x) := by
    have xd : x ∈ D := h.elim bD xD
    have key : Less L u x → Less L z x := fun a => by
      rcases h with ⟨i, hi, rfl⟩ | h
      · rcases lt_or_ge i j with g | g
        · have : Less L v (ent B i) := by
            rcases l.tot _ _ vD xd with p | p | p
            exacts [p, absurd ⟨i, hi, p.symm⟩ vB, absurd p (v1 i g)]
          exact le_lt l zD vD xd vz this
        · exact absurd a (l.asymm xd uD (u2 i hi g))
      · rcases l.tot _ _ zD xd with p | p | p
        exacts [p, absurd p.symm ne, absurd p (zm x ⟨h, a⟩)]
    refine ⟨⟨fun a => ?_, fun a => l.tr _ _ _ xd uD zD a uz⟩, ⟨fun a => l.tr _ _ _ uD zD xd uz a, key⟩⟩
    rcases l.tot _ _ xd uD with p | p | p
    · exact p
    · exact absurd (p ▸ h) (not_or.mpr ⟨uB, nu⟩)
    · exact absurd (key p) (l.asymm xd zD a)
  have zB : ¬ InB B z := by
    rintro ⟨i, hi, rfl⟩
    rcases lt_or_ge i j with g | g
    · refine vz ?_
      rcases l.tot _ _ vD zD with p | p | p
      exacts [p, absurd ⟨i, hi, p.symm⟩ vB, absurd p (v1 i g)]
    · exact l.asymm zD uD (u2 i hi g) uz
  let R (x y : 𝔐.N) : Prop := (InB B x ∨ Ex m ρ x) ∧ ((x = z ∧ y = u) ∨ (¬ x = z ∧ y = x))
  have hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1) := by simp only [R]; bdd [InB.sig, (ex_sig m ρ).app1]
  have ne : ¬ z = u := fun e => l.irr _ uD (e ▸ uz)
  have P : PI L L R := by
    rintro x y x' y' ⟨h, a⟩ ⟨h', a'⟩
    have hu' {x : 𝔐.N} (h : InB B x ∨ Ex m ρ x) : ¬ x = u := fun e => (e ▸ h).elim uB nu
    rcases a with ⟨rfl, rfl⟩ | ⟨a, rfl⟩ <;> rcases a' with ⟨rfl, rfl⟩ | ⟨a', rfl⟩
    · exact ⟨iff_of_false (l.irr _ zD) (l.irr _ uD), iff_of_true rfl rfl⟩
    · exact ⟨(pos h' a').2, iff_of_false (fun e => a' e.symm) fun e => hu' h' e.symm⟩
    · exact ⟨(pos h a).1, iff_of_false a (hu' h)⟩
    · exact ⟨Iff.rfl, Iff.rfl⟩
  have rB : SeqR R B B := ⟨hB.1, hB.1, rfl, fun i hi => ⟨.inl ⟨i, hi, rfl⟩, .inr ⟨fun e => zB ⟨i, hi, e⟩, rfl⟩⟩⟩
  obtain ⟨ρ', r1, r2, r3⟩ := exists_seq (R := fun i y => SeqR R (ent ρ i) y) (by bdd [Fn0.seqR hR, Fn0.ent]) m fun i hi => by
    obtain ⟨y, y1, y2, y3⟩ := exists_seq (R := fun k y => R (ent (ent ρ i) k) y) (by bdd [hR.app2, Fn0.ent]) (len (ent ρ i)) fun k hk => by
      have x : Ex m ρ (ent (ent ρ i) k) := ⟨i, hi, k, hk, rfl⟩
      by_cases e : ent (ent ρ i) k = z
      exacts [⟨u, .inr x, .inl ⟨e, rfl⟩⟩, ⟨_, .inr x, .inr ⟨e, rfl⟩⟩]
    exact ⟨y, (hρ.2.2 i hi).1, y1, y2.symm, y3⟩
  have rd {x y : 𝔐.N} (h : R x y) : y ∈ D := by
    obtain ⟨h, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := h
    exacts [uD, h.elim bD xD]
  have hρ' : Pts D L m ρ' := ⟨r1, r2, fun i hi => PI.pw P (r3 i hi) (hρ.2.2 i hi) fun k hk => rd ((r3 i hi).2.2.2 k ((r3 i hi).2.2.1 ▸ hk))⟩
  -- a smaller tuple
  obtain ⟨i, hi, k₀, hk₀, e₀⟩ := zx
  obtain ⟨k, ⟨hk, ek⟩, mk⟩ := sig_least (P := fun k => k < len (ent ρ i) ∧ ent (ent ρ i) k = z) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) ⟨hk₀, e₀⟩
  obtain ⟨-, -, l1, l2⟩ := r3 i hi
  refine mn ρ' hρ' (typB_ren l hB hR P rB hρ hρ' r3 ty) i hi ⟨k, hk, l1 ▸ hk.le, fun k' hk' => ?_, .inr ⟨l1 ▸ hk, ?_⟩⟩
  · have g := hk'.trans hk
    obtain ⟨-, a | a⟩ := l2 k' g
    exacts [absurd ⟨g, a.1⟩ (mk k' hk'), a.2]
  · obtain ⟨-, a | a⟩ := l2 k hk
    · rw [a.2, ek]; exact uz
    · exact absurd ek a.1

/-- **One bound for all least tuples** with points of length ≤ M, for β with a standard number of terms. -/
theorem lea_bd (n : ℕ) (hn : len B = (n : 𝔐.N)) (m M : 𝔐.N) : ∃ b, ∀ t ρ, LeaT D L B m t ρ → (∀ i, i < m → len (ent ρ i) ≤ M) → ρ < b := by
  have l := w.toLin
  obtain ⟨K, hK⟩ : ∃ K, K = pair m M + 1 := ⟨_, rfl⟩
  -- the first elements of all gaps
  obtain ⟨V, hV⟩ := Hnd.gap_seq n hn (R := fun j t => LeastTup (GapS D L B j) L (len t) t ∧ ∀ k, k ≤ K → (∃ e, Tup (GapS D L B j) L k e) → k ≤ len t) fun j _ => by
    obtain ⟨N, t, h1, h2⟩ := Mif.top_tup (gap_lin l (B := B) j) (w.sub (gap_mem l (B := B) j) fun _ h => h.1).good K
    exact ⟨t, by rw [h1.1.len]; exact ⟨h1, h2⟩⟩
  obtain ⟨c, hc⟩ := cert_ex (V + B + 1) M
  obtain ⟨d, hd⟩ := cert_ex c m
  refine ⟨d, fun t ρ h le => ?_⟩
  have hρ := h.1.1
  refine hd.bd hρ.1 hρ.2.1.le fun i hi => ?_
  have hi := hρ.2.1 ▸ hi
  refine hc.bd (hρ.2.2 i hi).1 (le i hi) fun k hk => (lt_succ_le _ _).mpr ?_
  have xx : Ex m ρ (ent (ent ρ i) k) := ⟨i, hi, k, hk, rfl⟩
  have xD := (hρ.2.2 i hi).2.1 k hk
  generalize ent (ent ρ i) k = x at xx xD
  by_cases nb : InB B x
  · obtain ⟨a, -, rfl⟩ := nb; exact (ent_le _ _).trans le_add_self
  obtain ⟨j, hj, g⟩ := gap_ex l hB xD nb
  have G := gap_lin l (B := B) j
  obtain ⟨h1, h2⟩ := hV j hj
  -- the exponents of ρ in this gap
  obtain ⟨e, e1, e2⟩ := sort_ex G (P := fun x => x ∈ GapS D L B j ∧ Ex m ρ x) (by bdd [mem_gap_sig l B, (ex_sig m ρ).app1]) (fun _ h => h.1) (ρ + 1)
  have eM {x : 𝔐.N} (g : x ∈ GapS D L B j) (h : Ex m ρ x) : ∃ q, q < len e ∧ ent e q = x := (e2 x).mpr ⟨by obtain ⟨i, -, k, -, rfl⟩ := h; exact (lt_succ_le _ _).mpr ((ent_le _ _).trans (ent_le _ _)), g, h⟩
  have eX (q : 𝔐.N) (hq : q < len e) := ((e2 _).mp ⟨q, hq, rfl⟩).2
  have eK : len e ≤ K := by
    obtain ⟨r, -, -, r1⟩ := exists_seq (R := fun q p => p < K ∧ (fst p < m ∧ ent (ent ρ (fst p)) (snd p) = ent e q)) (by bdd [Fn0.ent, Fn0.fst, Fn0.snd]) (len e) fun q hq => by
      obtain ⟨-, i, hi, k, hk, a⟩ := eX q hq
      exact ⟨pair i k, hK ▸ (lt_succ_le _ _).mpr (pair_mono hi.le (hk.le.trans (le i hi))), by rwa [fst_pair], by rwa [fst_pair, snd_pair]⟩
    refine inj_le (r := r) (fun q hq => (r1 q hq).1) fun q hq q' hq' a => (e1.eq_iff G hq hq').mp ?_
    rw [← (r1 q hq).2.2, ← (r1 q' hq').2.2, a]
  have eV : len e ≤ len (ent V j) := h2 _ eK ⟨e, e1⟩
  -- they are its first elements
  have same : ∀ q, q < len e → ent e q = ent (ent V j) q := by
    refine strong1 (R := fun q => q < len e → ent e q = ent (ent V j) q) (by bdd [Fn0.len, Fn0.ent]) fun q ih hq => ?_
    have hq' := hq.trans_le eV
    have a1 := h1.1.dom q hq'
    rcases G.tot _ _ (e1.dom q hq) a1 with a | a | a
    · exact absurd a (Hnd.le_first G h1 e1 eV q hq)
    · exact a
    · exfalso
      obtain ⟨p, hp, b⟩ := eM a1 (lea_init w hB h a1 (e1.dom q hq) (eX q hq).2 a)
      rw [← b] at a
      have pq := (e1.lt_iff G hp hq).mp a
      rw [ih p pq hp] at b
      exact pq.ne ((h1.1.eq_iff G (hp.trans_le eV) hq').mp b)
  obtain ⟨q, hq, rfl⟩ := eM g xx
  rw [same q hq]
  exact ((ent_le _ _).trans (ent_le _ _)).trans le_self_add
end

/-! ### Good pairs -/

/-- Below a standard number there are only standard numbers. -/
theorem std (n : ℕ) {x : 𝔐.N} (h : x ≤ (n : 𝔐.N)) : ∃ j : ℕ, x = (j : 𝔐.N) := by
  induction n with
  | zero => exact ⟨0, le_antisymm h (by rw [Nat.cast_zero]; exact _root_.zero_le)⟩
  | succ n ih =>
    rcases h.eq_or_lt with e | q
    · exact ⟨_, e⟩
    · rw [Nat.cast_succ] at q; exact ih ((lt_succ_le _ _).mp q)

/-- **Good pairs for m-tuples of names over n copies of ω**, m and n standard, from WO(ω^ω). -/
theorem goodF (W : WOo 𝔐) (a b : ℕ) {m n : 𝔐.N} (ea : m = (a : 𝔐.N)) (eb : n = (b : 𝔐.N)) {κ : 𝔐.N → 𝔐.N} (hκ : Fn fun w : Fin 1 → 𝔐.N => κ (w 0)) (h : ∀ i, Pts (E2 𝔐) (L2 𝔐) m (κ i)) (bd : ∀ i c, c < m → ∀ k, k < len (ent (κ i) c) → fst (ent (ent (κ i) c) k) < n) :
    ∃ i j, i < j ∧ Abv (L2 𝔐) m (κ i) (κ j) := by
  obtain ⟨M, hM⟩ : ∃ M, M = pair m n + 1 := ⟨_, rfl⟩
  have eM : M = (((a + b) * (a + b) + a + 1 : ℕ) : 𝔐.N) := by rw [hM, ea, eb]; simp only [pair]; push_cast; rfl
  have bl := blk_sig (𝔐 := 𝔐)
  obtain ⟨V, hV, Vs⟩ := fn_ch (R := fun i z => IsSeq z ∧ (len z = M ∧ ∀ x, x < M → (fst x < m → Rea.Blk (ent (κ i) (fst x)) (snd x) (ent z x)) ∧ (¬ fst x < m → ent z x = 0))) (by rdd [bl.ap3, hκ.app1]) fun i =>
    exists_seq (R := fun x y => (fst x < m → Rea.Blk (ent (κ i) (fst x)) (snd x) y) ∧ (¬ fst x < m → y = 0)) (by bdd [bl.app3, Fn0.fst, Fn0.snd, Fn0.ent]) M fun x _ => by
      by_cases c : fst x < m
      · obtain ⟨y, hy⟩ := Rea.blk_ex ((h i).2.2 _ c) (snd x); exact ⟨y, fun _ => hy, fun k => absurd c k⟩
      · exact ⟨0, fun k => absurd k c, fun _ => rfl⟩
  obtain ⟨i, j, ij, a, -⟩ := Res.prod W _ 0 (κ := V) (v := fun _ => 0) hV (.const 0) fun i x hx => by
    obtain ⟨h1, h2⟩ := (Vs i).2.2 x (eM ▸ hx)
    by_cases c : fst x < m
    · exact (h1 c).pw ((h i).2.2 _ c)
    · rw [h2 c]; exact pw_nil
  rw [← eM] at a
  refine ⟨i, j, ij, fun c hc q => ?_⟩
  obtain ⟨k, k1, k2⟩ := Rea.blk_lt ((h i).2.2 c hc) q
  have un := bd i c hc k k1
  have xM : pair c (fst (ent (ent (κ i) c) k)) < M := hM ▸ (lt_succ_le _ _).mpr (pair_mono hc.le un.le)
  have g (i' : 𝔐.N) := ((Vs i').2.2 _ xM).1 (by rwa [fst_pair])
  simp only [fst_pair, snd_pair] at g
  exact a _ xM (k2 _ _ (g i) (g j))

/-! ### The theorem -/

/-- **WO(ω^ω) gives the restriction theorem for ξ ↦ β + ξ and m points**, for every well-order, if m and the number of terms of β are standard. The proof is that of `reb_up`. -/
theorem reb_fix (W : WOo 𝔐) (p q : ℕ) {m : 𝔐.N} (hm : m = (p : 𝔐.N)) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) (hq : len B = (q : 𝔐.N)) : RebAt D L B m := by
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
    obtain ⟨i, j, ij, h⟩ := goodF W p (n' + 1) hm (n := n + 1) (by rw [hn', Nat.cast_succ]) (κ := fun i => g (f i)) (by rdd [hg.app1, hf.app1]) (fun i => (K _ (fs i).1.1).1) fun i => (K _ (fs i).1.1).2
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

variable (𝔐) in
/-- **The restriction theorem for ξ ↦ β + ξ, m points and all β with at most n terms.** -/
def RebF (m n : 𝔐.N) : Prop := ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → len B ≤ n → RebAt D L B m
/-- **For standard m ≠ 0 and standard n this is WO(ω^ω)**, in every model of RCA₀. -/
theorem rebF_iff {m : ℕ} (hm : m ≠ 0) (n : ℕ) : RebF 𝔐 (m : 𝔐.N) (n : 𝔐.N) ↔ WOo 𝔐 := by
  refine ⟨fun R => woo_of_reb (m := (m : 𝔐.N)) ?_ (R _ _ (nat_wo (𝔐 := 𝔐)) 0 pw_nil (by rw [len_zero]; exact _root_.zero_le)), fun W _ _ w _ hB hn => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Nat.cast_succ]; exact succ_ne_zero _
  · obtain ⟨q, hq⟩ := std n hn; exact reb_fix W m q rfl w hB hq

end LogicUnity.CrossRepo.WeakBase.Ref

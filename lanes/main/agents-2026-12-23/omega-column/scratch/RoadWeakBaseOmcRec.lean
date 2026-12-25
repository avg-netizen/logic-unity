import RoadWeakBaseOmcNam
import LogicUnity.CrossRepo.RoadWeakBaseCltRec

/-!
# WEAK BASE: maps between names that keep all patterns come from increasing maps of the orders

In every model of RCA₀, for two linear orders (D, L), (D′, L′) and a function g of the model. `KeepM`, `KeepB`: g sends each closed tuple to an increasing tuple of names with the same datum.

* **`rec_mul`** (ω·ξ, names over ω + Y and ω + Y′): g keeps all patterns if and only if there is an increasing map σ of the model from Y to Y′ such that g(x) is x with (1, σ u) in place of each exponent (1, u) and the finite exponents unchanged.
* **`rec_add`** (ξ ↦ β + ξ along Y, ξ ↦ β′ + ξ along Y′): g keeps all patterns if and only if there is an increasing map σ of the model from Y to Y′ such that g(x) is x with σ u in place of each exponent u, and β′ is β with σ u in place of u. For β = β′ = 0 this is the level without a map.
* `ext_mul`, `ext_add`: each increasing σ has such a g. `sig_uniq`, `sig_uniqM`: g determines σ. `two_closed`: for ω·ξ the images are closed again.

The proof. For two names x, x′ take a closed tuple that contains both. Its image has the same datum, so both tuples are images of the same canonical tuple (`two_mul`; for β + ξ `two_zero`, since a closed tuple for β is closed for 0). So one relation that respects the orders brings x to g(x) and x′ to g(x′). With x′ = ω^u this shows that the exponents of g(x) are the values of σ u = the exponent of g(ω^u).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Omc
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The statements -/

/-- **g keeps all patterns of the level with ω·ξ**: closed tuples go to increasing tuples with the same datum. -/
def KeepM (D L D' L' : Set 𝔐.N) (g : 𝔐.N → 𝔐.N) : Prop := ∀ y P c, ClosedM D L y → DatM D L P y → IsSeq c → len c = len y → (∀ p, p < len y → ent c p = g (ent y p)) →
  Tup (Pw (FD D') (FL L')) (LexL (FL L')) (len c) c ∧ DatM D' L' P c
/-- **g keeps all patterns of the level with ξ ↦ B + ξ**; in the second world the map is ξ ↦ B' + ξ. -/
def KeepB (D L : Set 𝔐.N) (B : 𝔐.N) (D' L' : Set 𝔐.N) (B' : 𝔐.N) (g : 𝔐.N → 𝔐.N) : Prop := ∀ y P c, ClosedB D L B y → DatB D L B P y → IsSeq c → len c = len y → (∀ p, p < len y → ent c p = g (ent y p)) →
  Tup (Pw D' L') (LexL L') (len c) c ∧ DatB D' L' B' P c
/-- v = σ u, for u in D. -/
def Ap (D : Set 𝔐.N) {F : Set 𝔐.N} (σ : IsFun F) (u v : 𝔐.N) : Prop := u ∈ D ∧ σ.val u = v

theorem ap_sig {D : Set 𝔐.N} (hD : D ∈ 𝔐.sets) {F : Set 𝔐.N} (σ : IsFun F) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Ap D σ (v 0) (v 1) := by
  have := val_fn σ
  unfold Ap; rdd [this.app1, Fn.memF hD]
theorem ap_PI {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') {F : Set 𝔐.N} {σ : IsFun F} (I : Inc D L D' L' σ) : PI L L' (Ap D σ) := by
  rintro u _ v _ ⟨hu, rfl⟩ ⟨hv, rfl⟩
  have a := l'.irr _ (I.dom u hu)
  rcases l.tot _ _ hu hv with q | rfl | q
  · have k := I.lt u hu v hv q
    exact ⟨iff_of_true q k, iff_of_false (fun e => l.irr _ hu (by rwa [← e] at q)) fun e => a (by rwa [← e] at k)⟩
  · exact ⟨iff_of_false (l.irr _ hu) a, iff_of_true rfl rfl⟩
  · have k := I.lt v hv u hu q
    exact ⟨iff_of_false (fun z => l.irr _ hu (l.tr _ _ _ hu hv hu z q)) fun z => a (l'.tr _ _ _ (I.dom u hu) (I.dom v hv) (I.dom u hu) z k),
      iff_of_false (fun e => l.irr _ hu (by rwa [← e] at q)) fun e => a (by rwa [← e] at k)⟩

/-! ### Two tuples with the same datum -/

theorem comp_PI {L L' : Set 𝔐.N} {S S' : 𝔐.N → 𝔐.N → Prop} (P : PI (NLt 𝔐) L S) (P' : PI (NLt 𝔐) L' S') : PI L L' fun u v => ∃ j, S j u ∧ S' j v := by
  rintro u u' v v' ⟨j, a, a'⟩ ⟨k, b, b'⟩
  have h := P _ _ _ _ a b; have h' := P' _ _ _ _ a' b'
  exact ⟨h.1.symm.trans h'.1, h.2.symm.trans h'.2⟩
theorem seq_comp {S S' : 𝔐.N → 𝔐.N → Prop} {k x x' : 𝔐.N} (a : SeqR S k x) (b : SeqR S' k x') : SeqR (fun u v => ∃ j, S j u ∧ S' j v) x x' :=
  ⟨a.2.1, b.2.1, a.2.2.1.symm.trans b.2.2.1, fun i hi => ⟨ent k i, a.2.2.2 i (a.2.2.1 ▸ hi), b.2.2.2 i (a.2.2.1 ▸ hi)⟩⟩
/-- The images of an increasing tuple increase. -/
theorem tup_two {D L D' L' : Set 𝔐.N} {R : 𝔐.N → 𝔐.N → Prop} (P : PI L L' R) {y c : 𝔐.N} (hy : Tup (Pw D L) (LexL L) (len y) y) (hc : IsSeq c) (e : len c = len y) (h : ∀ p, p < len y → SeqR R (ent y p) (ent c p))
    (w : ∀ p, p < len y → ent c p ∈ Pw D' L') : Tup (Pw D' L') (LexL L') (len c) c :=
  ⟨hc, rfl, fun p hp => w p (e ▸ hp), fun i hi j hj => by have hi := e ▸ hi; exact (P.seq _ _ _ _ (h j (hj.trans hi)) (h i hi)).1.mp (hy.inc i hi j hj)⟩

section
variable {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') {y c P : 𝔐.N}
include l l'

/-- **Closed tuples and tuples with the same datum, in two worlds**: one relation between Y and Y′ that respects the orders brings one to the other. -/
theorem two_mul (hy : ClosedM D L y) (d : DatM D L P y) (hc : Tup (Pw (FD D') (FL L')) (LexL (FL L')) (len c) c) (d' : DatM D' L' P c) :
    ∃ R : 𝔐.N → 𝔐.N → Prop, PI L L' R ∧ (∀ u v, R u v → v ∈ D') ∧ ∀ p, p < len y → SeqR (RM R) (ent y p) (ent c p) := by
  have e : len c = len y := (DatM.len d').symm.trans (DatM.len d)
  obtain ⟨a, κ, a1, C, i⟩ := form_ex l hy d
  have hs : Pts (FD D') (FL L') (len y) c := ⟨hc.seq, e, fun p hp => hc.dom p (e.symm ▸ hp)⟩
  obtain ⟨b, κ', b1, k1, k2⟩ := canM_ex l' hs
  obtain ⟨-, t⟩ := img_two l' b1 k1.1 hs k2
  have dκ := (t P).mp d'
  have n : len κ = len y := C.1.1.2.1.trans (DatM.len d)
  have T : Tup (Pw (FD Set.univ) (FL (NLt 𝔐))) (LexL (FL (NLt 𝔐))) (len κ') κ' :=
    tup_two (rm_PI (at_PI l' b1)).symm hc k1.1.1 (k1.1.2.1.trans e.symm) (fun p hp => (k2 p (e ▸ hp)).symm) fun p hp => k1.1.2.2 p (e ▸ hp)
  have K := copM_closed nlt_lin C.2.1 ((datM_iff C.2.2 T).mp dκ)
  obtain ⟨-, rfl⟩ := canP_uniq C (r' := len b) (κ' := κ') ⟨by rw [DatM.len d]; exact k1, K, dκ⟩
  refine ⟨_, comp_PI (at_PI l a1) (at_PI l' b1), ?_, fun p hp => ?_⟩
  · rintro u v ⟨j, -, hj, rfl⟩; exact b1.dom j hj
  · obtain ⟨h1, h2, h3, h4⟩ := seq_comp (i p hp) (k2 p hp)
    refine ⟨h1, h2, h3, fun q hq => ?_⟩
    obtain ⟨j, z, z'⟩ := h4 q hq
    rcases z.cases with ⟨m, r, r'⟩ | ⟨u, v, r, r', s⟩ <;> rcases z'.cases with ⟨m', t, t'⟩ | ⟨u', v', t, t', s'⟩
    · rw [r', t', (pair_inj (r.symm.trans t)).2]; exact rm0 _
    · exact absurd (r.symm.trans t) ne_pair
    · exact absurd (t.symm.trans r) ne_pair
    · rw [r', t']; exact rm1 ⟨u, s, (pair_inj (r.symm.trans t)).2 ▸ s'⟩

/-- **An increasing tuple with the datum of a closed tuple is closed**, also in another world. So `KeepM` need not ask that the image is closed. -/
theorem two_closed (hy : ClosedM D L y) (d : DatM D L P y) (hc : Tup (Pw (FD D') (FL L')) (LexL (FL L')) (len c) c) (d' : DatM D' L' P c) : ClosedM D' L' c := by
  have e : len c = len y := (DatM.len d').symm.trans (DatM.len d)
  obtain ⟨a, κ, a1, C, i⟩ := form_ex l hy d
  have hs : Pts (FD D') (FL L') (len y) c := ⟨hc.seq, e, fun p hp => hc.dom p (e.symm ▸ hp)⟩
  obtain ⟨b, κ', b1, k1, k2⟩ := canM_ex l' hs
  obtain ⟨-, t⟩ := img_two l' b1 k1.1 hs k2
  have dκ := (t P).mp d'
  have n : len κ = len y := C.1.1.2.1.trans (DatM.len d)
  have T : Tup (Pw (FD Set.univ) (FL (NLt 𝔐))) (LexL (FL (NLt 𝔐))) (len κ') κ' :=
    tup_two (rm_PI (at_PI l' b1)).symm hc k1.1.1 (k1.1.2.1.trans e.symm) (fun p hp => (k2 p (e ▸ hp)).symm) fun p hp => k1.1.2.2 p (e ▸ hp)
  have K := copM_closed nlt_lin C.2.1 ((datM_iff C.2.2 T).mp dκ)
  obtain ⟨-, rfl⟩ := canP_uniq C (r' := len b) (κ' := κ') ⟨by rw [DatM.len d]; exact k1, K, dκ⟩
  exact ((cop_iff l' (r := len b) (κ := κ) ⟨by rw [DatM.len d]; exact k1, K, dκ⟩).mpr ⟨b, b1, n.symm ▸ hs, n.symm ▸ k2⟩).1

/-- The same for the level without a map. -/
theorem two_zero (hy : ClosedB D L 0 y) (d : DatB D L 0 P y) (hc : Tup (Pw D' L') (LexL L') (len c) c) (d' : DatB D' L' 0 P c) :
    ∃ R : 𝔐.N → 𝔐.N → Prop, PI L L' R ∧ (∀ u v, R u v → v ∈ D') ∧ ∀ p, p < len y → SeqR R (ent y p) (ent c p) := by
  have ln := nlt_lin (𝔐 := 𝔐)
  have e : len c = len y := (pair_inj (d'.1.symm.trans d.1)).1
  have hy' : Pts D L (len y) y := ⟨hy.tup.seq, rfl, hy.tup.dom⟩
  have hc' : Pts D' L' (len y) c := ⟨hc.seq, e, fun p hp => hc.dom p (e.symm ▸ hp)⟩
  obtain ⟨a, κ, a1, i1, i2⟩ := Res.can_ex l hy'
  obtain ⟨b, κ', b1, k1, k2⟩ := Res.can_ex l' hc'
  have A := (at_PI l a1).symm; have B := (at_PI l' b1).symm
  have n : len κ = len y := i1.1.2.1
  have n' : len κ' = len y := k1.1.2.1
  have K := cls_two l ln A i1.1.1 n (fun p hp => (i2 p hp).symm) i1.1.2.2 hy
  have dκ := (dat_two A n (fun p hp => (i2 p hp).symm) hy.tup.dom i1.1.2.2).mp d
  have dκ' := (dat_two B (n'.trans e.symm) (fun p hp => (k2 p (e ▸ hp)).symm) hc.dom fun p hp => k1.1.2.2 p (e ▸ hp)).mp d'
  have T := tup_two B hc k1.1.1 (n'.trans e.symm) (fun p hp => (k2 p (e ▸ hp)).symm) fun p hp => k1.1.2.2 p (e ▸ hp)
  have K' := copB_closed ln pw_nil K ((dat_iff dκ T).mp dκ')
  have self {κ σ : 𝔐.N} (h : ClosedB Set.univ (NLt 𝔐) 0 κ) (d : DatB Set.univ (NLt 𝔐) 0 P κ) (hσ : IsSeq σ ∧ len σ = len κ ∧ ∀ i, i < len κ → ent σ i = i) : Typ Set.univ (NLt 𝔐) κ (pair P σ) :=
    ⟨κ, ⟨⟨h, fun i hi => ⟨i, hi, rfl⟩⟩, fun _ _ k p hp => k p hp⟩, by rw [fst_pair, snd_pair], by rw [fst_pair]; exact d, by
      rw [snd_pair]; exact ⟨hσ.1, hσ.2.1, fun i hi => by rw [hσ.2.2 i hi]; exact ⟨hi, rfl⟩⟩⟩
  obtain ⟨σ, hσ⟩ := idn_ex (𝔐 := 𝔐) (len y)
  obtain rfl := Res.can_uniq i1 k1 (self K dκ (n.symm ▸ hσ)) (self K' dκ' (n'.symm ▸ hσ))
  refine ⟨_, comp_PI (at_PI l a1) (at_PI l' b1), ?_, fun p hp => seq_comp (i2 p hp) (k2 p hp)⟩
  rintro u v ⟨j, -, hj, rfl⟩; exact b1.dom j hj
end

/-! ### From a map on names to a map of the orders -/

/-- If two names at a time go to their images by relations that respect the orders, there is one increasing map for all names. -/
theorem rec_core {D L D' L' : Set 𝔐.N} {G : Set 𝔐.N} (g : IsFun G) {Q : 𝔐.N → 𝔐.N → Prop}
    (H : ∀ x, x ∈ Pw D L → ∀ x', x' ∈ Pw D L → ∃ R : 𝔐.N → 𝔐.N → Prop, PI L L' R ∧ (∀ u v, R u v → v ∈ D' ∧ Q u v) ∧ SeqR R x (g.val x) ∧ SeqR R x' (g.val x')) :
    ∃ F, ∃ σ : IsFun F, Inc D L D' L' σ ∧ (∀ u, u ∈ D → Q u (σ.val u)) ∧ ∀ x, x ∈ Pw D L → SeqR (Ap D σ) x (g.val x) := by
  have hg := val_fn g
  -- the name ω^u
  have one (u : 𝔐.N) : ∃ s, IsSeq s ∧ (len s = 1 ∧ ent s 0 = u) := by
    obtain ⟨s, s1, s2, s3⟩ := seq_fn (g := fun _ => u) (.const u) 1
    exact ⟨s, s1, s2, s3 0 zero_lt_one'⟩
  obtain ⟨o, ho, os⟩ := fn_ch (R := fun u s : 𝔐.N => IsSeq s ∧ (len s = 1 ∧ ent s 0 = u)) (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent]) one
  have op {u : 𝔐.N} (hu : u ∈ D) : o u ∈ Pw D L := by
    obtain ⟨h1, h2, h3⟩ := os u
    refine ⟨h1, fun i hi => ?_, fun i hi j hj => ?_⟩
    · obtain rfl := lt_one (h2 ▸ hi); rw [h3]; exact hu
    · obtain rfl := lt_one (h2 ▸ hi); exact absurd hj (not_lt_zero j)
  have o0 (u : 𝔐.N) : 0 < len (o u) := by rw [(os u).2.1]; exact zero_lt_one'
  obtain ⟨F, σ, hσ⟩ := fn_fun (g := fun u => ent (g.val (o u)) 0) (by rdd [hg.app1, ho.app1])
  have at0 {R : 𝔐.N → 𝔐.N → Prop} {u : 𝔐.N} (h : SeqR R (o u) (g.val (o u))) : R u (σ.val u) := by
    have := h.2.2.2 0 (o0 u); rw [(os u).2.2] at this; rw [hσ]; exact this
  refine ⟨F, σ, ⟨fun u hu => ?_, fun u hu v hv q => ?_⟩, fun u hu => ?_, fun x hx => ?_⟩
  · obtain ⟨R, -, d, a, -⟩ := H _ (op hu) _ (op hu); exact (d _ _ (at0 a)).1
  · obtain ⟨R, P, -, a, b⟩ := H _ (op hu) _ (op hv); exact (P _ _ _ _ (at0 a) (at0 b)).1.mp q
  · obtain ⟨R, -, d, a, -⟩ := H _ (op hu) _ (op hu); exact (d _ _ (at0 a)).2
  · have h0 := H x hx x hx
    obtain ⟨-, -, -, ⟨a1, a2, a3, -⟩, -⟩ := h0
    refine ⟨a1, a2, a3, fun i hi => ⟨hx.2.1 i hi, ?_⟩⟩
    obtain ⟨R, P, -, a, b⟩ := H x hx _ (op (hx.2.1 i hi))
    exact (P _ _ _ _ (at0 b) (a.2.2.2 i hi)).2.mp rfl

/-- The tuple of two points. -/
theorem two_pt (x x' : 𝔐.N) : ∃ s, len s = 1 + 1 ∧ ent s 0 = x ∧ ent s 1 = x' := by
  obtain ⟨s, -, s2, s3⟩ := snoc (0 : 𝔐.N) 0 x
  obtain ⟨t, -, t2, t3⟩ := snoc s 1 x'
  obtain ⟨r, -, r2, r3⟩ := seq_fn (g := fun i => ent t i) (.ent (.const _) (.var 0)) (1 + 1)
  have z := zero_lt_one' (𝔐 := 𝔐)
  exact ⟨r, r2, by rw [r3 0 (z.trans (lt_succ_self 1)), t3 0 z, s2], by rw [r3 1 (lt_succ_self 1), t2]⟩

section
variable {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L')

/-! ### The map ω·ξ -/

include l l'
/-- **Recovery for ω·ξ, in every model of RCA₀.** g keeps all patterns if and only if g(x) is x with σ applied to the exponents in Y, for an increasing map σ of the model. -/
theorem rec_mul {G : Set 𝔐.N} (g : IsFun G) : KeepM D L D' L' g.val ↔ ∃ F, ∃ σ : IsFun F, Inc D L D' L' σ ∧ ∀ x, x ∈ Pw (FD D) (FL L) → SeqR (RM (Ap D σ)) x (g.val x) := by
  constructor
  · intro K
    obtain ⟨F, σ, I, q, h⟩ := rec_core (D := FD D) (L := FL L) (D' := FD D') (L' := FL L') (Q := RM fun _ v => v ∈ D') g fun x hx x' hx' => by
      obtain ⟨s, s1, s2, s3⟩ := two_pt x x'
      have z := zero_lt_one' (𝔐 := 𝔐)
      have hs : ∀ i, i < len s → ent s i ∈ Pw (FD D) (FL L) := fun i hi => by
        rcases (lt_succ _ _).mp (s1 ▸ hi) with q | rfl
        · rw [lt_one q, s2]; exact hx
        · rw [s3]; exact hx'
      obtain ⟨y, ⟨hy, hh⟩, -⟩ := sup_ex l hs
      obtain ⟨P, d⟩ := datM_ex l hy.1.tup.dom
      have hg := val_fn g
      obtain ⟨c, c1, c2, c3⟩ := exists_mkS (g := fun p => g.val (ent y p)) (by rdd [hg.app1]) (len y)
      obtain ⟨a, b⟩ := K y P c hy d c1 c2 c3
      obtain ⟨R, r1, r2, r3⟩ := two_mul l l' hy d a b
      obtain ⟨p, hp, ep⟩ := hh 0 (s1.symm ▸ z.trans (lt_succ_self 1))
      obtain ⟨p', hp', ep'⟩ := hh 1 (s1.symm ▸ lt_succ_self 1)
      have k := r3 p hp; have k' := r3 p' hp'
      rw [c3 p hp, ep, s2] at k; rw [c3 p' hp', ep', s3] at k'
      refine ⟨RM R, rm_PI r1, fun u v h => ?_, k, k'⟩
      rcases h.cases with ⟨n, rfl, rfl⟩ | ⟨u, v, rfl, rfl, hr⟩
      exacts [⟨fd0 n, rm0 n⟩, ⟨fd1 (r2 _ _ hr), rm1 (r2 _ _ hr)⟩]
    have hσ := val_fn σ
    obtain ⟨E, τ, hτ⟩ := fn_fun (g := fun u => snd (σ.val (pair 1 u))) (by rdd [hσ.app1])
    have s1 {u : 𝔐.N} (hu : u ∈ D) : σ.val (pair 1 u) = pair 1 (τ.val u) ∧ τ.val u ∈ D' := by
      rcases (q _ (fd1 hu)).cases with ⟨n, e, -⟩ | ⟨_, v, -, e, hv⟩
      · exact absurd e.symm ne_pair
      · have : τ.val u = v := by rw [hτ, e, snd_pair]
        rw [this]; exact ⟨e, hv⟩
    refine ⟨E, τ, ⟨fun u hu => (s1 hu).2, fun u hu v hv z => ?_⟩, fun x hx => ?_⟩
    · have := I.lt _ (fd1 hu) _ (fd1 hv) (fl11.mpr z)
      rwa [(s1 hu).1, (s1 hv).1, fl11] at this
    · obtain ⟨a1, a2, a3, a4⟩ := h x hx
      refine ⟨a1, a2, a3, fun i hi => ?_⟩
      obtain ⟨b1, b2⟩ := a4 i hi
      rw [← b2]
      rcases fd_cases b1 with ⟨n, e⟩ | ⟨u, hu, e⟩
      · have := q _ b1
        rw [e] at this ⊢
        rcases this.cases with ⟨m, k, k'⟩ | ⟨_, _, k, -⟩
        · rw [k', ← k]; exact rm0 n
        · exact absurd k ne_pair
      · rw [e, (s1 hu).1]; exact rm1 ⟨hu, rfl⟩
  · rintro ⟨F, σ, I, h⟩ y P c hy d c1 c2 c3
    have Q := ap_PI l l' I
    have a (p : 𝔐.N) (hp : p < len y) : SeqR (RM (Ap D σ)) (ent y p) (ent c p) := by rw [c3 p hp]; exact h _ (hy.1.tup.dom p hp)
    have w (p : 𝔐.N) (hp : p < len y) : ent c p ∈ Pw (FD D') (FL L') := PI.pw (rm_PI Q) (a p hp) (hy.1.tup.dom p hp) fun i hi => by
      rcases ((a p hp).2.2.2 i ((a p hp).2.2.1 ▸ hi)).cases with ⟨n, -, e⟩ | ⟨u, v, -, e, hu, rfl⟩ <;> rw [e]
      exacts [fd0 n, fd1 (I.dom u hu)]
    exact ⟨tup_two (rm_PI Q) hy.1.tup c1 c2 a w, (datM_two Q (ap_sig l.dom σ) c2 a hy.1.tup.dom w).mp d⟩

omit l l' in
/-- **Each increasing σ gives such a function on the names.** -/
theorem ext_mul (hD : D ∈ 𝔐.sets) {F : Set 𝔐.N} (σ : IsFun F) : ∃ G, ∃ g : IsFun G, ∀ x, x ∈ Pw (FD D) (FL L) → SeqR (RM (Ap D σ)) x (g.val x) := by
  have ap := rm_sig (ap_sig hD σ)
  have hF : FD D ∈ 𝔐.sets := set0 (by bdd [Fn0.memF hD, Fn0.snd])
  obtain ⟨g, hg, h⟩ := fn_ch (R := fun x z => (IsSeq x ∧ ∀ i, i < len x → ent x i ∈ FD D) → SeqR (RM (Ap D σ)) x z) (by bdd [Fn0.memF hF, Fn0.seqR ap, Fn0.isSeq, Fn0.len, Fn0.ent]) fun x => by
    by_cases k : IsSeq x ∧ ∀ i, i < len x → ent x i ∈ FD D
    · obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun i v => RM (Ap D σ) (ent x i) v) (by bdd [ap.app2, Fn0.ent]) (len x) fun i hi => by
        rcases fd_cases (k.2 i hi) with ⟨n, e⟩ | ⟨u, hu, e⟩ <;> rw [e]
        exacts [⟨_, rm0 n⟩, ⟨_, rm1 ⟨hu, rfl⟩⟩]
      exact ⟨z, fun _ => ⟨k.1, z1, z2.symm, z3⟩⟩
    · exact ⟨0, fun q => absurd q k⟩
  obtain ⟨G, f, e⟩ := fn_fun hg
  exact ⟨G, f, fun x hx => by rw [e]; exact h x ⟨hx.1, hx.2.1⟩⟩

/-! ### The map ξ ↦ B + ξ -/

omit l l' in
/-- True facts go to true facts, if B goes to B'. -/
theorem fctB_two {R : 𝔐.N → 𝔐.N → Prop} (Q : PI L L' R) {B B' y c f : 𝔐.N} (b : SeqR R B B') (e : len c = len y) (h : ∀ p, p < len y → SeqR R (ent y p) (ent c p)) (w : ∀ p, p < len y → ent c p ∈ Pw D' L') (k : FctB D L B y f) : FctB D' L' B' c f := by
  unfold FctB; rw [e]
  rcases k with ⟨p, hp, k, z⟩ | ⟨p, hp, p', hp', q, hq, q', hq', o, k, z⟩ | ⟨p, hp, q, hq, o, k, z⟩ | ⟨p, hp, q, hq, k, z⟩ | ⟨q, hq, k, z, hz, a⟩
  · exact .inl ⟨p, hp, k, (h p hp).2.2.1 ▸ z⟩
  · exact .inr (.inl ⟨p, hp, p', hp', q, hq, q', hq', o, k, eas_two Q (h p hp) (h p' hp') (h q hq) (h q' hq') (w p' hp') (w q' hq') z⟩)
  · exact .inr (.inr (.inl ⟨p, hp, q, hq, o, k, tig_two Q (h p hp) (h q hq) (w q hq) z⟩))
  · exact .inr (.inr (.inr (.inl ⟨p, hp, q, hq, k, (add_PI Q b (h p hp) (h q hq)).mp z⟩)))
  · obtain ⟨z', -, a', hz'⟩ := add_two Q hz.1 b (h q hq) a (w q hq)
    exact .inr (.inr (.inr (.inr ⟨q, hq, k, z', hz', a'⟩)))

/-- The datum without the map is a part of the datum. -/
theorem dat_zero {B B' y c Q : 𝔐.N} (hy : Tup (Pw D L) (LexL L) (len y) y) (hc : Tup (Pw D' L') (LexL L') (len c) c) (e : len c = len y) (F : ∀ f, FctB D L B y f ↔ FctB D' L' B' c f) (d : DatB D L 0 Q y) : DatB D' L' 0 Q c := by
  refine ⟨by rw [e]; exact d.1, d.2.1, fun f => (d.2.2 f).trans ?_⟩
  have s {D L : Set 𝔐.N} (l : Lin D L) {y p q : 𝔐.N} (hy : Tup (Pw D L) (LexL L) (len y) y) (hp : p < len y) (hq : q < len y) : AddR L 0 (ent y p) (ent y q) ↔ p = q := by
    rw [← hy.eq_iff (pw_lin l) hp hq]
    exact ⟨fun a => add0_eq l (hy.dom p hp).1 (hy.dom q hq).1 a, fun a => a ▸ add0 (hy.dom p hp).1⟩
  unfold FctB; rw [e]
  have lt {p : 𝔐.N} (hp : p < len y) : p < len c := e.symm ▸ hp
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
  · exact exists_congr fun p => and_congr_right fun hp => and_congr_right fun _ => (fct_zero hp).symm.trans ((F _).trans (fct_zero (lt hp)))
  · exact exists_congr fun p => and_congr_right fun hp => exists_congr fun p' => and_congr_right fun hp' => exists_congr fun q => and_congr_right fun hq => exists_congr fun q' => and_congr_right fun hq' =>
      and_congr_right fun a => and_congr_right fun _ => (fct_eas hp hp' hq hq' a.1 a.2).symm.trans ((F _).trans (fct_eas (lt hp) (lt hp') (lt hq) (lt hq') a.1 a.2))
  · exact exists_congr fun p => and_congr_right fun hp => exists_congr fun q => and_congr_right fun hq => and_congr_right fun a => and_congr_right fun _ => (fct_tig hp hq a).symm.trans ((F _).trans (fct_tig (lt hp) (lt hq) a))
  · exact exists_congr fun p => and_congr_right fun hp => exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => (s l hy hp hq).trans (s l' hc (lt hp) (lt hq)).symm
  · exact exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => iff_of_true ⟨_, hy.dom q hq, add0 (hy.dom q hq).1⟩ ⟨_, hc.dom q (lt hq), add0 (hc.dom q (lt hq)).1⟩

/-- **Recovery for ξ ↦ β + ξ, in every model of RCA₀.** g keeps all patterns if and only if g(x) is x with σ applied to the exponents, for an increasing map σ of the model that sends β to β'. -/
theorem rec_add {B B' : 𝔐.N} (hB : B ∈ Pw D L) {G : Set 𝔐.N} (g : IsFun G) :
    KeepB D L B D' L' B' g.val ↔ ∃ F, ∃ σ : IsFun F, Inc D L D' L' σ ∧ (∀ x, x ∈ Pw D L → SeqR (Ap D σ) x (g.val x)) ∧ SeqR (Ap D σ) B B' := by
  constructor
  · intro K
    have hg := val_fn g
    have im {s : 𝔐.N} (hs : ∀ i, i < len s → ent s i ∈ Pw D L) : ∃ y c, (ClosedB D L B y ∧ ∀ i, i < len s → ∃ p, p < len y ∧ ent y p = ent s i) ∧ (∀ p, p < len y → ent c p = g.val (ent y p)) ∧
        len c = len y ∧ Tup (Pw D' L') (LexL L') (len c) c ∧ ∀ f, FctB D L B y f ↔ FctB D' L' B' c f := by
      obtain ⟨y, hy, hh⟩ := closed_sup l hB hs
      obtain ⟨P, d⟩ := datB_ex l hB hy.tup.dom
      obtain ⟨c, c1, c2, c3⟩ := exists_mkS (g := fun p => g.val (ent y p)) (by rdd [hg.app1]) (len y)
      obtain ⟨a, b⟩ := K y P c hy d c1 c2 c3
      exact ⟨y, c, ⟨hy, hh⟩, c3, c2, a, fun f => (d.2.2 f).symm.trans (b.2.2 f)⟩
    obtain ⟨F, σ, I, -, h⟩ := rec_core (D' := D') (L' := L') (Q := fun _ _ => True) g fun x hx x' hx' => by
      obtain ⟨s, s1, s2, s3⟩ := two_pt x x'
      have z := zero_lt_one' (𝔐 := 𝔐)
      obtain ⟨y, c, ⟨hy, hh⟩, c3, c2, a, b⟩ := im (s := s) fun i hi => by
        rcases (lt_succ _ _).mp (s1 ▸ hi) with q | rfl
        · rw [lt_one q, s2]; exact hx
        · rw [s3]; exact hx'
      have y0 : ClosedB D L 0 y := ⟨hy.tup, hy.zero, hy.stop, fun z hz q hq e => ⟨q, hq, (add0_eq l hz.1 (hy.tup.dom q hq).1 e).symm⟩⟩
      obtain ⟨Q, d⟩ := datB_ex l pw_nil hy.tup.dom
      obtain ⟨R, r1, r2, r3⟩ := two_zero l l' y0 d a (dat_zero l l' hy.tup a c2 b d)
      obtain ⟨p, hp, ep⟩ := hh 0 (s1.symm ▸ z.trans (lt_succ_self 1))
      obtain ⟨p', hp', ep'⟩ := hh 1 (s1.symm ▸ lt_succ_self 1)
      have k := r3 p hp; have k' := r3 p' hp'
      rw [c3 p hp, ep, s2] at k; rw [c3 p' hp', ep', s3] at k'
      exact ⟨R, r1, fun u v h => ⟨r2 _ _ h, trivial⟩, k, k'⟩
    refine ⟨F, σ, I, h, ?_⟩
    -- the fact β + 0 = β
    obtain ⟨s, s1, s2, s3⟩ := two_pt B B
    obtain ⟨y, c, ⟨hy, hh⟩, c3, c2, a, b⟩ := im (s := s) fun i hi => by
      rcases (lt_succ _ _).mp (s1 ▸ hi) with q | rfl
      · rw [lt_one q, s2]; exact hB
      · rw [s3]; exact hB
    obtain ⟨p, hp, ep⟩ := hh 0 (s1.symm ▸ zero_lt_one'.trans (lt_succ_self 1))
    obtain ⟨q, hq, eq⟩ := hy.zero
    have k := (fct_map (c2.symm ▸ hq) (c2.symm ▸ hp)).mp ((b _).mp ((fct_map hq hp).mpr (by rw [ep, s2]; exact (add_nil eq).mpr rfl)))
    have z := (fct_zero (c2.symm ▸ hq)).mp ((b _).mp ((fct_zero hq).mpr eq))
    have := (add_nil z).mp k
    rw [c3 p hp, ep, s2] at this
    exact this ▸ h B hB
  · rintro ⟨F, σ, I, h, b⟩ y P c hy d c1 c2 c3
    have Q := ap_PI l l' I
    have a (p : 𝔐.N) (hp : p < len y) : SeqR (Ap D σ) (ent y p) (ent c p) := by rw [c3 p hp]; exact h _ (hy.tup.dom p hp)
    have w (p : 𝔐.N) (hp : p < len y) : ent c p ∈ Pw D' L' := PI.pw Q (a p hp) (hy.tup.dom p hp) fun i hi => by
      obtain ⟨hu, e⟩ := (a p hp).2.2.2 i ((a p hp).2.2.1 ▸ hi); rw [← e]; exact I.dom _ hu
    refine ⟨tup_two Q hy.tup c1 c2 a w, by rw [c2]; exact d.1, d.2.1, fun f => (d.2.2 f).trans ⟨fctB_two Q b c2 a w, fctB_two Q.symm b.symm c2.symm (fun p hp => (a p (c2 ▸ hp)).symm) fun p hp => hy.tup.dom p (c2 ▸ hp)⟩⟩

omit l l' in
theorem ext_add (hD : D ∈ 𝔐.sets) {F : Set 𝔐.N} (σ : IsFun F) : ∃ G, ∃ g : IsFun G, ∀ x, x ∈ Pw D L → SeqR (Ap D σ) x (g.val x) := by
  have ap := ap_sig hD σ
  obtain ⟨g, hg, h⟩ := fn_ch (R := fun x z => (IsSeq x ∧ ∀ i, i < len x → ent x i ∈ D) → SeqR (Ap D σ) x z) (by bdd [Fn0.memF hD, Fn0.seqR ap, Fn0.isSeq, Fn0.len, Fn0.ent]) fun x => by
    by_cases k : IsSeq x ∧ ∀ i, i < len x → ent x i ∈ D
    · obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun i v => Ap D σ (ent x i) v) (by bdd [ap.app2, Fn0.ent]) (len x) fun i hi => ⟨_, k.2 i hi, rfl⟩
      exact ⟨z, fun _ => ⟨k.1, z1, z2.symm, z3⟩⟩
    · exact ⟨0, fun q => absurd q k⟩
  obtain ⟨G, f, e⟩ := fn_fun hg
  exact ⟨G, f, fun x hx => by rw [e]; exact h x ⟨hx.1, hx.2.1⟩⟩
end

/-! ### g determines σ -/

/-- A name with one exponent. -/
theorem one_nm {D : Set 𝔐.N} (L : Set 𝔐.N) {u : 𝔐.N} (hu : u ∈ D) : ∃ s, s ∈ Pw D L ∧ 0 < len s ∧ ent s 0 = u := by
  obtain ⟨s, s1, s2, s3⟩ := seq_fn (g := fun _ => u) (.const u) 1
  refine ⟨s, ⟨s1, fun i hi => ?_, fun i hi j hj => ?_⟩, s2.symm ▸ zero_lt_one', s3 0 zero_lt_one'⟩
  · rw [s3 i (s2 ▸ hi)]; exact hu
  · obtain rfl := lt_one (s2 ▸ hi); exact absurd hj (not_lt_zero j)
/-- **σ is determined by g**, for ξ ↦ β + ξ and without a map, -/
theorem sig_uniq {D L F F' : Set 𝔐.N} {σ : IsFun F} {σ' : IsFun F'} {f : 𝔐.N → 𝔐.N} (h : ∀ x, x ∈ Pw D L → SeqR (Ap D σ) x (f x)) (h' : ∀ x, x ∈ Pw D L → SeqR (Ap D σ') x (f x)) {u : 𝔐.N} (hu : u ∈ D) : σ.val u = σ'.val u := by
  obtain ⟨s, s1, s2, s3⟩ := one_nm L hu
  have a := ((h s s1).2.2.2 0 s2).2; have b := ((h' s s1).2.2.2 0 s2).2
  rw [s3] at a b; exact a.trans b.symm
/-- **and for ω·ξ.** -/
theorem sig_uniqM {D L F F' : Set 𝔐.N} {σ : IsFun F} {σ' : IsFun F'} {f : 𝔐.N → 𝔐.N} (h : ∀ x, x ∈ Pw (FD D) (FL L) → SeqR (RM (Ap D σ)) x (f x)) (h' : ∀ x, x ∈ Pw (FD D) (FL L) → SeqR (RM (Ap D σ')) x (f x)) {u : 𝔐.N} (hu : u ∈ D) :
    σ.val u = σ'.val u := by
  obtain ⟨s, s1, s2, s3⟩ := one_nm (FL L) (fd1 hu)
  have a := (h s s1).2.2.2 0 s2; have b := (h' s s1).2.2.2 0 s2
  rw [s3] at a b
  rcases a.cases with ⟨n, e, -⟩ | ⟨w, v, e, e1, -, e2⟩ <;> rcases b.cases with ⟨n', k, -⟩ | ⟨w', v', k, k1, -, k2⟩
  · exact absurd e.symm ne_pair
  · exact absurd e.symm ne_pair
  · exact absurd k.symm ne_pair
  · rw [(pair_inj e).2, e2, (pair_inj (e1.symm.trans k1)).2, ← k2, ← (pair_inj k).2, (pair_inj e).2]

end LogicUnity.CrossRepo.WeakBase.Omc
#print axioms LogicUnity.CrossRepo.WeakBase.Omc.rec_mul
#print axioms LogicUnity.CrossRepo.WeakBase.Omc.rec_add

-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadFreeExtReal; 358 of 393 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadFreeExtRefl

/-! # RoadFreeExtReal

11 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadFree:
`cof_full`, `free_up_old`, `Sub`, `Real`, `Legal`, `legal_of_real`.
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

universe u

variable {A : Type u} [LinearOrder A]

/-! ## A template with cofinal copies has a closed one -/

theorem cof_full {K : Str A} (hK : Laws K) {P : Tm A} {c : A} (hPc : ∀ x, P.Par x → x < c)
    (hco : Cof K P c) : ∃ (y : Fin P.n → A) (F : Finset A), (∀ x ∈ F, x ∈ K.E ∧ x < c) ∧
      Clo K (tmpl K y P.tg F) ∧ Cof K (tmpl K y P.tg F) c ∧
      ∀ {C : Type u} [LinearOrder C] (S : Str C) (φ : A → C) (w : Fin P.n → C),
        Rea S (tmpl K y P.tg F) φ w → Rea S P φ w := by
  classical
  obtain ⟨F, hF⟩ := par_finite P
  have hFc : ∀ x ∈ F, x ∈ K.E ∧ x < c := by
    intro x hx
    obtain ⟨g, hg, -⟩ := hco ∅ (by simp [Bel])
    exact ⟨par_mem hK hg ((hF x).1 hx), hPc x ((hF x).1 hx)⟩
  -- finitely many full templates
  let 𝓡 : Set (Finset (Fin P.n × List (A ⊕ₗ Fin P.n)) × Finset (Fin P.n × Fin P.n) ×
      Finset (A × Fin P.n)) := range fun y : Fin P.n → A =>
        ((tmpl K y P.tg F).P1, (tmpl K y P.tg F).P2, (tmpl K y P.tg F).Px)
  have hfin : 𝓡.Finite := by
    let 𝓕 : Finset (Finset (Fin P.n × List (A ⊕ₗ Fin P.n)) × Finset (Fin P.n × Fin P.n) ×
      Finset (A × Fin P.n)) := (Finset.univ ×ˢ (P.tg ∪ Finset.univ.image fun j =>
        [ir j])).powerset ×ˢ (Finset.univ.powerset ×ˢ (F ×ˢ Finset.univ).powerset)
    refine 𝓕.finite_toSet.subset ?_
    rintro _ ⟨y, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_powerset.2 ?_,
      Finset.mem_product.2 ⟨Finset.mem_powerset.2 ?_, Finset.mem_powerset.2 ?_⟩⟩)
    · exact Finset.filter_subset _ _
    · exact Finset.filter_subset _ _
    · exact Finset.filter_subset _ _
  by_contra hcon
  push Not at hcon
  -- a bad bound for each
  have hbad : ∀ y : Fin P.n → A, Rea K P id y → (∀ i, y i < c) → (∀ i, ∀ x ∈ F, x < y i) →
      ∃ H, Bel K c H ∧ ∀ g, ¬ Cop K (tmpl K y P.tg F) c H g := by
    intro y hy hyc hyF
    have h1 : Clo K (tmpl K y P.tg F) :=
      tmpl_clo hK hy.mono hy.mem (fun x hx i => hyF i x hx) fun x hx => (hFc x hx).1
    by_contra h2
    push Not at h2
    obtain ⟨C, _, S, φ, w, h3, h4⟩ := hcon y F hFc h1 h2
    exact h4 (rea_of_tmpl hy (fun i t h => mem_tg.2 ⟨i, h⟩) (fun x hx => (hF x).2 hx) h3)
  choose! B hB1 hB2 using hbad
  let good : Set (Fin P.n → A) := {y | Rea K P id y ∧ (∀ i, y i < c) ∧ ∀ i, ∀ x ∈ F, x < y i}
  let sg : (Fin P.n → A) → Finset (Fin P.n × List (A ⊕ₗ Fin P.n)) × Finset (Fin P.n × Fin P.n) ×
      Finset (A × Fin P.n) := fun y : Fin P.n → A =>
        ((tmpl K y P.tg F).P1, (tmpl K y P.tg F).P2, (tmpl K y P.tg F).Px)
  have hfin' : (sg '' good).Finite := hfin.subset (by rintro _ ⟨y, -, rfl⟩; exact ⟨y, rfl⟩)
  obtain ⟨Y, hY1, hY2⟩ : ∃ Y : Finset (Fin P.n → A), (∀ y ∈ Y, y ∈ good) ∧
      ∀ y ∈ good, ∃ y' ∈ Y, sg y' = sg y := by
    obtain ⟨Y, h1, h2⟩ := Finset.subset_set_image_iff.1
      (show (↑hfin'.toFinset : Set _) ⊆ sg '' good by rw [hfin'.coe_toFinset])
    refine ⟨Y, fun y hy => h1 hy, fun y hy => ?_⟩
    have h3 : sg y ∈ Y.image sg := h2 ▸ hfin'.mem_toFinset.2 ⟨y, hy, rfl⟩
    exact Finset.mem_image.1 h3
  obtain ⟨g, hg1, hg2⟩ := hco (F ∪ Y.biUnion B) (by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hFc x hx
    · obtain ⟨y, hy, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨h1, h2, h3⟩ := hY1 y hy
      exact hB1 y h1 h2 h3 x hx)
  have hgg : g ∈ good := ⟨hg1, fun i => (hg2 i).1,
    fun i x hx => (hg2 i).2 x (Finset.mem_union_left _ hx)⟩
  obtain ⟨y, hy, hyg⟩ := hY2 g hgg
  obtain ⟨h1, h2, h3⟩ := hY1 y hy
  have heq : tmpl K y P.tg F = tmpl K g P.tg F := by
    have e1 := congrArg Prod.fst hyg
    have e2 := congrArg Prod.fst (congrArg Prod.snd hyg)
    have e3 := congrArg Prod.snd (congrArg Prod.snd hyg)
    exact (show ∀ {n : ℕ} {a a' : Finset (Fin n × List (A ⊕ₗ Fin n))}
      {b b' : Finset (Fin n × Fin n)} {c c' : Finset (A × Fin n)}, a = a' → b = b' → c = c' →
        (⟨n, a, b, c⟩ : Tm A) = ⟨n, a', b', c'⟩ by rintro _ _ _ _ _ _ _ rfl rfl rfl; rfl) e1 e2 e3
  refine hB2 y h1 h2 h3 g ⟨?_, fun i => ⟨(hg2 i).1, fun h hh => (hg2 i).2 h
    (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, hh⟩))⟩⟩
  have h5 : Rea K (tmpl K g P.tg F) id g := tmpl_rea hg1.mono hg1.mem
  have h6 : ∀ R : Tm A, R = tmpl K g P.tg F → ∀ h : R.n = P.n, Rea K R id fun i => g (Fin.cast h i) := by
    rintro _ rfl h; exact h5
  exact h6 _ heq rfl

section

variable {N : Str A} {Q : Tm A} {e : ℕ → Tri A}

/-- a point of the free extension, read in N -/
def dn (c : A) (z : A ⊕ₗ ℚ) : A := Sum.elim id (fun _ => c) (ofLex z)

@[simp] theorem dn_io (c x : A) : dn c (io x) = x := rfl

/-- realizations inside N are the same in N and in the extension -/
theorem rea_io {K : Str (A ⊕ₗ ℚ)} (hI : FInv N K) {B : Type*} [LinearOrder B] {P : Tm B}
    {φ : B → A} {g : Fin P.n → A} :
    Rea K P (fun x => io (φ x)) (fun i => io (g i)) ↔ Rea N P φ g := by
  have h1 : ∀ t : List (B ⊕ₗ Fin P.n),
      t.map (ev (fun x => io (φ x)) fun i => io (g i)) = (t.map (ev φ g)).map io := fun t =>
    (map_ev (fun _ _ => rfl) fun _ => rfl).symm
  constructor
  · intro h
    exact ⟨fun i j hij => io_lt.1 (h.mono hij), fun i => hI.eo.1 (h.mem i),
      fun i t ht => hI.a1.1 (by rw [← h1]; exact h.r1 i t ht), fun i j hij => hI.a2.1 (h.r2 i j hij),
      fun x i hx => hI.a2.1 (h.rx x i hx)⟩
  · intro h
    exact ⟨fun i j hij => io_lt.2 (h.mono hij), fun i => hI.eo.2 (h.mem i),
      fun i t ht => by rw [h1]; exact hI.a1.2 (h.r1 i t ht), fun i j hij => hI.a2.2 (h.r2 i j hij),
      fun x i hx => hI.a2.2 (h.rx x i hx)⟩

/-- **upward reflection from a point of N to a new point** -/
theorem free_up_old (hN : Gd N) (hQ : Sta N Q) (he : Fair N e) {c : A} {b : ℚ}
    (hcb : (free N Q e).R2 (io c) (iq b)) : Up (free N Q e) (io c) (iq b) := by
  classical
  have hI := free_inv (e := e) hN hQ
  have hc : c ∈ N.G := hI.ng (hI.laws.sub hcb)
  intro P hPc hco H hH
  have hio : ∀ x, x < io c → io (dn c x) = x := by
    intro x hx
    rcases io_or_iq x with ⟨y, rfl⟩ | ⟨q, rfl⟩
    · rfl
    · exact absurd hx (not_lt.2 (io_lt_iq _ _).le)
  have hpar : ∀ x, P.Par x → io (dn c x) = x := fun x hx => hio x (hPc x hx)
  let P0 : Tm A := P.map (dn c)
  have hP0 : ∀ x, P0.Par x → x < c := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := map_par.1 hx
    exact io_lt.1 ((hpar z hz).symm ▸ hPc z hz)
  have hco0 : Cof N P0 c := by
    intro H' hH'
    obtain ⟨g, hg1, hg2⟩ := hco (H'.image io) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨hI.eo.2 (hH' y hy).1, io_lt.2 (hH' y hy).2⟩)
    have h1 : g = fun i => io (dn c (g i)) := funext fun i => (hio _ (hg2 i).1).symm
    refine ⟨fun i => dn c (g i), rea_map.2 ?_, fun i => ⟨?_, fun h hh => ?_⟩⟩
    · refine (rea_io hI (P := P) (φ := dn c) (g := fun i => dn c (g i))).1 ?_
      rw [← h1]
      exact rea_congr (fun x hx => (hpar x hx).symm) hg1
    · have := (hg2 i).1
      rw [h1] at this
      exact io_lt.1 this
    · have := (hg2 i).2 _ (Finset.mem_image_of_mem _ hh)
      rw [h1] at this
      exact io_lt.1 this
  obtain ⟨y, F, hF, h1, h2, h3⟩ := cof_full hN.laws hP0 hco0
  obtain ⟨m, hm⟩ := stage_of (e := e) hN hQ (H ∪ {iq b}) (by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (hH x hx).1
    · rw [Finset.mem_singleton.1 hx]; exact (hI.laws.s2 hcb).2.1)
  have hbE : ∀ n ≥ m, iq b ∈ (run N Q e n).K.E := fun n hn => hm n hn _ (by simp)
  obtain ⟨n, hn, hen⟩ := he (b, ⟨(tmpl N y P0.tg F).map io, ∅⟩) (by
    intro x hx
    obtain ⟨z, hz, h4⟩ := map_par.1 hx
    rw [io_inj.1 h4]
    exact (hF z (tmpl_par hz)).1) m
  have hmv : Move N (run N Q e n) b ((tmpl N y P0.tg F).map io) ∅ :=
    Move.v c b _ hc ((free_r2 hN hQ (hbE n hn)).1 hcb) h1 (fun x hx => (hF x (tmpl_par hx)).2) h2
  obtain ⟨w, h4, h5, h6, -⟩ := free_ins hN hQ hen hmv
  have h7 := h3 (free N Q e) io (fun i => iq (w i))
    ((rea_map (P := tmpl N y P0.tg F) (f := io) (φ := id)).1 h4)
  refine ⟨fun i => iq (w i), ?_, fun i => ⟨iq_lt.2 (h5 i), fun h hh =>
    h6 h (hm n hn h (Finset.mem_union_left _ hh)) (hH h hh).2 i⟩⟩
  have h8 : Rea (free N Q e) P (io ∘ dn c) (fun i => iq (w i)) :=
    (rea_map (f := dn c) (φ := io)).1 h7
  exact rea_congr hpar h8

/-! ## N is an initial part of S -/

/-- N ⊂* S: an initial segment with the same relations and good points, in which the points that
are not good have no relations to points outside -/
structure Sub (N S : Str A) : Prop where
  sub : ∀ x ∈ N.E, x ∈ S.E
  ini : ∀ x ∈ S.E, ∀ y ∈ N.E, x < y → x ∈ N.E
  r1 : ∀ {x l}, x ∈ N.E → Pt N.E l → (S.R1 x l ↔ N.R1 x l)
  r2 : ∀ {x y}, x ∈ N.E → y ∈ N.E → (S.R2 x y ↔ N.R2 x y)
  g : ∀ {x}, x ∈ N.E → (x ∈ S.G ↔ x ∈ N.G)
  out : ∀ {x l}, x ∈ N.E → x ∉ N.G → S.R1 x l → Pt N.E l

/-- Q is realized in S by points above all of N -/
def Real (N S : Str A) (Q : Tm A) (g : Fin Q.n → A) : Prop :=
  Rea S Q id g ∧ ∀ i, ∀ x ∈ N.E, x < g i

/-- Q is realized in S with a point of S between N and the copy (or N is empty) -/
def RealGap (N S : Str A) (Q : Tm A) (g : Fin Q.n → A) : Prop :=
  Rea S Q id g ∧ ((∀ x, x ∉ N.E) ∨ ∃ p ∈ S.E, p ∉ N.E ∧ ∀ i, p < g i)

/-- **Q is legal over N**: the laws hold at the start, the free extension is well-founded, and
relation 2 from N to new points reflects downwards. (The rest of reflection is a theorem.) -/
structure Legal (N : Str A) (Q : Tm A) (e : ℕ → Tri A) : Prop where
  sta : Sta N Q
  wf : (free N Q e).E.WellFoundedOn (· < ·)
  ref : ∀ {c u}, (free N Q e).R2 (io c) (iq u) → Ref2 (free N Q e) (io c) (iq u)

theorem Real.sta {S : Str A} (hS : Laws S)
    (hg1 : ∀ {c l}, c ∈ S.G → Pt S.E l → [c] < l → S.R1 c l) (hNS : Sub N S)
    (hN : Gd N) (hC : Clo N Q) {g : Fin Q.n → A}
    (hg : Rea S Q id g) (habove : ∀ i, ∀ x ∈ N.E, x < g i) : Sta N Q := by
  refine ⟨hC, ?_, ?_⟩
  · intro x i hx
    have hxE := hC.par x (Or.inl ⟨i, hx⟩)
    by_contra hG
    have h1 := (hNS.out hxE hG (hS.sub (hg.rx x i hx))).1 (g i) (by simp)
    exact lt_irrefl _ (habove i _ h1)
  · intro x i y hx hy hxy
    have hxE := hC.par x (Or.inl ⟨i, hx⟩)
    have hyE := hN.gE y hy
    refine (hNS.r2 hxE hyE).1 (hS.mix (hg.rx x i hx) (hg1 ((hNS.g hyE).2 hy)
      (pt_single.2 (hg.mem i)) (single_lt_single.2 (habove i y hyE))) hxy)

/-- **Lemma 1.** If Q is realized over N, with a gap, in a well-founded S in which relations with
targets in an initial segment D reflect, and the copy uses only targets in D, then Q is legal
over N. -/
theorem legal_of_real [Nonempty A] {S : Str A} {D : Set (List A)} (hN : Gd N) (hNS : Sub N S) (hS : Laws S)
    (hg1 : ∀ {c l}, c ∈ S.G → Pt S.E l → [c] < l → S.R1 c l)
    (hwf : S.E.WellFoundedOn (· < ·)) (hD : IsLowerSet D)
    (hr1 : ∀ {a b}, a ∉ N.E → b ∈ D → S.R1 a b → Ref1 S a b)
    (hr2 : ∀ {a b}, [b] ∈ D → S.R2 a b → Refl2 S a b)
    (hC : Clo N Q) {g : Fin Q.n → A} (hg : RealGap N S Q g) (hD1 : ∀ i, [g i] ∈ D)
    (hD2 : ∀ i t, (i, t) ∈ Q.P1 → t.map (ev id g) ∈ D) : Legal N Q e ∧
      ∃ f, Cov (free N Q e) S f ∧ (∀ x ∈ N.E, f (io x) = x) ∧ ∀ i, f (w0 i) = g i := by
  classical
  obtain ⟨hg, hgap⟩ := hg
  obtain ⟨H₀, hH1, hH2, hH3⟩ : ∃ H₀ : Finset A, (∀ h ∈ H₀, h ∈ S.E) ∧
      (∀ y ∈ S.E, (∀ h ∈ H₀, h < y) → ∀ x ∈ N.E, x < y) ∧ ∀ i, ∀ h ∈ H₀, h < g i := by
    rcases hgap with h | ⟨p, hp, hpN, hpg⟩
    · exact ⟨∅, by simp, fun y _ _ x hx => absurd hx (h x), by simp⟩
    · refine ⟨{p}, by simpa using hp, ?_, by simpa using hpg⟩
      intro y hy hpy x hx
      have h1 := hpy p (by simp)
      by_contra h2
      rcases (not_lt.1 h2).eq_or_lt with h3 | h3
      · exact hpN (hNS.ini p hp x hx (h3 ▸ h1))
      · exact hpN (hNS.ini p hp x hx (h1.trans h3))
  have habove : ∀ i, ∀ x ∈ N.E, x < g i := fun i => hH2 (g i) (hg.mem i) (hH3 i)
  have hQ := Real.sta hS hg1 hNS hN hC hg habove
  have hT : Tgt N S H₀ D := by
    refine ⟨hS, hD, hNS.sub, hNS.ini, ?_, ?_, hH1, hH2, hr1, hr2⟩
    · intro x l h
      have := hN.laws.s1 h
      exact (hNS.r1 this.1 this.2.1).2 h
    · intro x y h
      have := hN.laws.s2 h
      exact (hNS.r2 this.1 this.2.1).2 h
  -- the covering of the start
  let f : A ⊕ₗ ℚ → A := fun z => Sum.elim id
    (fun q => if h : ∃ i : Fin Q.n, ((i : ℕ) : ℚ) = q then g h.choose else Classical.arbitrary A)
    (ofLex z)
  have hf1 : ∀ x, f (io x) = x := fun _ => rfl
  have hf2 : ∀ i, f (w0 i) = g i := by
    intro i
    have h : ∃ j : Fin Q.n, ((j : ℕ) : ℚ) = ((i : ℕ) : ℚ) := ⟨i, rfl⟩
    change (if h : ∃ j : Fin Q.n, ((j : ℕ) : ℚ) = ((i : ℕ) : ℚ) then g h.choose else _) = _
    rw [dif_pos h]
    congr 1
    exact Fin.ext (by exact_mod_cast h.choose_spec)
  have hmono : ∀ x ∈ (st0 N Q).E, ∀ y ∈ (st0 N Q).E, x < y → f x < f y := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨i, rfl⟩) _ (⟨y, hy, rfl⟩ | ⟨j, rfl⟩) h
    · exact io_lt.1 h
    · rw [hf1, hf2]; exact habove j x hx
    · exact absurd h (not_lt.2 (io_lt_w0 i y).le)
    · rw [hf2, hf2]; exact hg.mono (w0_mono.lt_iff_lt.1 h)
  have hmem : ∀ x ∈ (st0 N Q).E, f x ∈ S.E := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨i, rfl⟩)
    · exact hNS.sub x hx
    · rw [hf2]; exact hg.mem i
  have hrun : (run N Q e 0).K = st0 N Q := rfl
  have hst := st0_laws hN hQ
  have htm : ∀ i t, (i, t) ∈ Q.P1 → ∀ l, Pt (st0 N Q).E l → l ≤ t.map (ev io w0) →
      l.map f ≤ t.map (ev id g) := by
    intro i t ht l hl hlt
    have h1 : (t.map (ev io (w0 (A := A)))).map f = t.map (ev id g) :=
      map_ev (fun x _ => hf1 x) hf2
    rw [← h1]
    refine map_le_on hmono hl.1 ?_ hlt
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    induction z using Lex.rec with | _ z =>
    rcases z with x | j
    · exact Or.inl ⟨x, hC.par x (Or.inr ⟨i, t, ht, hz⟩), rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  have hcv : Cv N S H₀ D (run N Q e 0) f := by
    refine ⟨⟨hmono, hmem, ?_, ?_⟩, fun x _ => hf1 x, ?_, ?_, ?_⟩
    · rintro x l h
      obtain ⟨hxE, hlE, hxl⟩ := hst.s1 h
      have hl' : Pt S.E (l.map f) := hlE.map hmono hmem
      have hxl' : [f x] < l.map f := map_lt_on (l := [x]) hmono (by simpa using hxE) hlE.1 hxl
      obtain ⟨-, -, ⟨x', rfl, h1 | ⟨l', rfl, h1⟩⟩ | ⟨i, t, rfl, h1, h2⟩⟩ := h
      · exact hg1 ((hNS.g (hN.gE _ h1)).2 h1) hl' hxl'
      · have : (l'.map io).map f = l' := by rw [List.map_map]; exact List.map_id _
        rw [this]
        exact hT.r1 h1
      · rw [hf2] at hxl' ⊢
        exact hS.btw (hg.r1 i t h1) hl' hxl' (htm i t h1 l hlE h2)
    · rintro x y (⟨x', y', rfl, rfl, h⟩ | ⟨x', i, rfl, rfl, x'', h1, h2⟩ | ⟨i, j, rfl, rfl, h⟩)
      · exact hT.r2 h
      · rw [hf2, hf1]
        rcases h1 with rfl | h1
        · exact hg.rx _ _ h2
        · exact hS.tr2 (hT.r2 h1) (hg.rx _ _ h2)
      · rw [hf2, hf2]; exact hg.r2 i j h
    · intro q hq h hh
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
      exact (hf2 i).symm ▸ hH3 i h hh
    · intro q hq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
      exact (hf2 i).symm ▸ hD1 i
    · rintro q l ⟨h1, -, ⟨x', h, -⟩ | ⟨i, t, -, h2, h3⟩⟩
      · exact absurd h.symm io_ne_iq
      · exact hD (htm i t h2 l h1 h3) (hD2 i t h2)
  obtain ⟨f', h1, h2, h3⟩ := free_cov hN hT hQ 0 hcv
  have hI := free_inv (e := e) hN hQ
  have hid : ∀ x ∈ N.E, f' (io x) = x := (h2 0).id
  refine ⟨⟨hQ, ?_, ?_⟩, f', h1, hid, fun i => (h3 _ (Or.inr ⟨i, rfl⟩)).trans (hf2 i)⟩
  · -- well-founded, by the covering
    rw [Set.wellFoundedOn_iff] at hwf ⊢
    refine Subrelation.wf ?_ (InvImage.wf f' hwf)
    rintro x y ⟨h4, h5, h6⟩
    exact ⟨h1.mono x h5 y h6 h4, h1.mem x h5, h1.mem y h6⟩
  · -- reflection from N, by the covering
    intro c u hcu P hPc k hk hku H hH
    have hc : c ∈ N.E := hI.eo.1 (hI.laws.s2 hcu).1
    obtain ⟨n, hn⟩ := hcu
    have huZ : u ∈ (run N Q e n).Z :=
      (run_ok hN hQ e n).inv.eq.1 ((run_ok hN hQ e n).inv.laws.s2 hn).2.1
    have hS2 := h1.r2 ⟨n, hn⟩
    rw [hid c hc] at hS2
    have huE := (hI.laws.s2 ⟨n, hn⟩).2.1
    have hkN : ∀ x, P.Par x → io (f' x) = x := by
      intro x hx
      rcases io_or_iq x with ⟨y, rfl⟩ | ⟨q, rfl⟩
      · rw [hid y (hI.eo.1 (par_mem hI.laws hk hx))]
      · exact absurd (hPc _ hx) (not_lt.2 (io_lt_iq _ _).le)
    have hsmall : ∀ x ∈ (free N Q e).E, x < io c → io (f' x) = x ∧ f' x ∈ N.E := by
      intro x hx hxc
      rcases io_or_iq x with ⟨y, rfl⟩ | ⟨q, rfl⟩
      · rw [hid y (hI.eo.1 hx)]; exact ⟨rfl, hI.eo.1 hx⟩
      · exact absurd hxc (not_lt.2 (io_lt_iq _ _).le)
    obtain ⟨g', ⟨h4, h5⟩, h6⟩ := (hr2 ((h2 n).tz u huZ) hS2).1 (P.map f') (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := map_par.1 hy
        have := hPc x hx
        rw [← hkN x hx] at this
        exact io_lt.1 this)
      (fun i => f' (k i)) (rea_map.2 (rea_cov h1 hk)) (by
        intro i
        refine ⟨?_, h1.mono _ (hk.mem i) _ huE (hku i).2⟩
        rcases (hku i).1.eq_or_lt with h7 | h7
        · rw [← h7, hid c hc]
        · have := h1.mono _ (hI.eo.2 hc) _ (hk.mem i) h7
          rw [hid c hc] at this
          exact this.le)
      (H.image f') (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨h7, h8⟩ := hsmall x (hH x hx).1 (hH x hx).2
        refine ⟨hNS.sub _ h8, ?_⟩
        have := (hH x hx).2
        rw [← h7] at this
        exact io_lt.1 this)
    have hg'N : ∀ i, g' i ∈ N.E := fun i => hNS.ini _ (h4.mem i) c hc (h5 i).1
    have h7 : Rea S P f' g' := (rea_map (φ := id) (f := f')).1 h4
    have hparN : ∀ x, P.Par x → f' x ∈ N.E := fun x hx =>
      (hsmall x (par_mem hI.laws hk hx) (hPc x hx)).2
    have h8 : Rea N P f' g' := by
      refine ⟨h7.mono, hg'N, fun i t ht => ?_, fun i j hij => (hNS.r2 (hg'N i) (hg'N j)).1 (h7.r2 i j hij),
        fun x i hx => (hNS.r2 (hparN x (Or.inl ⟨i, hx⟩)) (hg'N i)).1 (h7.rx x i hx)⟩
      have h9 := h7.r1 i t ht
      refine (hNS.r1 (hg'N i) ⟨?_, (hS.s1 h9).2.1.2⟩).1 h9
      intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      induction z using Lex.rec with | _ z =>
      rcases z with x | j
      · exact hparN x (Or.inr ⟨i, t, ht, hz⟩)
      · exact hg'N j
    refine ⟨fun i => io (g' i), ⟨rea_congr (φ := fun x => io (f' x)) hkN ((rea_io hI).2 h8),
      fun i => ⟨io_lt.2 (h5 i).1, fun h hh => ?_⟩⟩, fun i hi => ?_⟩
    · rw [← (hsmall h (hH h hh).1 (hH h hh).2).1]
      exact io_lt.2 ((h5 i).2 _ (Finset.mem_image_of_mem _ hh))
    · have h9 := h6 i (h1.r1 hi)
      exact (hI.a1 (l := [c])).2 ((hNS.r1 (hg'N i) (pt_single.2 hc)).1 h9)

end

end LogicUnity.CrossRepo.RoadFree

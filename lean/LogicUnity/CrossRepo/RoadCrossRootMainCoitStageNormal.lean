import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageDen

/-!
# The image of the measure is a normal measure

M_I is the iterate of (L_δ[V], ∈, V) along I, and it is well-founded. `big_pt`: an element p of M_I has the predicate iff it is a subset of the image of κ and,
in the iterate along I with one more index l, the point κ_l is an element of the image of p. So the axioms of a measure can be read off at the point κ_l.

`norI`: **V' is a normal measure on κ' for the sets and functions in L_δ'[V']** (`NormalAt`), where κ', V', δ' are the images of κ, V, δ.
`stage`: the main theorem, without notation for the images.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- Bounded formulas are absolute between a level and the universe. -/
theorem lev_sat (V : Set ZFSet.{u}) (a : Ordinal.{u}) {n : ℕ} (φ : Fm n) (x : Fin n → Lev V a) :
    φ.Sat (levZ V a) x ↔ φ.Sat (ZV V) fun i => (x i).1 := by
  induction φ with
  | bot => exact Iff.rfl
  | mem i j => exact Iff.rfl
  | eq i j => exact Subtype.ext_iff
  | big i => exact Iff.rfl
  | imp φ ψ h h' => exact imp_congr (h x) (h' x)
  | all j φ h =>
    have sn (y : Lev V a) : (fun i => ((Fin.snoc x y : Fin _ → Lev V a) i).1) = Fin.snoc (fun i => (x i).1) y.1 := by
      funext k; refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    constructor
    · intro k y hy
      have := (h _).mp (k ⟨y, lev_transitive (V := V) a _ (x j).2 _ hy⟩ hy)
      exact Eq.mp (congrArg (φ.Sat (ZV V)) (sn _)) this
    · intro k y hy
      exact (h _).mpr (Eq.mpr (congrArg (φ.Sat (ZV V)) (sn y)) (k y.1 hy))

theorem lev_vl {V : Set ZFSet.{u}} {a : Ordinal.{u}} (f x y : Lev V a) : (levZ V a).Vl f x y ↔ ZFSet.pair x.1 y.1 ∈ f.1 := by
  obtain ⟨φ, e⟩ : Bd.{u+1} 3 fun S x => S.Vl (x 0) (x 1) (x 2) := bd_vl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩
  exact (e (levZ V a) ![f, x, y]).trans ((lev_sat V a φ _).trans ((e (ZV V) fun i => (![f, x, y] i).1).symm.trans vlZ))

namespace Stg

section Normal
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I]

/-- I with one more index at the end. -/
abbrev Suc : Type u := I ⊕ₗ PUnit.{u+1}
/-- The inclusion. -/
def sinl (i : I) : Suc I := toLex (.inl i)
/-- The last index. -/
def slast : Suc I := toLex (.inr PUnit.unit)

theorem sinl_mono : StrictMono (sinl I) := fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h
theorem sinl_lt (i : I) : sinl I i < slast I := Sum.Lex.inl_lt_inr _ _
theorem suc_cov (j : Suc I) : j = slast I ∨ ∃ i, sinl I i = j := by
  rcases h : ofLex j with i | ⟨⟩
  · exact .inr ⟨i, by rw [sinl, ← h]; rfl⟩
  · exact .inl (by rw [slast, ← h]; rfl)

/-- The map to the next iterate, and the new point. -/
abbrev nx : SIter hE H I → SIter hE H (Suc I) := SIter.map hE H (sinl_mono I)
noncomputable abbrev np : SIter hE H (Suc I) := SIter.pt hE H (slast I)

variable [WellFoundedLT (OI hE H I)] {I}

/-- M_I is extensional. -/
theorem s_ext {p q : SIter hE H I} (h : ∀ x, SIter.mem hE H I x p ↔ SIter.mem hE H I x q) : p = q := by
  let i := col hE H I
  refine i.e.injective (Subtype.ext (ZFSet.ext fun z => ?_))
  have t := lev_transitive (V := VI hE H I) (typeLT (OI hE H I))
  have key (p q : SIter hE H I) (h : ∀ x, SIter.mem hE H I x p → SIter.mem hE H I x q) (hz : z ∈ (i.e p).1) : z ∈ (i.e q).1 := by
    obtain ⟨x, hx⟩ := i.e.surjective ⟨z, t _ (i.e p).2 _ hz⟩
    have e : (i.e x).1 = z := congrArg Subtype.val hx
    rw [← e] at hz ⊢
    exact (i.mem x q).mp (h x ((i.mem x p).mpr hz))
  exact ⟨key p q fun x => (h x).mp, key q p fun x => (h x).mpr⟩

omit [WellFoundedLT (OI hE H I)] in
/-- Elements with the predicate are subsets of κ. -/
theorem big_sub {p : SIter hE H I} (h : SIter.big hE H I p) {x : SIter hE H I} (hx : SIter.mem hE H I x p) : SIter.mem hE H I x (SIter.kap hE H I) := by
  obtain ⟨F, rfl⟩ := exists_cl hE H p
  obtain ⟨G, rfl⟩ := exists_cl hE H x
  have h : Lg hE H I {s | F.1 s ∈ V} := h
  have hx : Lg hE H I {s | G.1 s ∈ F.1 s} := hx
  change Lg hE H I {s | G.1 s ∈ (place c).toZFSet}
  exact AE.mono (AE.inter h hx) fun s hs => H.sub _ hs.1 hs.2

/-- **The predicate, read off at the new point.** -/
theorem big_pt (p : SIter hE H I) : SIter.big hE H I p ↔
    (∀ x, SIter.mem hE H I x p → SIter.mem hE H I x (SIter.kap hE H I)) ∧ SIter.mem hE H (Suc I) (np hE H I) (nx hE H I p) := by
  have k := last_bd hE H (sinl_mono I) (sinl_lt I) (n := 1) (Q := fun S x => S.E (x 1) (x 0)) (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩) ![p]
  constructor
  · intro h
    exact ⟨fun x hx => big_sub hE H h hx, k.mpr ⟨p, fun x => ⟨fun hx => ⟨big_sub hE H h hx, hx⟩, fun hx => hx.2⟩, h⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, hu'⟩ := k.mp h2
    have : u = p := s_ext hE H fun x => (hu x).trans ⟨fun hx => hx.2, fun hx => ⟨h1 x hx, hx⟩⟩
    exact this ▸ hu'

/-- **A formula at the new point gives an element of V'.** -/
theorem pt_set {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin (n+1) → S.M) → Prop} (hQ : Bd (n+1) Q) (p : Fin n → SIter hE H I)
    (h : Q (siterS hE H (Suc I)) (Fin.snoc (fun i => nx hE H I (p i)) (np hE H I) : Fin (n+1) → SIter hE H (Suc I))) :
    ∃ y ∈ VI hE H I, ∀ z, z ∈ y ↔ ∃ x : SIter hE H I, ((col hE H I).e x).1 = z ∧ z ∈ (place (cI hE H I)).toZFSet ∧
      Q (siterS hE H I) (Fin.snoc p x : Fin (n+1) → SIter hE H I) := by
  let i := col hE H I
  obtain ⟨u, hu, hu'⟩ := (last_bd hE H (sinl_mono I) (sinl_lt I) hQ p).mp h
  have kk (x) : SIter.mem hE H I x (SIter.kap hE H I) ↔ (i.e x).1 ∈ (place (cI hE H I)).toZFSet :=
    (i.mem x _).trans (iff_of_eq (congrArg (fun y : (levS (OI hE H I) (VI hE H I)).M => (i.e x).1 ∈ y.1) (col_kap hE H I)))
  refine ⟨(i.e u).1, (i.big u).mp hu', fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := i.e.surjective ⟨z, lev_transitive (V := VI hE H I) _ _ (i.e u).2 _ hz⟩
    have e : (i.e x).1 = z := congrArg Subtype.val hx
    rw [← e] at hz ⊢
    obtain ⟨h1, h2⟩ := (hu x).mp ((i.mem x u).mpr hz)
    exact ⟨x, rfl, (kk x).mp h1, h2⟩
  · rintro ⟨x, rfl, h1, h2⟩
    exact (i.mem x u).mp ((hu x).mpr ⟨(kk x).mpr h1, h2⟩)

variable (I) in
/-- **V' is a normal measure on κ' for the sets and functions in L_δ'[V'].** -/
theorem norI : NormalAt (VI hE H I) (place (cI hE H I)) (typeLT (OI hE H I)) := by
  let i := col hE H I
  have t := lev_transitive (V := VI hE H I) (typeLT (OI hE H I))
  have kk (x) : SIter.mem hE H I x (SIter.kap hE H I) ↔ (i.e x).1 ∈ (place (cI hE H I)).toZFSet :=
    (i.mem x _).trans (iff_of_eq (congrArg (fun y : (levS (OI hE H I) (VI hE H I)).M => (i.e x).1 ∈ y.1) (col_kap hE H I)))
  have on {x : ZFSet.{u}} (hx : x ∈ Lev (VI hE H I) (typeLT (OI hE H I))) : ∃ p, (i.e p).1 = x :=
    (i.e.surjective ⟨x, hx⟩).imp fun p h => congrArg Subtype.val h
  have ptb {p : SIter hE H I} (h : (i.e p).1 ∈ VI hE H I) : SIter.mem hE H (Suc I) (np hE H I) (nx hE H I p) := ((big_pt hE H p).mp ((i.big p).mpr h)).2
  have sub := stV_sub (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2 I
  -- ordinals below κ'
  have od {a : Ordinal.{u}} (ha : a < place (cI hE H I)) : ∃ q, (i.e q).1 = a.toZFSet ∧ SIter.mem hE H I q (SIter.kap hE H I) := by
    obtain ⟨q, rfl⟩ := place_onto (ha.trans (typein_lt_type _ _))
    have e := col_ord hE H I q
    exact ⟨_, e, (kk _).mpr (by change ((col hE H I).e _).1 ∈ _; rw [e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)⟩
  have m01 : Bd.{u+1} 2 fun S x => S.E (x 1) (x 0) := Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩
  refine ⟨sub, fun h => ?_, fun x hx y hy vx vy => ?_, fun x hx xk => ?_, fun a ha => ?_, fun f hf _ hr => ?_⟩
  · have h0 : (∅ : ZFSet.{u}) ∈ Lev (VI hE H I) (typeLT (OI hE H I)) := by
      have := (ord_mem (V := VI hE H I) (typeLT (OI hE H I)) 0).mpr (pos_type (cI hE H I))
      rwa [Ordinal.toZFSet_zero] at this
    obtain ⟨p, hp⟩ := on h0
    obtain ⟨y, hy, ky⟩ := pt_set hE H m01 ![p] (ptb (hp ▸ h))
    have pe (x) : ¬ SIter.mem hE H I x p := fun hx => by
      have h : (i.e x).1 ∈ (i.e p).1 := (i.mem x p).mp hx
      rw [hp] at h; exact ZFSet.notMem_empty _ h
    have : ∀ z, SIter.mem hE H (Suc I) z (nx hE H I p) → False :=
      (map_bd hE H (sinl_mono I) (Q := fun S x => ∀ z, S.E z (x 0) → False) (Bd.all ⟨0, fun _ _ => rfl⟩ .false) ![p]).mpr fun z hz => pe z hz
    exact this _ (ptb (hp ▸ h))
  · obtain ⟨p, rfl⟩ := on hx
    obtain ⟨q, rfl⟩ := on hy
    obtain ⟨w, hw, kw⟩ := pt_set hE H (n := 2) (Q := fun S x => S.E (x 2) (x 0) ∧ S.E (x 2) (x 1))
      (Bd.and (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩) (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)) ![p, q] ⟨ptb vx, ptb vy⟩
    have : (i.e p).1 ∩ (i.e q).1 = w := by
      ext z
      rw [ZFSet.mem_inter, kw]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨x, rfl⟩ := on (t _ (i.e p).2 _ h1)
        exact ⟨x, rfl, sub _ vx h1, (i.mem x p).mpr h1, (i.mem x q).mpr h2⟩
      · rintro ⟨x, rfl, -, h1, h2⟩; exact ⟨(i.mem x p).mp h1, (i.mem x q).mp h2⟩
    rwa [this]
  · obtain ⟨p, rfl⟩ := on hx
    by_cases h : SIter.mem hE H (Suc I) (np hE H I) (nx hE H I p)
    · exact .inl ((i.big p).mp ((big_pt hE H p).mpr ⟨fun x hx => (kk x).mpr (xk ((i.mem x p).mp hx)), h⟩))
    · obtain ⟨w, hw, kw⟩ := pt_set hE H (Q := fun S x => ¬ S.E (x 1) (x 0)) m01.not ![p] h
      refine .inr ?_
      have : (place (cI hE H I)).toZFSet \ (i.e p).1 = w := by
        ext z
        rw [ZFSet.mem_sdiff, kw]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨x, rfl⟩ := on (t _ (lev_kap (ampI hE H I)) _ h1)
          exact ⟨x, rfl, h1, fun h => h2 ((i.mem x p).mp h)⟩
        · rintro ⟨x, rfl, h1, h2⟩; exact ⟨h1, fun h => h2 ((i.mem x p).mpr h)⟩
      rwa [this]
  · obtain ⟨q, eq, hq⟩ := od ha
    have := (seed_elements hE H (sinl_mono I) (sinl_lt I) (suc_cov I) _).mpr ⟨q, hq, rfl⟩
    obtain ⟨w, hw, kw⟩ := pt_set hE H (Q := fun S x => S.E (x 0) (x 1)) (Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩) ![q] this
    have : ZFSet.sep (fun x => a.toZFSet ∈ x) (place (cI hE H I)).toZFSet = w := by
      ext z
      rw [ZFSet.mem_sep, kw, ← eq]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨x, rfl⟩ := on (t _ (lev_kap (ampI hE H I)) _ h1)
        exact ⟨x, rfl, h1, (i.mem q x).mpr h2⟩
      · rintro ⟨x, rfl, h1, h2⟩; exact ⟨h1, (i.mem q x).mp h2⟩
    rwa [this]
  · obtain ⟨f, rfl⟩ := on hf
    have ivl (g x y) : (siterS hE H I).Vl g x y ↔ ZFSet.pair (i.e x).1 (i.e y).1 ∈ (i.e g).1 := i.vl.trans (lev_vl _ _ _)
    -- the set of the arguments where f is regressive, as an element of M_I
    have hrL : regr (place (cI hE H I)) (i.e f).1 ∈ Lev (VI hE H I) (typeLT (OI hE H I)) := by
      obtain ⟨g, hg, kg⟩ := sfun_sep (n := 0) (c := cI hE H I) (ampI hE H I) (k := 1) (F := fun _ _ => (i.e f).1) (fun _ => sfun_const₀ (ampI hE H I) (i.e f).2)
        (B := fun _ => (place (cI hE H I)).toZFSet) (sfun_const₀ (ampI hE H I) (lev_kap (ampI hE H I))) (R := fun S x => ∃ y, S.E y (x 1) ∧ S.Vl (x 0) (x 1) y)
        (Bd.ex ⟨1, fun _ _ => rfl⟩ (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩))
      have : regr (place (cI hE H I)) (i.e f).1 = g Fin.elim0 := by
        ext z
        rw [regr, ZFSet.mem_sep, kg]
        exact and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => vlZ.symm
      rw [this]; exact hg.into _
    obtain ⟨r, er⟩ := on hrL
    have hr' := ptb (er.symm ▸ hr)
    have h1 : ∀ x, SIter.mem hE H I x r → ∃ y, SIter.mem hE H I y x ∧ (siterS hE H I).Vl f x y := by
      intro x hx
      have := (i.mem x r).mp hx
      change (i.e x).1 ∈ (i.e r).1 at this
      rw [er, regr, ZFSet.mem_sep] at this
      obtain ⟨-, y, hy, hp⟩ := this
      obtain ⟨y, rfl⟩ := on (t _ (i.e x).2 _ hy)
      exact ⟨y, (i.mem y x).mpr hy, (ivl _ _ _).mpr hp⟩
    have hQ : Bd.{u+1} 2 fun S x => ∀ z, S.E z (x 0) → ∃ y, S.E y z ∧ S.Vl (x 1) z y :=
      Bd.all ⟨0, fun _ _ => rfl⟩ (Bd.ex ⟨2, fun _ _ => rfl⟩ (bd_vl ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩))
    obtain ⟨y, hy, hv⟩ := (map_bd hE H (sinl_mono I) hQ ![r, f]).mpr h1 (np hE H I) hr'
    obtain ⟨q, hq, rfl⟩ := (seed_elements hE H (sinl_mono I) (sinl_lt I) (suc_cov I) y).mp hy
    obtain ⟨w, hw, kw⟩ := pt_set hE H (n := 2) (Q := fun S x => S.Vl (x 0) (x 2) (x 1)) (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩) ![f, q] hv
    obtain ⟨a, ha, ea⟩ := Ordinal.mem_toZFSet_iff.mp ((kk q).mp hq)
    refine ⟨a, ha, ?_⟩
    have : fiber (place (cI hE H I)) (i.e f).1 a = w := by
      ext z
      rw [fiber, ZFSet.mem_sep, kw, ea]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨x, rfl⟩ := on (t _ (lev_kap (ampI hE H I)) _ h1)
        exact ⟨x, rfl, h1, (ivl f x q).mpr h2⟩
      · rintro ⟨x, rfl, h1, h2⟩; exact ⟨h1, (ivl f x q).mp h2⟩
    rwa [this]

end Normal
end Stg

/-- An order along which the iterate is well-founded is a well-order: the points increase. -/
theorem wf_index {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {I : Type u} [LinearOrder I] (wf : WellFounded (SIter.mem hE H I)) : WellFoundedLT I :=
  ⟨Subrelation.wf (fun {_ _} h => pt_lt hE H h) (InvImage.wf (SIter.pt hE H) wf)⟩

/-- **Theorem.** δ is ample, V is a normal measure on κ < δ for the sets and functions in L_δ[V], I is a linear order, and the iterate M_I of (L_δ[V], ∈, V) along I
is well-founded. Then M_I is isomorphic to (L_δ'[V'], ∈, V') for an ample δ' ≥ δ and a normal measure V' on some κ' < δ' for the sets and functions in
L_δ'[V']. The image of κ in M_I goes to κ'. (δ' is the order type of B, and κ' the place of c'.) -/
theorem stage {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    (I : Type u) [LinearOrder I] (wf : WellFounded (SIter.mem hE H I)) :
    ∃ (B : Type u) (_ : LinearOrder B) (_ : WellFoundedLT B) (c' : B) (V' : Set ZFSet.{u}) (hE' : Ample (typeLT B)), typeLT A ≤ typeLT B ∧
      NormalAt V' (place c') (typeLT B) ∧ ∃ i : Str.Iso (siterS hE H I) (levS B V'), i.e (SIter.kap hE H I) = kapL c' V' hE' := by
  have := wf_ord hE H I wf
  have : WellFoundedLT I := wf_index hE H wf
  exact ⟨Stg.OI hE H I, inferInstance, inferInstance, Stg.cI hE H I, Stg.VI hE H I, Stg.ampI hE H I, inner_long _ _ I, Stg.norI hE H I,
    Stg.col hE H I, Stg.col_kap hE H I⟩

end LogicUnity.CrossRepo.MainCoitPart

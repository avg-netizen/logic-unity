import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepUlt

/-!
# The successor step: M_{I+1} is the ultrapower of M_I by V_I

J is the order I with one element l added at the end: σ : I → J is strictly increasing, all σ(i) < l, and J has no other elements.
`siter_succ`: **the iterate along J is the ultrapower of the iterate along I by its predicate**. The functions are the elements of M_I that M_I takes
for functions with domain κ_I, the map M_I → M_J given by σ is the ultrapower map, and the point κ_l is the class of the identity. The class of f is the
value of the image of f at κ_l. No well-foundedness is needed, and I is any linear order.

`seed_elements`: the elements of κ_l in M_J are the images of the elements of κ_I in M_I. (Here the measure is used to be normal.)

The proof of `increasing` is from audit 27.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

theorem bd_vl {n : ℕ} {f g h : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hg : Vr n g) (hh : Vr n h) :
    Bd n fun S x => S.Vl (f S x) (g S x) (h S x) := by
  obtain ⟨j, hj⟩ := hg; obtain ⟨k, hk⟩ := hh
  unfold Str.Vl
  exact Bd.ex hf (bd_pr ⟨Fin.last n, fun _ _ => rfl⟩ ⟨j.castSucc, fun S x => hj S _⟩ ⟨k.castSucc, fun S x => hk S _⟩)

theorem bd_eq₂ : Bd.{v} 3 fun S x => ∃ y, S.Vl (x 0) (x 2) y ∧ S.Vl (x 1) (x 2) y := by
  have : Bd.{v} 3 fun S x => S.Vb (x 0) (x 2) fun y => S.Vl (x 1) (x 2) y :=
    bd_vb ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ (bd_vl ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩)
  exact this.congr fun S x => Str.vb_iff.symm

theorem bd_mem₂ : Bd.{v} 3 fun S x => ∃ y, S.Vl (x 0) (x 2) y ∧ ∃ z, S.Vl (x 1) (x 2) z ∧ S.E y z := by
  have h1 : Bd.{v} 6 fun S x => S.Vb (x 1) (x 2) fun z => S.E (x 5) z :=
    bd_vb ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ (Bd.mem ⟨5, fun _ _ => rfl⟩ ⟨8, fun _ _ => rfl⟩)
  have : Bd.{v} 3 fun S x => S.Vb (x 0) (x 2) fun y => S.Vb (x 1) (x 2) fun z => S.E y z :=
    bd_vb (R := fun S x y => S.Vb (x 1) (x 2) fun z => S.E y z) ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ h1
  exact this.congr fun S x => by rw [Str.vb_iff]; simp only [Str.vb_iff]

theorem bd_big₁ : Bd.{v} 2 fun S x => ∃ y, S.Vl (x 0) (x 1) y ∧ S.P y := by
  have : Bd.{v} 2 fun S x => S.Vb (x 0) (x 1) fun y => S.P y := bd_vb ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ (Bd.big ⟨4, fun _ _ => rfl⟩)
  exact this.congr fun S x => Str.vb_iff.symm

section Step
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

/-- Increasing coordinates are enough. -/
theorem increasing (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : Ample (typeLT A)) (m : IsMeasure c (low (place c) V))
    {I : Type u} [LinearOrder I] {F : (I → Iio c) → ZFSet.{u}} (h : F ∈ SName c V I) :
    ∃ (n : ℕ) (f : (Fin n → Iio c) → ZFSet.{u}) (a : Fin n → I), StrictMono a ∧ SFun V f ∧ F = fun s => f (s ∘ a) := by
  classical
  obtain ⟨n, f, a, hf, rfl⟩ := h
  let K := Finset.univ.image a
  let b := K.orderEmbOfFin rfl
  have ex (j : Fin n) : ∃ k, b k = a j := by
    have : a j ∈ Set.range b := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem a (Finset.mem_univ j)
    exact this
  choose ρ hρ using ex
  refine ⟨K.card, fun s => f (s ∘ ρ), b, b.strictMono, hf.reindex hV hE m ρ, ?_⟩
  funext s
  exact congrArg f (funext fun j => (congrArg s (hρ j)).symm)

variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- The function κ as a constant. -/
noncomputable def kname (I : Type u) : SName c V I :=
  ⟨fun _ => (place c).toZFSet, 0, fun _ => (place c).toZFSet, Fin.elim0, sfun_const₀ hE (lev_kap hE), rfl⟩

include H in
/-- **A function of one more coordinate, as a function to functions on κ.** -/
theorem graph_name {n : ℕ} (b : Fin n → I) {f : (Fin (n+1) → Iio c) → ZFSet.{u}} (hf : SFun V f) : ∃ G : SName c V I,
    (∀ s z, z ∈ G.1 s ↔ ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (f (sn (s ∘ b) x))) ∧
      (siterS hE H I).Fn (SIter.cl hE H G) (SIter.kap hE H I) := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  obtain ⟨g, hg, kg⟩ := sfun_graph hV hE m hf
  let G : SName c V I := ⟨fun s => g (s ∘ b), n, g, b, hg, rfl⟩
  refine ⟨G, fun s z => kg _ z, ?_⟩
  refine (los_bd hE H bd_fn ![G, kname hE I]).mpr (ae_of_forall _ fun s => ?_)
  change (ZV V).Fn (g (s ∘ b)) (place c).toZFSet
  rw [fnZ]
  constructor
  · intro x hx
    obtain ⟨x, rfl⟩ := mem_kap.mp hx
    refine ⟨_, (kg _ _).mpr ⟨x, rfl⟩, fun y hy => ?_⟩
    obtain ⟨x', e⟩ := (kg _ _).mp hy
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
    rw [show x = x' from Subtype.ext (place_inj (Ordinal.toZFSet_injective e1))]; exact e2
  · intro p hp
    obtain ⟨x, rfl⟩ := (kg _ _).mp hp
    exact ⟨_, mem_kap.mpr ⟨x, rfl⟩, _, rfl⟩

variable {σ : I → J} (hσ : StrictMono σ) {l : J} (hl : ∀ i, σ i < l)

include hl in
/-- A name along J, in the coordinates of I and the last one. -/
theorem split_last (cov : ∀ j, j = l ∨ ∃ i, σ i = j) (F : SName c V J) (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) :
    ∃ (n : ℕ) (b : Fin n → I) (f : (Fin (n+1) → Iio c) → ZFSet.{u}), SFun V f ∧ ∀ s, F.1 s = f (sn (s ∘ σ ∘ b) (s l)) := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  obtain ⟨n, f, a, ha, hf, e⟩ := increasing hV hE m F.2
  have all (k : ∀ i, a i ≠ l) : ∃ (n : ℕ) (b : Fin n → I) (f : (Fin (n+1) → Iio c) → ZFSet.{u}), SFun V f ∧ ∀ s, F.1 s = f (sn (s ∘ σ ∘ b) (s l)) := by
    choose b hb using fun i => (cov (a i)).resolve_left (k i)
    refine ⟨n, b, fun t => f (t ∘ Fin.castSucc), hf.reindex hV hE m _, fun s => ?_⟩
    rw [e]
    refine congrArg f (funext fun i => ?_)
    change s (a i) = Fin.snoc (α := fun _ => Iio c) (s ∘ σ ∘ b) (s l) i.castSucc
    rw [Fin.snoc_castSucc, ← hb]; rfl
  cases n with
  | zero => exact all fun i => i.elim0
  | succ n =>
    by_cases k : a (Fin.last n) = l
    · have k' (i : Fin n) : a i.castSucc ≠ l := fun h => (ha (Fin.castSucc_lt_last i)).ne (h.trans k.symm)
      choose b hb using fun i => (cov (a (Fin.castSucc i))).resolve_left (k' i)
      refine ⟨n, b, f, hf, fun s => ?_⟩
      rw [e]
      change f (s ∘ a) = _
      rw [← sn_comp s a, k]
      refine congrArg f (congrArg (fun t => sn t (s l)) (funext fun i => ?_))
      exact congrArg s (hb i).symm
    · refine all fun i h => ?_
      obtain ⟨i', hi'⟩ := (cov (a (Fin.last n))).resolve_left k
      have : l ≤ a (Fin.last n) := h ▸ ha.monotone (Fin.le_last i)
      exact absurd (hi' ▸ hl i') (not_lt.mpr this)

include hl

/-- **The successor step.** -/
theorem siter_succ (cov : ∀ j, j = l ∨ ∃ i, σ i = j) : ∃ ev : {f : SIter hE H I // (siterS hE H I).Fn f (SIter.kap hE H I)} → SIter hE H J,
    (siterS hE H I).IsUlt (SIter.kap hE H I) (siterS hE H J) (SIter.map hE H hσ) (SIter.pt hE H l) ev ∧
      ∀ f, (siterS hE H J).Vl (SIter.map hE H hσ f.1) (SIter.pt hE H l) (ev f) := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  have fnJ (f : {f : SIter hE H I // (siterS hE H I).Fn f (SIter.kap hE H I)}) : (siterS hE H J).Fn (SIter.map hE H hσ f.1) (SIter.kap hE H J) :=
    (map_bd hE H hσ bd_fn ![f.1, SIter.kap hE H I]).mpr f.2
  choose ev hev uniq using fun f => (fnJ f).1 (SIter.pt hE H l) (pt_kap hE H l)
  -- a function f of M_I such that all f(x) = q(x) in M_I for a bounded formula
  have val {f : SIter hE H I} (hf : (siterS hE H I).Fn f (SIter.kap hE H I)) {p : SIter hE H J}
      (h : (siterS hE H J).Vl (SIter.map hE H hσ f) (SIter.pt hE H l) p) : ev ⟨f, hf⟩ = p := (uniq ⟨f, hf⟩ p h).symm
  refine ⟨ev, ⟨fun p => ?_, fun f g => ?_, fun f g => ?_, fun f => ?_, fun p => ?_, ?_⟩, hev⟩
  · obtain ⟨F, rfl⟩ := exists_cl hE H p
    obtain ⟨n, b, f, hf, e⟩ := split_last hl cov F hE H
    obtain ⟨G, kG, fG⟩ := graph_name hE H b hf
    refine ⟨⟨_, fG⟩, val fG ?_⟩
    let pt : SName c V J := ⟨fun s => (place (s l).1).toZFSet, 1, _, fun _ => l, sfun_coord hV hE m 0, rfl⟩
    refine (los_bd hE H (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ![sname σ G, pt, F]).mpr (ae_of_forall _ fun s => ?_)
    change (ZV V).Vl (G.1 (s ∘ σ)) (place (s l).1).toZFSet (F.1 s)
    rw [vlZ, kG, e]
    exact ⟨s l, rfl⟩
  · have key : ev f = ev g ↔ ∃ y, (siterS hE H J).Vl (SIter.map hE H hσ f.1) (SIter.pt hE H l) y ∧ (siterS hE H J).Vl (SIter.map hE H hσ g.1) (SIter.pt hE H l) y :=
      ⟨fun e => ⟨_, hev f, e ▸ hev g⟩, fun ⟨y, h1, h2⟩ => (uniq f y h1).symm.trans (uniq g y h2)⟩
    exact key.trans (last_bd hE H hσ hl bd_eq₂ ![f.1, g.1])
  · have key : SIter.mem hE H J (ev f) (ev g) ↔ ∃ y, (siterS hE H J).Vl (SIter.map hE H hσ f.1) (SIter.pt hE H l) y ∧
        ∃ z, (siterS hE H J).Vl (SIter.map hE H hσ g.1) (SIter.pt hE H l) z ∧ (siterS hE H J).E y z :=
      ⟨fun e => ⟨_, hev f, _, hev g, e⟩, fun ⟨y, h1, z, h2, h3⟩ => by rw [uniq f y h1, uniq g z h2] at h3; exact h3⟩
    exact key.trans (last_bd hE H hσ hl bd_mem₂ ![f.1, g.1])
  · have key : SIter.big hE H J (ev f) ↔ ∃ y, (siterS hE H J).Vl (SIter.map hE H hσ f.1) (SIter.pt hE H l) y ∧ (siterS hE H J).P y :=
      ⟨fun e => ⟨_, hev f, e⟩, fun ⟨y, h1, h2⟩ => by rw [uniq f y h1] at h2; exact h2⟩
    exact key.trans (last_bd hE H hσ hl bd_big₁ ![f.1])
  · -- constants
    obtain ⟨F, rfl⟩ := exists_cl hE H p
    obtain ⟨n, f, a, hf, e⟩ := F.2
    obtain ⟨G, kG, fG⟩ := graph_name hE H a (hf.reindex hV hE m Fin.castSucc)
    have hQ : Bd.{u+1} 3 fun S x => ∀ y, S.E y (x 1) → S.Vl (x 0) y (x 2) :=
      Bd.all ⟨1, fun _ _ => rfl⟩ (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)
    have h1 : ∀ x, SIter.mem hE H I x (SIter.kap hE H I) → (siterS hE H I).Vl (SIter.cl hE H G) x (SIter.cl hE H F) := by
      refine (los_bd hE H hQ ![G, kname hE I, F]).mpr (ae_of_forall _ fun s => ?_)
      change ∀ y, y ∈ (place c).toZFSet → (ZV V).Vl (G.1 s) y (F.1 s)
      intro y hy
      obtain ⟨x, rfl⟩ := mem_kap.mp hy
      rw [vlZ, kG, e]
      refine ⟨x, congrArg (ZFSet.pair _) (congrArg f (funext fun i => ?_))⟩
      change _ = Fin.snoc (α := fun _ => Iio c) (s ∘ a) x i.castSucc
      rw [Fin.snoc_castSucc]
    refine ⟨⟨_, fG⟩, h1, val fG ?_⟩
    exact (map_bd hE H hσ hQ ![SIter.cl hE H G, SIter.kap hE H I, SIter.cl hE H F]).mpr h1 _ (pt_kap hE H l)
  · -- the identity
    obtain ⟨G, kG, fG⟩ := graph_name hE H (Fin.elim0 : Fin 0 → I) (sfun_coord hV hE m (Fin.last 0))
    have hQ : Bd.{u+1} 2 fun S x => ∀ y, S.E y (x 1) → S.Vl (x 0) y y :=
      Bd.all ⟨1, fun _ _ => rfl⟩ (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)
    have h1 : ∀ x, SIter.mem hE H I x (SIter.kap hE H I) → (siterS hE H I).Vl (SIter.cl hE H G) x x := by
      refine (los_bd hE H hQ ![G, kname hE I]).mpr (ae_of_forall _ fun s => ?_)
      change ∀ y, y ∈ (place c).toZFSet → (ZV V).Vl (G.1 s) y y
      intro y hy
      obtain ⟨x, rfl⟩ := mem_kap.mp hy
      rw [vlZ, kG]
      refine ⟨x, congrArg (ZFSet.pair _) ?_⟩
      change _ = (place (Fin.snoc (α := fun _ => Iio c) (s ∘ Fin.elim0) x (Fin.last 0)).1).toZFSet
      rw [Fin.snoc_last]
    refine ⟨⟨_, fG⟩, h1, val fG ?_⟩
    exact (map_bd hE H hσ hQ ![SIter.cl hE H G, SIter.kap hE H I]).mpr h1 _ (pt_kap hE H l)

/-- **The elements of κ_l are the images of the elements of κ_I.** So below κ_I the map M_I → M_J adds nothing, and κ_l is there in place of κ_I. -/
theorem seed_elements (cov : ∀ j, j = l ∨ ∃ i, σ i = j) (p : SIter hE H J) :
    SIter.mem hE H J p (SIter.pt hE H l) ↔ ∃ q, SIter.mem hE H I q (SIter.kap hE H I) ∧ SIter.map hE H hσ q = p := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  let M := inner (hE.limC (pos_type c)) m
  classical
  constructor
  · intro h
    obtain ⟨F, rfl⟩ := exists_cl hE H p
    obtain ⟨n, b, f, hf, e⟩ := split_last hl cov F hE H
    have h : M.ae {s | F.1 s ∈ (place (s l).1).toZFSet} := h
    -- the values below κ
    let f₁ : (Fin (n+1) → Iio c) → ZFSet.{u} := fun t => if f t ∈ (place c).toZFSet then f t else ∅
    have pos {t} (k : f t ∈ (place c).toZFSet) : f₁ t = f t := if_pos k
    have neg {t} (k : f t ∉ (place c).toZFSet) : f₁ t = ∅ := if_neg k
    obtain ⟨d, -, hcd, hd⟩ := sfun_bound hE (k := 1) (F := fun _ => f) (fun _ => hf) c
    have h0 : (∅ : ZFSet.{u}) ∈ Lev V (place d) := by
      have := (ord_mem (V := V) (place d) 0).mpr ((zero_le).trans_lt hcd)
      rwa [Ordinal.toZFSet_zero] at this
    have hf₁ : SFun V f₁ := by
      have hF : ∀ i, SFun V ((![f, fun _ => (place c).toZFSet] : Fin 2 → (Fin (n+1) → Iio c) → ZFSet.{u}) i) :=
        Fin.forall_fin_two.mpr ⟨hf, sfun_const hV hE m (lev_kap hE)⟩
      refine sfun_def (k := 1) hE hF (d := d) (fun t => ?_) (Q := fun S x => (S.E (x 0) (x 1) ∧ x 2 = x 0) ∨ (¬ S.E (x 0) (x 1) ∧ ∀ z, S.E z (x 2) → False)) ?_ fun t y => ?_
      · by_cases k : f t ∈ (place c).toZFSet
        · rw [pos k]; exact hd 0 t
        · rw [neg k]; exact h0
      · bdf
      · change (f t ∈ (place c).toZFSet ∧ y = f t) ∨ (f t ∉ (place c).toZFSet ∧ ∀ z, z ∈ y → False) ↔ _
        by_cases k : f t ∈ (place c).toZFSet
        · rw [pos k]; simp [k]
        · rw [neg k, ZFSet.eq_empty]; simp [k]
    have kf₁ (t) : f₁ t ∈ (place c).toZFSet := by
      by_cases k : f t ∈ (place c).toZFSet
      · rw [pos k]; exact k
      · rw [neg k, ← Ordinal.toZFSet_zero]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((zero_le).trans_lt (place_lt.mpr (t (Fin.last n)).2))
    obtain ⟨g, hg, kg⟩ := num_ord hV hE hf₁
    have kg' (t) : f₁ t = (place (g t)).toZFSet := kg t (by
      obtain ⟨x, e⟩ := mem_kap.mp (kf₁ t); rw [e]; exact ZFSet.isOrdinal_toZFSet _)
    have gc (t) : g t < c := place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp (kg' t ▸ kf₁ t))
    let g' : (Fin (n+1) → Iio c) → Iio c := fun t => ⟨g t, gc t⟩
    have hg' : g' ∈ M.fn (n+1) := hg
    obtain ⟨q, hq, kq⟩ := M.press hg'
    -- F(s) < s(l) almost everywhere
    have h2 : M.ae {s : J → Iio c | sn (s ∘ σ ∘ b) (s l) ∈ {t : Fin (n+1) → Iio c | g' t < t (Fin.last n)}} := by
      refine AE.mono h fun s hs => ?_
      have hs : F.1 s ∈ (place (s l).1).toZFSet := hs
      have lt : sn (s ∘ σ ∘ b) (s l) (Fin.last n) = s l := Fin.snoc_last ..
      change g' _ < sn (s ∘ σ ∘ b) (s l) (Fin.last n)
      rw [lt]
      rw [e] at hs
      obtain ⟨x, hx, ex⟩ := Ordinal.mem_toZFSet_iff.mp hs
      have k : f (sn (s ∘ σ ∘ b) (s l)) ∈ (place c).toZFSet := by
        rw [← ex]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hx.trans (place_lt.mpr (s l).2))
      rw [← pos k, kg'] at hs
      have : g (sn (s ∘ σ ∘ b) (s l)) < (s l).1 := place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hs)
      exact this
    have h3 := (M.ae_last (M.lt hg' (M.coord (Fin.last n))) (a := σ ∘ b) (i := l) fun i => hl _).mp h2
    have h4 : M.ae {s : J → Iio c | s l ∈ {x | g' (sn (s ∘ σ ∘ b) x) = q (s ∘ σ ∘ b)}} := by
      refine M.ae_snoc (a := σ ∘ b) (i := l) (fun i => hl _) (fun t => {x | g' (sn t x) = q t}) (AE.mono h3 fun s hs => kq _ ?_)
      have hs : {x | sn (s ∘ σ ∘ b) x ∈ {t : Fin (n+1) → Iio c | g' t < t (Fin.last n)}} ∈ M.D := hs
      refine Filter.mem_of_superset hs fun x hx => ?_
      have hx : g' (sn (s ∘ σ ∘ b) x) < sn (s ∘ σ ∘ b) x (Fin.last n) := hx
      rwa [show sn (s ∘ σ ∘ b) x (Fin.last n) = x from Fin.snoc_last ..] at hx
    let P : SName c V I := ⟨fun s => (place (q (s ∘ b)).1).toZFSet, n, _, b, sfun_ord hV hE hq, rfl⟩
    refine ⟨SIter.cl hE H P, ?_, (cl_eq hE H).mpr (AE.mono (AE.inter h h4) fun s hs => ?_)⟩
    · change Lg hE H I {s | (place (q (s ∘ b)).1).toZFSet ∈ (place c).toZFSet}
      exact ae_of_forall _ fun s => Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr (q _).2)
    · have h5 : F.1 s ∈ (place (s l).1).toZFSet := hs.1
      have h6 : g' (sn (s ∘ σ ∘ b) (s l)) = q (s ∘ σ ∘ b) := hs.2
      change (place (q ((s ∘ σ) ∘ b)).1).toZFSet = F.1 s
      rw [e] at h5 ⊢
      obtain ⟨x, hx, ex⟩ := Ordinal.mem_toZFSet_iff.mp h5
      have k : f (sn (s ∘ σ ∘ b) (s l)) ∈ (place c).toZFSet := by
        rw [← ex]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hx.trans (place_lt.mpr (s l).2))
      rw [← pos k, kg']
      exact congrArg (fun y : Iio c => (place y.1).toZFSet) h6.symm
  · rintro ⟨q, hq, rfl⟩
    -- the elements of κ_I are bounded in almost all sections
    have hQ : Bd.{u+1} 2 fun S x => S.E (x 0) (x 1) := Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩
    obtain ⟨F, rfl⟩ := exists_cl hE H q
    obtain ⟨n, f, a, hf, e⟩ := F.2
    have hq : M.ae {s | F.1 s ∈ (place c).toZFSet} := hq
    have h1 := M.ae_map hσ hq
    refine AE.mono (M.ae_snoc (a := σ ∘ a) (i := l) (fun i => hl _) (fun t => {x : Iio c | f t ∈ (place x.1).toZFSet}) (AE.mono h1 fun s hs => ?_)) fun s hs => ?_
    · have hs : F.1 (s ∘ σ) ∈ (place c).toZFSet := hs
      rw [e] at hs
      obtain ⟨x, ex⟩ := mem_kap.mp hs
      refine Filter.mem_of_superset (M.tail x) fun y hy => ?_
      change f ((s ∘ σ) ∘ a) ∈ (place y.1).toZFSet
      rw [show f ((s ∘ σ) ∘ a) = _ from ex]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hy)
    · have hs : f (s ∘ σ ∘ a) ∈ (place (s l).1).toZFSet := hs
      change F.1 (s ∘ σ) ∈ (place (s l).1).toZFSet
      rw [e]; exact hs

end Step
end LogicUnity.CrossRepo.MainCoitPart

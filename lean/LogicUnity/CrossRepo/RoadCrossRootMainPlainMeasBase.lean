import LogicUnity.CrossRepo.RoadCrossRootMainPlainMeas
import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapLevel
import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemRefl
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageComp

/-!
# The plain definitions agree with those of the library

* `L_eq`: L V α is `Rel.Lev V α`. `normal_iff`: `NormalFor V κ δ` is `NormalAt V κ δ`, for all V, κ, δ.
* `ult_to`, `ult_of`: `IsUltrapower` is `Str.IsUlt`. The plain evaluation is a function on all elements, the one of the library only on the functions.
* `iter_to`, `iter_of`: `IsIteration` gives `IsIter` (the seeds are chosen) and conversely.
* `iterate_siter`: for a well-order W, `IsIterate K W N j` says that N is isomorphic to the iterate `siterS` along W, and j goes to the map of the constants.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place levS kapL siterS SIter siterD IsIter IterData iter_unique NormalAt Ample)
open MainCoitPart.Rel (Lev F Tr)
open MainCoitPart.Str (Iso IsUlt)

set_option autoImplicit false

universe u v w

/-! ### Formulas and levels -/

theorem fml_to {n : ℕ} (φ : Fml n) : ∃ ψ : F n, ∀ (S : Str.{v}) (x : Fin n → S.M), Sat S φ x ↔ Tr S.E S.P ψ x := by
  induction φ with
  | false => exact ⟨MainCoitPart.Rel.bot', fun S x => Iff.rfl⟩
  | eq i j => exact ⟨MainCoitPart.Rel.eq' i j, fun S x => Iff.rfl⟩
  | mem i j => exact ⟨MainCoitPart.Rel.mem' i j, fun S x => Iff.rfl⟩
  | pred i => exact ⟨MainCoitPart.Rel.big' i, fun S x => Iff.rfl⟩
  | imp φ ψ h h' =>
    obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'
    exact ⟨MainCoitPart.Rel.imp' a b, fun S x => imp_congr (ha S x) (hb S x)⟩
  | all φ h =>
    obtain ⟨a, ha⟩ := h
    exact ⟨MainCoitPart.Rel.all' fun _ => a, fun S x => forall_congr' fun y => ha S _⟩

theorem fml_of : ∀ (n : ℕ) (ψ : F n), ∃ φ : Fml n, ∀ (S : Str.{v}) (x : Fin n → S.M), Sat S φ x ↔ Tr S.E S.P ψ x := by
  refine MainCoitPart.Rel.formula_ind (fun n => ⟨.false, fun S x => Iff.rfl⟩) (fun n i j => ⟨.eq i j, fun S x => Iff.rfl⟩) (fun n i j => ⟨.mem i j, fun S x => Iff.rfl⟩)
    (fun n i => ⟨.pred i, fun S x => Iff.rfl⟩) (fun n φ ψ h h' => ?_) fun n φ h => ?_
  · obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'
    exact ⟨.imp a b, fun S x => imp_congr (ha S x) (hb S x)⟩
  · obtain ⟨a, ha⟩ := h
    exact ⟨.all a, fun S x => forall_congr' fun y => ha S _⟩

theorem def_eq (V X : Set ZFSet.{u}) : Def V X = MainCoitPart.Rel.Def V X := by
  ext y
  constructor
  · rintro ⟨n, φ, p, e⟩
    obtain ⟨ψ, hψ⟩ := fml_to φ
    exact ⟨n, ψ, p, fun z => (e z).trans (exists_congr fun h => hψ (on X V) _)⟩
  · rintro ⟨n, ψ, p, e⟩
    obtain ⟨φ, hφ⟩ := fml_of _ ψ
    exact ⟨n, φ, p, fun z => (e z).trans (exists_congr fun h => (hφ (on X V) _).symm)⟩

theorem mem_L {V : Set ZFSet.{u}} {α : Ordinal.{u}} {y : ZFSet.{u}} : y ∈ L V α ↔ ∃ β < α, y ∈ Def V (L V β) := by
  rw [L]
  exact ⟨fun ⟨b, h⟩ => ⟨b.1, b.2, h⟩, fun ⟨b, hb, h⟩ => ⟨⟨b, hb⟩, h⟩⟩

/-- **The levels are those of the library.** -/
theorem L_eq (V : Set ZFSet.{u}) (α : Ordinal.{u}) : L V α = Lev V α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    ext y
    rw [mem_L, MainCoitPart.Rel.mem_lev]
    exact exists_congr fun β => and_congr_right fun hβ => by rw [ih β hβ, def_eq]

/-! ### Normal measures -/

theorem mem_cut {κ : Ordinal.{u}} {R : Ordinal.{u} → Prop} {z : ZFSet.{u}} : z ∈ cut κ R ↔ ∃ ξ < κ, z = ξ.toZFSet ∧ R ξ := by
  rw [cut, ZFSet.mem_sep, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ξ, e, h⟩
    exact ⟨a, ha, rfl, by rw [Ordinal.toZFSet_injective e]; exact h⟩
  · rintro ⟨ξ, h, rfl, k⟩; exact ⟨⟨ξ, h, rfl⟩, ξ, rfl, k⟩

theorem mem_cut' {κ ξ : Ordinal.{u}} {R : Ordinal.{u} → Prop} : ξ.toZFSet ∈ cut κ R ↔ ξ < κ ∧ R ξ := by
  rw [mem_cut]
  exact ⟨fun ⟨a, h1, h2, h3⟩ => by rw [Ordinal.toZFSet_injective h2]; exact ⟨h1, h3⟩, fun h => ⟨ξ, h.1, rfl, h.2⟩⟩

theorem cut_sub (κ : Ordinal.{u}) (R : Ordinal.{u} → Prop) : cut κ R ⊆ κ.toZFSet := fun _ h => (ZFSet.mem_sep.mp h).1

/-- Each subset of κ is such a set. -/
theorem sub_cut {κ : Ordinal.{u}} {x : ZFSet.{u}} (h : x ⊆ κ.toZFSet) : cut κ (fun ξ => ξ.toZFSet ∈ x) = x := by
  ext z
  rw [mem_cut]
  constructor
  · rintro ⟨ξ, -, rfl, k⟩; exact k
  · intro k
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (h k)
    exact ⟨ξ, hξ, rfl, k⟩

theorem cut_congr {κ : Ordinal.{u}} {R T : Ordinal.{u} → Prop} (h : ∀ ξ < κ, (R ξ ↔ T ξ)) : cut κ R = cut κ T := by
  ext z; rw [mem_cut, mem_cut]
  exact exists_congr fun ξ => and_congr_right fun l => and_congr_right fun _ => h ξ l

theorem cut_and (κ : Ordinal.{u}) (R T : Ordinal.{u} → Prop) : cut κ (fun ξ => R ξ ∧ T ξ) = cut κ R ∩ cut κ T := by
  ext z
  rw [ZFSet.mem_inter]
  constructor
  · intro h
    obtain ⟨ξ, l, rfl, h1, h2⟩ := mem_cut.mp h
    exact ⟨mem_cut'.mpr ⟨l, h1⟩, mem_cut'.mpr ⟨l, h2⟩⟩
  · rintro ⟨h, h'⟩
    obtain ⟨ξ, l, rfl, h1⟩ := mem_cut.mp h
    exact mem_cut'.mpr ⟨l, h1, (mem_cut'.mp h').2⟩

theorem cut_not (κ : Ordinal.{u}) (R : Ordinal.{u} → Prop) : cut κ (fun ξ => ¬ R ξ) = κ.toZFSet \ cut κ R := by
  ext z
  rw [ZFSet.mem_sdiff]
  constructor
  · intro h
    obtain ⟨ξ, l, rfl, h1⟩ := mem_cut.mp h
    exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr l, fun k => h1 (mem_cut'.mp k).2⟩
  · rintro ⟨h, h'⟩
    obtain ⟨ξ, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    exact mem_cut'.mpr ⟨l, fun k => h' (mem_cut'.mpr ⟨l, k⟩)⟩

theorem cut_tail (κ α : Ordinal.{u}) : cut κ (fun ξ => α < ξ) = ZFSet.sep (fun x => α.toZFSet ∈ x) κ.toZFSet := by
  ext z
  rw [mem_cut, ZFSet.mem_sep, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨ξ, l, rfl, h⟩; exact ⟨⟨ξ, l, rfl⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr h⟩
  · rintro ⟨⟨ξ, l, rfl⟩, h⟩; exact ⟨ξ, l, rfl, Ordinal.toZFSet_mem_toZFSet_iff.mp h⟩

section Graph
variable {κ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}} {G : ZFSet.{u}} (g : IsGraph κ f G)
include g

theorem IsGraph.at {ξ : Ordinal.{u}} (h : ξ < κ) (y : ZFSet.{u}) : ZFSet.pair ξ.toZFSet y ∈ G ↔ y = (f ξ).toZFSet := by
  rw [g]
  constructor
  · rintro ⟨ζ, -, e⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_injective e
    rw [Ordinal.toZFSet_injective e1]; exact e2
  · rintro rfl; exact ⟨ξ, h, rfl⟩

theorem IsGraph.func (hf : ∀ ξ < κ, f ξ < κ) : ZFSet.IsFunc κ.toZFSet κ.toZFSet G := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨ξ, l, rfl⟩ := (g z).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr l, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hf ξ l)⟩
  · obtain ⟨ξ, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact ⟨_, (g.at l _).mpr rfl, fun y hy => (g.at l y).mp hy⟩

theorem IsGraph.regr : MainCoitPart.regr κ G = cut κ (fun ξ => f ξ < ξ) := by
  ext z
  rw [MainCoitPart.regr, ZFSet.mem_sep, Ordinal.mem_toZFSet_iff, mem_cut]
  constructor
  · rintro ⟨⟨ξ, l, rfl⟩, y, hy, k⟩
    rw [g.at l] at k; subst k
    exact ⟨ξ, l, rfl, Ordinal.toZFSet_mem_toZFSet_iff.mp hy⟩
  · rintro ⟨ξ, l, rfl, h⟩
    exact ⟨⟨ξ, l, rfl⟩, _, Ordinal.toZFSet_mem_toZFSet_iff.mpr h, (g.at l _).mpr rfl⟩

theorem IsGraph.fiber (α : Ordinal.{u}) : MainCoitPart.fiber κ G α = cut κ (fun ξ => f ξ = α) := by
  ext z
  rw [MainCoitPart.fiber, ZFSet.mem_sep, Ordinal.mem_toZFSet_iff, mem_cut]
  constructor
  · rintro ⟨⟨ξ, l, rfl⟩, k⟩
    rw [g.at l] at k
    exact ⟨ξ, l, rfl, (Ordinal.toZFSet_injective k).symm⟩
  · rintro ⟨ξ, l, rfl, h⟩
    exact ⟨⟨ξ, l, rfl⟩, (g.at l _).mpr (by rw [h])⟩
end Graph

theorem exists_graph {κ : Ordinal.{u}} {G : ZFSet.{u}} (h : ZFSet.IsFunc κ.toZFSet κ.toZFSet G) :
    ∃ f : Ordinal.{u} → Ordinal.{u}, (∀ ξ < κ, f ξ < κ) ∧ IsGraph κ f G := by
  classical
  have ex (ξ : Ordinal.{u}) : ∃ ζ : Ordinal.{u}, ξ < κ → ζ < κ ∧ ZFSet.pair ξ.toZFSet ζ.toZFSet ∈ G := by
    by_cases l : ξ < κ
    · obtain ⟨w, hw, -⟩ := h.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
      obtain ⟨ζ, l', rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (h.1 hw)).2
      exact ⟨ζ, fun _ => ⟨l', hw⟩⟩
    · exact ⟨0, fun k => absurd k l⟩
  choose f hf using ex
  refine ⟨f, fun ξ l => (hf ξ l).1, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (h.1 hz)
    obtain ⟨ξ, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    exact ⟨ξ, l, by rw [(h.2 _ ha).unique hz (hf ξ l).2]⟩
  · rintro ⟨ξ, l, rfl⟩; exact (hf ξ l).2

/-- **The two definitions of a normal measure for a level are equivalent**, for all V, κ and δ. -/
theorem normal_iff (V : Set ZFSet.{u}) (κ δ : Ordinal.{u}) : NormalFor V κ δ ↔ NormalAt V κ δ := by
  constructor
  · intro h
    refine ⟨h.sub, h.empty, fun x hx y hy k k' => ?_, fun x hx s => ?_, fun a ha => ?_, fun G hG hf k => ?_⟩
    · have := h.inter _ _ (by rw [sub_cut (h.sub x k), L_eq]; exact hx) (by rw [sub_cut (h.sub y k'), L_eq]; exact hy) (by rwa [sub_cut (h.sub x k)]) (by rwa [sub_cut (h.sub y k')])
      rwa [cut_and, sub_cut (h.sub x k), sub_cut (h.sub y k')] at this
    · have := h.ultra (fun ξ => ξ.toZFSet ∈ x) (by rw [sub_cut s, L_eq]; exact hx)
      rwa [cut_not, sub_cut s] at this
    · rw [← cut_tail]; exact h.tail a ha
    · obtain ⟨f, h1, g⟩ := exists_graph hf
      obtain ⟨a, ha, r⟩ := h.normal f h1 ⟨G, by rw [L_eq]; exact hG, g⟩ (by rw [← g.regr]; exact k)
      exact ⟨a, ha, by rw [g.fiber]; exact r⟩
  · intro h
    refine ⟨h.sub, h.empty, fun R T hR hT k k' => ?_, fun R hR => ?_, fun a ha => ?_, fun f h1 ⟨G, hG, g⟩ k => ?_⟩
    · rw [cut_and]; rw [L_eq] at hR hT; exact h.inter _ hR _ hT k k'
    · rw [cut_not]; rw [L_eq] at hR; exact h.ultra _ hR (cut_sub κ R)
    · rw [cut_tail]; exact h.tail a ha
    · obtain ⟨a, ha, r⟩ := h.normal G (by rw [← L_eq]; exact hG) (g.func h1) (by rw [g.regr]; exact k)
      exact ⟨a, ha, by rw [← g.fiber]; exact r⟩

theorem same_iff (κ : Ordinal.{u}) (V V' : Set ZFSet.{u}) (δ δ' : Ordinal.{u}) : Same κ V V' δ δ' ↔ MainCoitPart.Stg.Same κ V V' δ δ' := by
  unfold Same MainCoitPart.Stg.Same
  simp only [L_eq]

/-! ### Structures -/

/-- The same structure in the library. -/
def lib (S : Str.{v}) : MainCoitPart.Str.{v} := ⟨S.M, S.E, S.P⟩

section Functions
variable {S : Str.{v}}

theorem pair_iff {p x y : S.M} : S.Pair p x y ↔ (lib S).Pr p x y := by
  constructor
  · rintro ⟨a, b, h1, h2, h3⟩
    exact ⟨a, (h1 a).mpr (.inl rfl), b, (h1 b).mpr (.inr rfl), fun z hz => (h1 z).mp hz, ⟨(h2 x).mpr rfl, fun z hz => (h2 z).mp hz⟩,
      (h3 x).mpr (.inl rfl), (h3 y).mpr (.inr rfl), fun z hz => (h3 z).mp hz⟩
  · rintro ⟨a, ha, b, hb, h1, ⟨h2, h2'⟩, h3, h4, h5⟩
    refine ⟨a, b, fun z => ⟨h1 z, ?_⟩, fun z => ⟨h2' z, ?_⟩, fun z => ⟨h5 z, ?_⟩⟩
    · rintro (rfl | rfl); exacts [ha, hb]
    · rintro rfl; exact h2
    · rintro (rfl | rfl); exacts [h3, h4]

theorem val_iff {f x y : S.M} : S.Val f x y ↔ (lib S).Vl f x y := exists_congr fun _ => and_congr_right fun _ => pair_iff

theorem fun_iff {f K : S.M} : S.Fun f K ↔ (lib S).Fn f K := by
  refine and_congr (forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y => and_congr val_iff (forall_congr' fun z => imp_congr val_iff Iff.rfl))
    (forall_congr' fun p => imp_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => exists_congr fun y => pair_iff)

theorem large_iff {K : S.M} {R R' : S.M → Prop} (h : ∀ x, R x ↔ R' x) : S.Large K R ↔ (lib S).Large K R' :=
  exists_congr fun _ => and_congr_left fun _ => forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun _ => h x)

theorem ult_to {K : S.M} {T : Str.{v}} {j ev : S.M → T.M} {k : T.M} (h : IsUltrapower S K T j ev k) :
    (lib S).IsUlt K (lib T) j k fun f : {f : (lib S).M // (lib S).Fn f K} => ev f.1 where
  onto t := by obtain ⟨f, hf, e⟩ := h.onto t; exact ⟨⟨f, fun_iff.mp hf⟩, e⟩
  eq f g := (h.eq _ _ (fun_iff.mpr f.2) (fun_iff.mpr g.2)).trans (large_iff fun x => exists_congr fun y => and_congr val_iff val_iff)
  mem f g := (h.mem _ _ (fun_iff.mpr f.2) (fun_iff.mpr g.2)).trans (large_iff fun x => exists_congr fun y =>
    ⟨fun ⟨z, h1, h2, h3⟩ => ⟨val_iff.mp h1, z, val_iff.mp h2, h3⟩, fun ⟨h1, z, h2, h3⟩ => ⟨z, val_iff.mpr h1, val_iff.mpr h2, h3⟩⟩)
  big f := (h.pred _ (fun_iff.mpr f.2)).trans (large_iff fun x => exists_congr fun y => and_congr_left fun _ => val_iff)
  const a := by obtain ⟨f, hf, h1, h2⟩ := h.const a; exact ⟨⟨f, fun_iff.mp hf⟩, fun x hx => val_iff.mp (h1 x hx), h2⟩
  seed := by obtain ⟨f, hf, h1, h2⟩ := h.ident; exact ⟨⟨f, fun_iff.mp hf⟩, fun x hx => val_iff.mp (h1 x hx), h2⟩

theorem ult_of {K : S.M} {T : Str.{v}} {j : S.M → T.M} {k : T.M} {ev : {f : (lib S).M // (lib S).Fn f K} → T.M} (h : (lib S).IsUlt K (lib T) j k ev) :
    ∃ ev', IsUltrapower S K T j ev' k := by
  classical
  let ev' : S.M → T.M := fun f => if hf : (lib S).Fn f K then ev ⟨f, hf⟩ else k
  have e {f : S.M} (hf : (lib S).Fn f K) : ev' f = ev ⟨f, hf⟩ := dif_pos hf
  refine ⟨ev', fun t => ?_, fun f g hf hg => ?_, fun f g hf hg => ?_, fun f hf => ?_, fun a => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := h.onto t; exact ⟨f.1, fun_iff.mpr f.2, (e f.2).trans hf⟩
  · rw [e (fun_iff.mp hf), e (fun_iff.mp hg)]
    exact (h.eq _ _).trans (large_iff fun x => exists_congr fun y => and_congr val_iff val_iff).symm
  · rw [e (fun_iff.mp hf), e (fun_iff.mp hg)]
    exact (h.mem _ _).trans (large_iff fun x => exists_congr fun y =>
      ⟨fun ⟨z, h1, h2, h3⟩ => ⟨val_iff.mp h1, z, val_iff.mp h2, h3⟩, fun ⟨h1, z, h2, h3⟩ => ⟨z, val_iff.mpr h1, val_iff.mpr h2, h3⟩⟩).symm
  · rw [e (fun_iff.mp hf)]
    exact (h.big _).trans (large_iff fun x => exists_congr fun y => and_congr_left fun _ => val_iff).symm
  · obtain ⟨f, h1, h2⟩ := h.const a; exact ⟨f.1, fun_iff.mpr f.2, fun x hx => val_iff.mpr (h1 x hx), (e f.2).trans h2⟩
  · obtain ⟨f, h1, h2⟩ := h.seed; exact ⟨f.1, fun_iff.mpr f.2, fun x hx => val_iff.mpr (h1 x hx), (e f.2).trans h2⟩
end Functions

theorem iso_to {S T : Str.{v}} {j : S.M → T.M} (h : IsIso j) : ∃ i : Iso (lib S) (lib T), ∀ x, i.e x = j x :=
  ⟨⟨Equiv.ofBijective j h.bij, h.mem, h.pred⟩, fun _ => rfl⟩
theorem iso_of {S T : Str.{v}} (i : Iso (lib S) (lib T)) : IsIso (S := S) (T := T) i.e := ⟨i.e.bijective, i.mem, i.big⟩

/-- Isomorphisms keep the truth of all formulas. -/
theorem IsIso.elementary {S T : Str.{v}} {j : S.M → T.M} (h : IsIso j) : Elementary j := by
  intro n φ
  induction φ with
  | false => exact fun x => Iff.rfl
  | eq a b => exact fun x => h.bij.1.eq_iff
  | mem a b => exact fun x => (h.mem _ _).symm
  | pred a => exact fun x => (h.pred _).symm
  | imp φ ψ a b => exact fun x => imp_congr (a x) (b x)
  | all φ a =>
    intro x
    refine (h.bij.2.forall).trans (forall_congr' fun y => (iff_of_eq (congrArg (Sat T φ) (funext fun i => ?_))).trans (a (Fin.snoc x y)))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]

theorem Elementary.comp {S T U : Str.{v}} {j : S.M → T.M} {k : T.M → U.M} (h : Elementary k) (h' : Elementary j) : Elementary (S := S) (T := U) fun x => k (j x) :=
  fun n φ x => (h n φ _).trans (h' n φ x)

/-! ### Iterations -/

section Iter
variable {S₀ : Str.{v}} {K₀ : S₀.M} {W : Type w} [LinearOrder W]

/-- The same system in the library; k are the seeds. -/
def toD (D : System S₀ W) (k : ∀ {a b : W}, a ⋖ b → (D.S b).M) : IterData (lib S₀) W where
  S a := lib (D.S a)
  map h := D.map h
  j₀ a := D.start a
  pt h := k h

theorem iter_to {D : System S₀ W} (h : IsIteration K₀ D) : ∃ k : ∀ {a b : W}, a ⋖ b → (D.S b).M, IsIter (S₀ := lib S₀) K₀ (toD D k) := by
  choose ev k u using @IsIteration.succ _ _ _ _ _ h
  exact ⟨fun {a b} l => k l, {
    map_refl := h.map_refl
    map_trans := h.map_trans
    map_j₀ := h.map_start
    zero := fun a m => ⟨(h.zero a m).bij, (h.zero a m).mem, (h.zero a m).pred⟩
    succ := fun l => ⟨_, ult_to (u l)⟩
    lim_onto := fun b m n => h.lim_onto b ⟨m, n⟩
    lim_eq := fun b m n => h.lim_eq b ⟨m, n⟩
    lim_mem := fun b m n => h.lim_mem b ⟨m, n⟩
    lim_big := fun b m n => h.lim_pred b ⟨m, n⟩ }⟩

/-- The system of a system in the library. -/
def ofD (D : IterData (lib S₀) W) : System S₀ W where
  S a := ⟨(D.S a).M, (D.S a).E, (D.S a).P⟩
  map h := D.map h
  start a := D.j₀ a

theorem iter_of {D : IterData (lib S₀) W} (h : IsIter (S₀ := lib S₀) K₀ D) : IsIteration K₀ (ofD D) where
  map_refl := h.map_refl
  map_trans := h.map_trans
  map_start := h.map_j₀
  zero a m := ⟨(h.zero a m).1, (h.zero a m).2.1, (h.zero a m).2.2⟩
  succ {a b} l := by
    obtain ⟨ev, u⟩ := h.succ l
    obtain ⟨ev', u'⟩ := ult_of (S := (ofD D).S a) (T := (ofD D).S b) u
    exact ⟨ev', _, u'⟩
  lim_onto b m := h.lim_onto b m.1 m.2
  lim_eq b m := h.lim_eq b m.1 m.2
  lim_mem b m := h.lim_mem b m.1 m.2
  lim_pred b m := h.lim_big b m.1 m.2

theorem IsIso.trans {S T U : Str.{v}} {j : S.M → T.M} {k : T.M → U.M} (h : IsIso j) (h' : IsIso k) : IsIso (S := S) (T := U) fun x => k (j x) :=
  ⟨h'.bij.comp h.bij, fun x y => (h.mem x y).trans (h'.mem _ _), fun x => (h.pred x).trans (h'.pred _)⟩

/-- **Uniqueness of iterates**, with the maps. -/
theorem iterates_unique : IteratesUnique.{v, w} := by
  intro S₀ K₀ W _ _ N N' j j' ⟨D, h, i, hi, ei⟩ ⟨D', h', i', hi', ei'⟩
  obtain ⟨k, u⟩ := iter_to h
  obtain ⟨k', u'⟩ := iter_to h'
  obtain ⟨e, -, e2, -⟩ := iter_unique u u'
  obtain ⟨r, hr⟩ := iso_to hi
  refine ⟨_, (iso_of (S := N) (T := D.S ⊤) r.symm).trans ((iso_of (S := D.S ⊤) (T := D'.S ⊤) (e ⊤)).trans hi'), fun x => ?_⟩
  have : r.symm.e (j x) = D.start ⊤ x := by
    change r.e.symm _ = _
    rw [← ei, ← hr, r.e.symm_apply_apply]
  change i' ((e ⊤).e (r.symm.e (j x))) = _
  rw [this]
  exact (congrArg i' (e2 ⊤ x)).trans (ei' x)

/-- An isomorphic structure is an iterate too. -/
theorem IsIterate.iso {N N' : Str.{v}} {j : S₀.M → N.M} (h : IsIterate K₀ W N j) {i : N.M → N'.M} (hi : IsIso i) : IsIterate K₀ W N' fun x => i (j x) := by
  obtain ⟨D, h, r, hr, e⟩ := h
  exact ⟨D, h, _, hr.trans hi, fun x => congrArg i (e x)⟩

end Iter

/-! ### The iterates of a level -/

section Level
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (W : Type u) [LinearOrder W]

/-- The iterate of the library along W. -/
def sit : Str.{u+1} := ⟨SIter hE H W, SIter.mem hE H W, SIter.big hE H W⟩

/-- **It is an iterate in the plain sense**, for every linear order W. -/
theorem sit_iterate : IsIterate (S₀ := on (Lev V (typeLT A)) V) (kapL c V hE) W (sit hE H W) (SIter.cst hE H W) := by
  obtain ⟨i, hi⟩ := MainCoitPart.iso_of_surj hE H (I := W) (J := Iio (⊤ : WithTop W)) (σ := fun i => ⟨(i : WithTop W), WithTop.coe_lt_top i⟩)
    (fun _ _ k => WithTop.coe_lt_coe.mpr k) fun j => by
      obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp (show j.1 < ⊤ from j.2).ne
      exact ⟨i, Subtype.ext hi⟩
  let D : System (on (Lev V (typeLT A)) V) (WithTop W) := ofD (siterD hE H (WithTop W))
  refine ⟨D, iter_of (MainCoitPart.siter_isIter hE H (WithTop W)), i.symm.e, iso_of (S := D.S ⊤) (T := sit hE H W) i.symm, fun x => ?_⟩
  change i.e.symm _ = _
  rw [Equiv.symm_apply_eq, hi]
  rfl

/-- Along a well-order each iterate is isomorphic to it. -/
theorem iterate_siter [WellFoundedLT W] {N : Str.{u+1}} {j : Lev V (typeLT A) → N.M}
    (h : IsIterate (S₀ := on (Lev V (typeLT A)) V) (kapL c V hE) W N j) :
    ∃ i : Iso (siterS hE H W) (lib N), ∀ x, i.e (SIter.cst hE H W x) = j x := by
  obtain ⟨i, hi, e⟩ := iterates_unique _ _ W _ _ _ _ (sit_iterate hE H W) h
  obtain ⟨r, hr⟩ := iso_to hi
  exact ⟨r, fun x => (hr _).trans (e x)⟩

end Level
end LogicUnity.CrossRepo.PlainMeas

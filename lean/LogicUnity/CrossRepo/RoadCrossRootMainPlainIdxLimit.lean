import LogicUnity.CrossRepo.RoadCrossRootMainPlainIdxMap

/-!
# Iterates along finite orders give iterates along all orders

`exist_finite`: the statement `ExistFinite`, for every structure S₀. The iterate along W is the limit of the iterates along the finite parts of W, with the index maps between them.
-/

namespace LogicUnity.CrossRepo.PlainMeas

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- s = {x, y} and pairs. -/
theorem pair_two {S : Str.{v}} {p x y : S.M} : S.Pair p x y ↔ ∃ a b, S.Two p a b ∧ S.Two a x x ∧ S.Two b x y :=
  exists_congr fun a => exists_congr fun b => and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun z => by rw [or_self]

/-- A family of iterates along the finite parts of W, whose index maps keep s = {x, y}. -/
structure LimFamily {S₀ : Str.{v}} (K₀ : S₀.M) (W : Type v) [LinearOrder W] where
  N : Finset W → Str.{v}
  j : ∀ F, S₀.M → (N F).M
  k : ∀ F : Finset W, F → (N F).M
  at_ : ∀ F : Finset W, IsIterateAt K₀ F (N F) (j F) (k F)
  two : ∀ {F G : Finset W} (h : F ⊆ G) (i : (N F).M → (N G).M), IsIndexMap K₀ (j F) (k F) (j G) (k G) (fun a => ⟨a.1, h a.2⟩) i →
    ∀ s x y, (N F).Two s x y → (N G).Two (i s) (i x) (i y)

namespace LimFamily
variable {S₀ : Str.{v}} {K₀ : S₀.M} {W : Type v} [LinearOrder W] (Φ : LimFamily K₀ W)

theorem mono {F G : Finset W} (h : F ⊆ G) : StrictMono fun a : F => (⟨a.1, h a.2⟩ : G) := fun _ _ l => l

/-- The index map of an inclusion. -/
noncomputable def i {F G : Finset W} (h : F ⊆ G) : (Φ.N F).M → (Φ.N G).M := ((Φ.at_ F).exists_index (mono h) (Φ.at_ G)).choose
theorem i_spec {F G : Finset W} (h : F ⊆ G) : IsIndexMap K₀ (Φ.j F) (Φ.k F) (Φ.j G) (Φ.k G) (fun a => ⟨a.1, h a.2⟩) (Φ.i h) :=
  ((Φ.at_ F).exists_index (mono h) (Φ.at_ G)).choose_spec
theorem i_emb {F G : Finset W} (h : F ⊆ G) : Embeds (S := Φ.N F) (T := Φ.N G) (Φ.i h) := (Φ.i_spec h).embeds (mono h) (Φ.at_ F) (Φ.at_ G)
theorem i_refl {F : Finset W} (h : F ⊆ F) (x : (Φ.N F).M) : Φ.i h x = x :=
  congrFun ((Φ.i_spec h).unique IsIndexMap.refl (Φ.at_ F) (Φ.at_ F)) x
theorem i_comp {F G H : Finset W} (h : F ⊆ G) (h' : G ⊆ H) (x : (Φ.N F).M) : Φ.i h' (Φ.i h x) = Φ.i (h.trans h') x :=
  congrFun (((Φ.i_spec h).comp (Φ.i_spec h')).unique (Φ.i_spec (h.trans h')) (Φ.at_ F) (Φ.at_ H)) x

/-- Two elements are the same if they become equal. -/
def rel : Setoid (Σ F, (Φ.N F).M) where
  r p q := ∃ (H : Finset W) (h : p.1 ⊆ H) (h' : q.1 ⊆ H), Φ.i h p.2 = Φ.i h' q.2
  iseqv := by
    classical
    refine ⟨fun p => ⟨p.1, subset_rfl, subset_rfl, rfl⟩, fun ⟨H, h, h', e⟩ => ⟨H, h', h, e.symm⟩, ?_⟩
    rintro p q r ⟨H, h, h', e⟩ ⟨G, g, g', e'⟩
    refine ⟨H ∪ G, h.trans Finset.subset_union_left, g'.trans Finset.subset_union_right, ?_⟩
    rw [← Φ.i_comp h Finset.subset_union_left, e, Φ.i_comp, ← Φ.i_comp g' Finset.subset_union_right, ← e', Φ.i_comp]

/-- The elements of the limit. -/
def L : Type v := Quotient Φ.rel
def cls (F : Finset W) (x : (Φ.N F).M) : Φ.L := Quotient.mk Φ.rel ⟨F, x⟩

theorem cls_i {F G : Finset W} (h : F ⊆ G) (x : (Φ.N F).M) : Φ.cls G (Φ.i h x) = Φ.cls F x := by
  refine Quotient.sound ⟨G, subset_rfl, h, ?_⟩
  exact Φ.i_refl _ _

theorem cls_inj {F : Finset W} {x y : (Φ.N F).M} : Φ.cls F x = Φ.cls F y ↔ x = y :=
  ⟨fun e => by obtain ⟨H, h, h', e⟩ := Quotient.exact e; exact (Φ.i_emb h).inj e, fun e => e ▸ rfl⟩

theorem exists_cls (p : Φ.L) : ∃ F x, Φ.cls F x = p := by
  obtain ⟨⟨F, x⟩, e⟩ := Quotient.exists_rep p; exact ⟨F, x, e⟩

/-- An element of the limit comes from each larger stage. -/
theorem exists_up (p : Φ.L) : ∃ F, ∀ G, F ⊆ G → ∃ x, Φ.cls G x = p := by
  obtain ⟨F, x, rfl⟩ := Φ.exists_cls p
  exact ⟨F, fun G h => ⟨Φ.i h x, Φ.cls_i h x⟩⟩

/-- The limit. -/
def lim : Str.{v} := ⟨Φ.L, fun p q => ∃ F x y, Φ.cls F x = p ∧ Φ.cls F y = q ∧ (Φ.N F).E x y, fun p => ∃ F x, Φ.cls F x = p ∧ (Φ.N F).P x⟩

theorem cls_E {F : Finset W} {x y : (Φ.N F).M} : Φ.lim.E (Φ.cls F x) (Φ.cls F y) ↔ (Φ.N F).E x y := by
  classical
  refine ⟨fun ⟨G, x', y', e1, e2, h⟩ => ?_, fun h => ⟨F, x, y, rfl, rfl, h⟩⟩
  have f : F ⊆ F ∪ G := Finset.subset_union_left
  have g : G ⊆ F ∪ G := Finset.subset_union_right
  rw [← Φ.cls_i f, ← Φ.cls_i g, cls_inj] at e1 e2
  rw [(Φ.i_emb f).mem, ← e1, ← e2, ← (Φ.i_emb g).mem]; exact h

theorem cls_P {F : Finset W} {x : (Φ.N F).M} : Φ.lim.P (Φ.cls F x) ↔ (Φ.N F).P x := by
  classical
  refine ⟨fun ⟨G, x', e1, h⟩ => ?_, fun h => ⟨F, x, rfl, h⟩⟩
  have f : F ⊆ F ∪ G := Finset.subset_union_left
  have g : G ⊆ F ∪ G := Finset.subset_union_right
  rw [← Φ.cls_i f, ← Φ.cls_i g, cls_inj] at e1
  rw [(Φ.i_emb f).pred, ← e1, ← (Φ.i_emb g).pred]; exact h

theorem two_up {F : Finset W} {s x y : (Φ.N F).M} (h : (Φ.N F).Two s x y) : Φ.lim.Two (Φ.cls F s) (Φ.cls F x) (Φ.cls F y) := by
  classical
  intro z
  obtain ⟨G, hz⟩ := Φ.exists_up z
  have f : F ⊆ F ∪ G := Finset.subset_union_left
  obtain ⟨z, rfl⟩ := hz (F ∪ G) Finset.subset_union_right
  rw [← Φ.cls_i f, ← Φ.cls_i f x, ← Φ.cls_i f y]
  exact Φ.cls_E.trans ((Φ.two f _ (Φ.i_spec f) s x y h z).trans (or_congr Φ.cls_inj.symm Φ.cls_inj.symm))

theorem two_down {F : Finset W} {s x y : (Φ.N F).M} (h : Φ.lim.Two (Φ.cls F s) (Φ.cls F x) (Φ.cls F y)) : (Φ.N F).Two s x y := fun z => by
  exact Φ.cls_E.symm.trans ((h (Φ.cls F z)).trans (or_congr Φ.cls_inj Φ.cls_inj))

theorem val_up {F : Finset W} {f x y : (Φ.N F).M} (h : (Φ.N F).Val f x y) : Φ.lim.Val (Φ.cls F f) (Φ.cls F x) (Φ.cls F y) := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨a, b, h1, h2, h3⟩ := pair_two.mp h
  exact ⟨Φ.cls F p, Φ.cls_E.mpr hp, pair_two.mpr ⟨_, _, Φ.two_up h1, Φ.two_up h2, Φ.two_up h3⟩⟩

theorem valN_up {F : Finset W} {n : ℕ} {f y : (Φ.N F).M} {x : Fin n → (Φ.N F).M} (h : (Φ.N F).ValN f x y) : Φ.lim.ValN (Φ.cls F f) (fun l => Φ.cls F (x l)) (Φ.cls F y) := by
  induction n generalizing y with
  | zero => exact congrArg (Φ.cls F) h
  | succ n ih => obtain ⟨g, h1, h2⟩ := h; exact ⟨Φ.cls F g, ih h1, Φ.val_up h2⟩

/-- A value in the limit is a value at some stage. -/
theorem val_down {F : Finset W} {f x : (Φ.N F).M} {y : Φ.L} (h : Φ.lim.Val (Φ.cls F f) (Φ.cls F x) y) :
    ∃ (G : Finset W) (g : F ⊆ G) (y' : (Φ.N G).M), Φ.cls G y' = y ∧ (Φ.N G).Val (Φ.i g f) (Φ.i g x) y' := by
  classical
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨a, b, h1, h2, h3⟩ := pair_two.mp h
  obtain ⟨F1, u1⟩ := Φ.exists_up p
  obtain ⟨F2, u2⟩ := Φ.exists_up a
  obtain ⟨F3, u3⟩ := Φ.exists_up b
  obtain ⟨F4, u4⟩ := Φ.exists_up y
  let G := F ∪ (F1 ∪ (F2 ∪ (F3 ∪ F4)))
  have g : F ⊆ G := Finset.subset_union_left
  obtain ⟨p, rfl⟩ := u1 G (by intro z hz; simp only [G, Finset.mem_union]; tauto)
  obtain ⟨a, rfl⟩ := u2 G (by intro z hz; simp only [G, Finset.mem_union]; tauto)
  obtain ⟨b, rfl⟩ := u3 G (by intro z hz; simp only [G, Finset.mem_union]; tauto)
  obtain ⟨y, rfl⟩ := u4 G (by intro z hz; simp only [G, Finset.mem_union]; tauto)
  rw [← Φ.cls_i g] at hp h2 h3
  exact ⟨G, g, y, rfl, p, Φ.cls_E.mp hp, pair_two.mpr ⟨a, b, Φ.two_down h1, Φ.two_down h2, Φ.two_down h3⟩⟩

theorem val_i {F G : Finset W} (g : F ⊆ G) {f x y : (Φ.N F).M} (h : (Φ.N F).Val f x y) : (Φ.N G).Val (Φ.i g f) (Φ.i g x) (Φ.i g y) := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨a, b, h1, h2, h3⟩ := pair_two.mp h
  have t := Φ.two g _ (Φ.i_spec g)
  exact ⟨_, ((Φ.i_emb g).mem _ _).mp hp, pair_two.mpr ⟨_, _, t _ _ _ h1, t _ _ _ h2, t _ _ _ h3⟩⟩

theorem valN_i {F G : Finset W} (g : F ⊆ G) {n : ℕ} {f y : (Φ.N F).M} {x : Fin n → (Φ.N F).M} (h : (Φ.N F).ValN f x y) :
    (Φ.N G).ValN (Φ.i g f) (fun l => Φ.i g (x l)) (Φ.i g y) := by
  induction n generalizing y with
  | zero => exact congrArg (Φ.i g) h
  | succ n ih => obtain ⟨z, h1, h2⟩ := h; exact ⟨_, ih h1, Φ.val_i g h2⟩

theorem valN_down {F : Finset W} {n : ℕ} {f : (Φ.N F).M} {x : Fin n → (Φ.N F).M} {y : Φ.L} (h : Φ.lim.ValN (Φ.cls F f) (fun l => Φ.cls F (x l)) y) :
    ∃ (G : Finset W) (g : F ⊆ G) (y' : (Φ.N G).M), Φ.cls G y' = y ∧ (Φ.N G).ValN (Φ.i g f) (fun l => Φ.i g (x l)) y' := by
  induction n generalizing y with
  | zero => exact ⟨F, subset_rfl, f, h, Φ.i_refl _ _⟩
  | succ n ih =>
    obtain ⟨z, h1, h2⟩ := h
    obtain ⟨G, g, z, rfl, k1⟩ := ih h1
    have h2 : Φ.lim.Val (Φ.cls G z) (Φ.cls F (x (Fin.last n))) y := h2
    rw [← Φ.cls_i g] at h2
    obtain ⟨H, h, y', e, h2⟩ := Φ.val_down h2
    refine ⟨H, g.trans h, y', e, Φ.i h z, ?_, by rw [Φ.i_comp g h] at h2; exact h2⟩
    have := Φ.valN_i h k1
    simpa only [Φ.i_comp] using this

/-! ### The limit is an iterate -/

/-- The map from S₀ and the points. -/
def jL (x : S₀.M) : Φ.L := Φ.cls ∅ (Φ.j ∅ x)
def kL (a : W) : Φ.L := Φ.cls {a} (Φ.k {a} ⟨a, Finset.mem_singleton_self a⟩)

theorem jL_eq (F : Finset W) (x : S₀.M) : Φ.jL x = Φ.cls F (Φ.j F x) := by
  rw [jL, ← Φ.cls_i (Finset.empty_subset F), (Φ.i_spec _).start]
theorem kL_eq (F : Finset W) (a : F) : Φ.kL a.1 = Φ.cls F (Φ.k F a) := by
  have h : {a.1} ⊆ F := Finset.singleton_subset_iff.mpr a.2
  rw [kL, ← Φ.cls_i h, (Φ.i_spec h).point (Φ.at_ _) (Φ.at_ _)]

theorem up {F : Finset W} {n : ℕ} {f : S₀.M} {b : Fin n → F} {y : (Φ.N F).M} (h : (Φ.N F).ValN (Φ.j F f) (fun l => Φ.k F (b l)) y) :
    Φ.lim.ValN (Φ.jL f) (fun l => Φ.kL (b l).1) (Φ.cls F y) := by
  have := Φ.valN_up h
  simpa only [← Φ.jL_eq, ← Φ.kL_eq] using this

theorem down {F : Finset W} {n : ℕ} {f : S₀.M} {b : Fin n → F} {y : Φ.L} (hf : S₀.FunN n f K₀) (h : Φ.lim.ValN (Φ.jL f) (fun l => Φ.kL (b l).1) y) :
    ∃ y', Φ.cls F y' = y ∧ (Φ.N F).ValN (Φ.j F f) (fun l => Φ.k F (b l)) y' := by
  simp only [Φ.jL_eq F, Φ.kL_eq F] at h
  obtain ⟨G, g, y', e, h⟩ := Φ.valN_down h
  obtain ⟨z, hz⟩ := (Φ.at_ F).value n f b hf
  refine ⟨z, ?_, hz⟩
  have : Φ.i g z = y' := by
    refine (Φ.at_ G).one hf (Φ.i_spec g n f b z hf hz) ?_
    simpa only [(Φ.i_spec g).start, (Φ.i_spec g).point (Φ.at_ _) (Φ.at_ _)] using h
  rw [← e, ← this, Φ.cls_i]

theorem lim_at : IsIterateAt K₀ W Φ.lim Φ.jL Φ.kL := by
  classical
  have im {n : ℕ} (b : Fin n → W) : ∃ (F : Finset W) (b' : Fin n → F), b = fun l => (b' l).1 :=
    ⟨Finset.univ.image b, fun l => ⟨b l, Finset.mem_image_of_mem b (Finset.mem_univ l)⟩, rfl⟩
  constructor
  · intro n f b hf
    obtain ⟨F, b, rfl⟩ := im b
    obtain ⟨y, hy⟩ := (Φ.at_ F).value n f b hf
    exact ⟨_, Φ.up hy⟩
  · intro y
    obtain ⟨F, y, rfl⟩ := Φ.exists_cls y
    obtain ⟨n, f, b, hf, hy⟩ := (Φ.at_ F).onto y
    exact ⟨n, f, fun l => (b l).1, hf, Φ.up hy⟩
  · obtain ⟨f, hf, ef, -⟩ := (Φ.at_ ∅).ident
    refine ⟨f, hf, ef, fun a => ?_⟩
    have := (Φ.at_ {a}).ident_all hf ef ⟨a, Finset.mem_singleton_self a⟩
    exact valN_one.mp (Φ.up (b := fun _ : Fin 1 => ⟨a, Finset.mem_singleton_self a⟩) (valN_one.mpr this))
  · intro n p q a d e f g y z ha hf hg hy hz
    obtain ⟨F, a, rfl⟩ := im a
    obtain ⟨y, rfl, hy'⟩ := Φ.down (b := fun l => a (d l)) hf hy
    obtain ⟨z, rfl, hz'⟩ := Φ.down (b := fun l => a (e l)) hg hz
    exact Φ.cls_inj.trans ((Φ.at_ F).eq n p q a d e f g y z ha hf hg hy' hz')
  · intro n p q a d e f g y z ha hf hg hy hz
    obtain ⟨F, a, rfl⟩ := im a
    obtain ⟨y, rfl, hy'⟩ := Φ.down (b := fun l => a (d l)) hf hy
    obtain ⟨z, rfl, hz'⟩ := Φ.down (b := fun l => a (e l)) hg hz
    exact Φ.cls_E.trans ((Φ.at_ F).mem n p q a d e f g y z ha hf hg hy' hz')
  · intro n p a d f y ha hf hy
    obtain ⟨F, a, rfl⟩ := im a
    obtain ⟨y, rfl, hy'⟩ := Φ.down (b := fun l => a (d l)) hf hy
    exact Φ.cls_P.trans ((Φ.at_ F).pred n p a d f y ha hf hy')
end LimFamily

theorem exist_finite : ExistFinite.{v} := by
  intro S₀ K₀ ex two W _
  let e (F : Finset W) : F ≃o Fin F.card := (F.orderIsoOfFin rfl).symm
  choose N j k h using ex
  refine ⟨_, _, _, (LimFamily.mk (K₀ := K₀) (W := W) (fun F => N F.card) (fun F => j F.card) (fun F a => k F.card (e F a)) (fun F => (h F.card).reindex (e F)) ?_).lim_at⟩
  intro F G g i hi
  refine two F.card G.card (fun x => e G ⟨((e F).symm x).1, g ((e F).symm x).2⟩) _ _ _ _ _ _ i (fun x y l => ?_) (h _) (h _) fun n f b y hf hy => ?_
  · exact (e G).strictMono ((e F).symm.strictMono l)
  · have := hi n f (fun l => (e F).symm (b l)) y hf (by simpa only [OrderIso.apply_symm_apply] using hy)
    exact this

end LogicUnity.CrossRepo.PlainMeas

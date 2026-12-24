import LogicUnity.CrossRepo.RoadCrossRootMainPlainIdx
import LogicUnity.CrossRepo.RoadCrossRootMainPlainIterUnique

/-!
# Maps of the index order, for every structure S₀

`index_maps`, `index_compose`, `index_aut`, `system_maps`, `not_in_range`: the statements of `RoadCrossRootMainPlainIdx` with these names. `IsIndexMap.square`: isomorphic iterates have the
same index maps. `IsIterateAt.reindex`: isomorphic index orders. `self_empty`: the empty order. `wf_of_countable`: an iterate is well-founded if along each countable part of W there is a well-founded iterate.
-/

namespace LogicUnity.CrossRepo.PlainMeas

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w w' w''

section Index
variable {S₀ : Str.{v}} {K₀ : S₀.M} {W : Type w} {W' : Type w'} {W'' : Type w''} [LinearOrder W] [LinearOrder W'] [LinearOrder W''] {N N' N'' : Str.{v}}
  {j : S₀.M → N.M} {k : W → N.M} {j' : S₀.M → N'.M} {k' : W' → N'.M} {j'' : S₀.M → N''.M} {k'' : W'' → N''.M} {σ : W → W'} {τ : W' → W''}

/-- y is the value of a function at some points, y' the value of the same function at the images of the points. -/
def SameAt (K₀ : S₀.M) (j : S₀.M → N.M) (k : W → N.M) (j' : S₀.M → N'.M) (k' : W' → N'.M) (σ : W → W') (y : N.M) (y' : N'.M) : Prop :=
  ∃ (n : ℕ) (f : S₀.M) (b : Fin n → W), S₀.FunN n f K₀ ∧ N.ValN (j f) (fun l => k (b l)) y ∧ N'.ValN (j' f) (fun l => k' (σ (b l))) y'

theorem SameAt.cong (hσ : StrictMono σ) (h : IsIterateAt K₀ W N j k) (h' : IsIterateAt K₀ W' N' j' k') {y z : N.M} {y' z' : N'.M}
    (r : SameAt K₀ j k j' k' σ y y') (s : SameAt K₀ j k j' k' σ z z') : (y = z ↔ y' = z') ∧ (N.E y z ↔ N'.E y' z') ∧ (N.P y ↔ N'.P y') := by
  obtain ⟨p, f, b, hf, h1, h2⟩ := r
  obtain ⟨q, g, b', hg, h3, h4⟩ := s
  obtain ⟨n, a, d, e, ha, rfl, rfl⟩ := common_tuple b b'
  have ha' : StrictMono (σ ∘ a) := hσ.comp ha
  exact ⟨(h.eq n p q a d e f g y z ha hf hg h1 h3).trans (h'.eq n p q (σ ∘ a) d e f g y' z' ha' hf hg h2 h4).symm,
    (h.mem n p q a d e f g y z ha hf hg h1 h3).trans (h'.mem n p q (σ ∘ a) d e f g y' z' ha' hf hg h2 h4).symm,
    (h.pred n p a d f y ha hf h1).trans (h'.pred n p (σ ∘ a) d f y' ha' hf h2).symm⟩

theorem IsIterateAt.exists_index (hσ : StrictMono σ) (h : IsIterateAt K₀ W N j k) (h' : IsIterateAt K₀ W' N' j' k') : ∃ i, IsIndexMap K₀ j k j' k' σ i := by
  have tot (y : N.M) : ∃ y', SameAt K₀ j k j' k' σ y y' := by
    obtain ⟨n, f, b, hf, hy⟩ := h.onto y
    obtain ⟨y', hy'⟩ := h'.value n f (fun l => σ (b l)) hf
    exact ⟨y', n, f, b, hf, hy, hy'⟩
  choose i hi using tot
  refine ⟨i, fun n f b y hf hy => ?_⟩
  obtain ⟨y', hy'⟩ := h'.value n f (fun l => σ (b l)) hf
  rw [(SameAt.cong hσ h h' (hi y) ⟨n, f, b, hf, hy, hy'⟩).1.mp rfl]; exact hy'

theorem IsIndexMap.same {i : N.M → N'.M} (hi : IsIndexMap K₀ j k j' k' σ i) (h : IsIterateAt K₀ W N j k) (y : N.M) : SameAt K₀ j k j' k' σ y (i y) := by
  obtain ⟨n, f, b, hf, hy⟩ := h.onto y
  exact ⟨n, f, b, hf, hy, hi n f b y hf hy⟩

theorem IsIndexMap.unique {i i' : N.M → N'.M} (hi : IsIndexMap K₀ j k j' k' σ i) (hi' : IsIndexMap K₀ j k j' k' σ i') (h : IsIterateAt K₀ W N j k)
    (h' : IsIterateAt K₀ W' N' j' k') : i = i' := funext fun y => by
  obtain ⟨n, f, b, hf, hy⟩ := h.onto y
  exact h'.one hf (hi n f b y hf hy) (hi' n f b y hf hy)

theorem IsIndexMap.embeds {i : N.M → N'.M} (hi : IsIndexMap K₀ j k j' k' σ i) (hσ : StrictMono σ) (h : IsIterateAt K₀ W N j k) (h' : IsIterateAt K₀ W' N' j' k') :
    Embeds (S := N) (T := N') i :=
  ⟨fun y z e => (SameAt.cong hσ h h' (hi.same h y) (hi.same h z)).1.mpr e, fun y z => (SameAt.cong hσ h h' (hi.same h y) (hi.same h z)).2.1,
    fun y => (SameAt.cong hσ h h' (hi.same h y) (hi.same h y)).2.2⟩

theorem IsIndexMap.start {i : N.M → N'.M} (hi : IsIndexMap K₀ j k j' k' σ i) (x : S₀.M) : i (j x) = j' x := (hi 0 x Fin.elim0 (j x) trivial rfl).symm

theorem IsIndexMap.point {i : N.M → N'.M} (hi : IsIndexMap K₀ j k j' k' σ i) (h : IsIterateAt K₀ W N j k) (h' : IsIterateAt K₀ W' N' j' k') (a : W) : i (k a) = k' (σ a) := by
  obtain ⟨f, hf, ef, kf⟩ := h.ident
  exact h'.one (b := fun _ : Fin 1 => σ a) (funN_one hf) (hi 1 f (fun _ => a) (k a) (funN_one hf) (valN_one.mpr (kf a))) (valN_one.mpr (h'.ident_all hf ef (σ a)))

theorem IsIndexMap.refl : IsIndexMap K₀ j k j k id (fun x => x) := fun _ _ _ _ _ h => h

theorem IsIndexMap.comp {i : N.M → N'.M} {i' : N'.M → N''.M} (hi : IsIndexMap K₀ j k j' k' σ i) (hi' : IsIndexMap K₀ j' k' j'' k'' τ i') :
    IsIndexMap K₀ j k j'' k'' (τ ∘ σ) fun x => i' (i x) := fun n f b y hf hy => hi' n f (fun l => σ (b l)) (i y) hf (hi n f b y hf hy)

theorem IsIndexMap.iso {i : N.M → N'.M} (hi : IsIndexMap K₀ j k j' k' σ i) (hσ : StrictMono σ) (hs : Function.Surjective σ) (h : IsIterateAt K₀ W N j k)
    (h' : IsIterateAt K₀ W' N' j' k') : IsIso (S := N) (T := N') i := by
  have e := hi.embeds hσ h h'
  refine ⟨⟨e.inj, fun y' => ?_⟩, e.mem, e.pred⟩
  obtain ⟨n, f, b, hf, hy'⟩ := h'.onto y'
  choose b₀ hb using fun l => hs (b l)
  obtain rfl : (fun l => σ (b₀ l)) = b := funext hb
  obtain ⟨y, hy⟩ := h.value n f b₀ hf
  exact ⟨y, h'.one hf (hi n f b₀ y hf hy) hy'⟩

/-- An isomorphism that respects the maps and the points is the index map of the identity. -/
theorem index_of_iso {k₁ : W → N'.M} {i : N.M → N'.M} (hi : IsIso (S := N) (T := N') i) (e1 : ∀ x, i (j x) = j' x) (e2 : ∀ a, i (k a) = k₁ a) :
    IsIndexMap K₀ j k j' k₁ id i := fun n f b y _ hy => by
  have := (hi.valN _ _ _).mpr hy
  simpa only [e1, e2, id_eq] using this

/-- **Isomorphic index orders.** -/
theorem IsIterateAt.reindex (h : IsIterateAt K₀ W N j k) (e : W' ≃o W) : IsIterateAt K₀ W' N j fun a => k (e a) where
  value n f b hf := h.value n f (fun l => e (b l)) hf
  onto y := by
    obtain ⟨n, f, b, hf, hy⟩ := h.onto y
    exact ⟨n, f, fun l => e.symm (b l), hf, by simpa only [e.apply_symm_apply] using hy⟩
  ident := by obtain ⟨f, h1, h2, h3⟩ := h.ident; exact ⟨f, h1, h2, fun a => h3 (e a)⟩
  eq n p q a d d' f g y z ha := h.eq n p q (fun l => e (a l)) d d' f g y z (e.strictMono.comp ha)
  mem n p q a d d' f g y z ha := h.mem n p q (fun l => e (a l)) d d' f g y z (e.strictMono.comp ha)
  pred n p a d f y ha := h.pred n p (fun l => e (a l)) d f y (e.strictMono.comp ha)

/-- **Isomorphic iterates have the same index maps**: the square commutes. -/
theorem IsIndexMap.square {M M' : Str.{v}} {l : S₀.M → M.M} {p : W → M.M} {l' : S₀.M → M'.M} {p' : W' → M'.M} (h : IsIterateAt K₀ W N j k)
    (g' : IsIterateAt K₀ W' M' l' p') {i : N.M → N'.M} {m : M.M → M'.M} {r : N.M → M.M} {r' : N'.M → M'.M} (hi : IsIndexMap K₀ j k j' k' σ i)
    (hm : IsIndexMap K₀ l p l' p' σ m) (hr : IsIndexMap K₀ j k l p _root_.id r) (hr' : IsIndexMap K₀ j' k' l' p' _root_.id r') (x : N.M) : r' (i x) = m (r x) :=
  congrFun ((hi.comp hr').unique (hr.comp hm) h g') x

/-- If S₀ has some iterate, then S₀ is its own iterate along the empty order. -/
theorem self_empty (h : IsIterateAt K₀ W N j k) : IsIterateAt K₀ PEmpty.{w'+1} S₀ (fun x => x) PEmpty.elim where
  value n f b hf := by
    cases n with
    | zero => exact ⟨f, rfl⟩
    | succ n => exact (b 0).elim
  onto y := ⟨0, y, Fin.elim0, trivial, rfl⟩
  ident := by obtain ⟨f, h1, h2, -⟩ := h.ident; exact ⟨f, h1, h2, fun a => a.elim⟩
  eq n p q a d e f g y z _ _ _ hy hz := by
    cases n with
    | succ n => exact (a 0).elim
    | zero =>
      cases p with
      | succ p => exact (d 0).elim0
      | zero =>
        cases q with
        | succ q => exact (e 0).elim0
        | zero => exact ⟨fun h => ⟨y, z, hy, hz, h⟩, fun ⟨_, _, h1, h2, h3⟩ => (Eq.symm hy).trans (h1.trans (h3.trans ((Eq.symm h2).trans hz)))⟩
  mem n p q a d e f g y z _ _ _ hy hz := by
    cases n with
    | succ n => exact (a 0).elim
    | zero =>
      cases p with
      | succ p => exact (d 0).elim0
      | zero =>
        cases q with
        | succ q => exact (e 0).elim0
        | zero =>
          refine ⟨fun h => ⟨y, z, hy, hz, h⟩, fun ⟨y', z', h1, h2, h3⟩ => ?_⟩
          rw [show y = y' from (Eq.symm hy).trans h1, show z = z' from (Eq.symm hz).trans h2]; exact h3
  pred n p a d f y _ _ hy := by
    cases n with
    | succ n => exact (a 0).elim
    | zero =>
      cases p with
      | succ p => exact (d 0).elim0
      | zero =>
        refine ⟨fun h => ⟨y, hy, h⟩, fun ⟨y', h1, h3⟩ => ?_⟩
        rw [show y = y' from (Eq.symm hy).trans h1]; exact h3

/-- **Countable parts of W**: if along each countable part there is a well-founded iterate, then N is well-founded. -/
theorem wf_of_countable (h : IsIterateAt K₀ W N j k)
    (hA : ∀ A : Set W, A.Countable → ∃ (M : Str.{v}) (l : S₀.M → M.M) (p : A → M.M), IsIterateAt K₀ A M l p ∧ WellFounded M.E) : WellFounded N.E := by
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨g, hg⟩ => ?_⟩
  choose n f b hf hy using fun m => h.onto (g m)
  let A : Set W := ⋃ m, Set.range (b m)
  obtain ⟨M, l, p, hM, wf⟩ := hA A (Set.countable_iUnion fun m => Set.countable_range _)
  let b' (m : ℕ) (x : Fin (n m)) : A := ⟨b m x, Set.mem_iUnion.mpr ⟨m, x, rfl⟩⟩
  have mono : StrictMono ((↑) : A → W) := fun _ _ l => l
  obtain ⟨i, hi⟩ := hM.exists_index mono h
  choose z hz using fun m => hM.value (n m) (f m) (b' m) (hf m)
  have e (m) : i (z m) = g m := h.one (hf m) (hi (n m) (f m) (b' m) (z m) (hf m) (hz m)) (hy m)
  refine (wellFounded_iff_isEmpty_descending_chain.mp wf).false ⟨z, fun m => ?_⟩
  rw [(hi.embeds mono hM h).mem, e, e]; exact hg m

/-- A well-founded iterate has well-founded iterates along the parts of W. -/
theorem wf_down (hσ : StrictMono σ) (h : IsIterateAt K₀ W N j k) (h' : IsIterateAt K₀ W' N' j' k') (wf : WellFounded N'.E) : WellFounded N.E := by
  obtain ⟨i, hi⟩ := h.exists_index hσ h'
  exact Subrelation.wf (fun {x y} l => ((hi.embeds hσ h h').mem x y).mp l) (InvImage.wf i wf)
end Index

/-! ### The statements -/

theorem index_maps : IndexMaps.{v, w, w'} := by
  intro S₀ K₀ W W' _ _ σ N N' j k j' k' hσ h h'
  obtain ⟨i, hi⟩ := h.exists_index hσ h'
  exact ⟨⟨i, hi, fun i' hi' => hi'.unique hi h h'⟩, fun i hi => ⟨hi.embeds hσ h h', hi.start, hi.point h h'⟩⟩

theorem index_compose : IndexCompose.{v, w} := by
  intro S₀ K₀ W W' W'' _ _ _ N N' N'' j k j' k' j'' k'' h h' h''
  exact ⟨IsIndexMap.refl, fun σ τ i i' hi hi' => hi.comp hi', fun σ i hσ hs hi => hi.iso hσ hs h h'⟩

theorem index_aut : IndexAut.{v, w} := by
  intro S₀ K₀ W _ e N j k h
  exact iterates_unique_all S₀ K₀ W N N j j k _ h (h.reindex e)

theorem system_maps : SystemMaps.{v, w} := fun _ _ _ _ _ _ h a b l n f c y hf hy => h.maps a b l n f c y hf hy

/-- No relation without solutions in K holds for almost all tuples. -/
theorem largeN_not {S : Str.{v}} {K : S.M} (h0 : ¬ S.Large K fun _ => False) : ∀ {n : ℕ} {R : (Fin n → S.M) → Prop}, (∀ x, (∀ l, S.E (x l) K) → ¬ R x) → ¬ S.LargeN K n R
  | 0, _, h => h _ fun l => l.elim0
  | n+1, R, h => largeN_not h0 (n := n) fun x hx l => h0 (Str.Large.congr (fun y hy => iff_false_intro (h (Fin.snoc x y) fun l => by
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simpa only [Fin.snoc_last] using hy
      · simpa only [Fin.snoc_castSucc] using hx l)) l)

/-- In S₀ a function of n variables has at most one value. -/
theorem valN_one_value {S : Str.{v}} {K : S.M} : ∀ {n : ℕ} {f : S.M} {x : Fin n → S.M} {y z : S.M}, S.FunN n f K → (∀ l, S.E (x l) K) → S.ValN f x y → S.ValN f x z → y = z
  | 0, _, _, _, _, _, _, h, h' => Eq.trans (Eq.symm h) h'
  | n+1, f, x, y, z, hf, hx, ⟨g, hg, h⟩, ⟨g', hg', h'⟩ => by
    obtain rfl := valN_one_value hf.1 (fun l => hx l.castSucc) hg hg'
    exact ((hf.2 _ (fun l => hx l.castSucc) g hg).1 _ (hx (Fin.last n))).unique h h'

theorem snoc_mono {W : Type w} [LinearOrder W] {n : ℕ} {c : Fin n → W} (hc : StrictMono c) {a : W} (h : ∀ x, c x < a) : StrictMono (Fin.snoc c a : Fin (n+1) → W) := by
  intro x y l
  induction y using Fin.lastCases with
  | last =>
    obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr l.ne
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using h x
  | cast y =>
    obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr (l.trans (Fin.castSucc_lt_last y)).ne
    simpa only [Fin.snoc_castSucc] using hc (Fin.castSucc_lt_castSucc_iff.mp l)

/-- **κ_a is not the value of a function at points below a.** -/
theorem point_new {S₀ : Str.{v}} {K₀ : S₀.M} (one : ∀ R : S₀.M → Prop, (∀ x y, R x → R y → x = y) → ¬ S₀.Large K₀ R) {N : Str.{v}} {W : Type w} [LinearOrder W]
    {j : S₀.M → N.M} {k : W → N.M} (h : IsIterateAt K₀ W N j k) (a : W) {n : ℕ} {f : S₀.M} {b : Fin n → W} (hb : ∀ l, b l < a) (hf : S₀.FunN n f K₀) :
    ¬ N.ValN (j f) (fun l => k (b l)) (k a) := fun hy => by
  classical
  obtain ⟨g, hg, eg, kg⟩ := h.ident
  let A := Finset.univ.image b
  let c := A.orderEmbOfFin rfl
  have ex (l) : ∃ x, c x = b l := by
    have : b l ∈ Set.range c := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem b (Finset.mem_univ l)
    exact this
  choose d hd using ex
  have low (x) : c x < a := by
    obtain ⟨l, -, e⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem A rfl x)
    exact (congrArg (· < a) e).mp (hb l)
  have q := (h.eq (A.card+1) n 1 (Fin.snoc c a : Fin (A.card+1) → W) (fun l => (d l).castSucc) (fun _ => Fin.last _) f g (k a) (k a) (snoc_mono c.strictMono low) hf (funN_one hg)
    (by simpa only [Fin.snoc_castSucc, hd] using hy) (by simpa only [Fin.snoc_last] using valN_one.mpr (kg a))).mp rfl
  refine largeN_not (one _ fun _ _ h => h.elim) (n := A.card) (fun x hx l => ?_) q
  refine one (fun t => S₀.ValN f (fun l => x (d l)) t) (fun t t' h1 h2 => valN_one_value hf (fun l => hx (d l)) h1 h2) (Str.Large.congr (fun t ht => ?_) l)
  simp only [Fin.snoc_castSucc, Fin.snoc_last, valN_one]
  constructor
  · rintro ⟨y, z, h1, h2, rfl⟩
    rw [(hg.1 t ht).unique (eg t ht) h2]; exact h1
  · intro h1; exact ⟨t, t, h1, eg t ht, rfl⟩

theorem not_in_range : NotInRange.{v, w} := by
  intro S₀ K₀ W _ one
  constructor
  · intro N j k h
    obtain ⟨g, hg, eg, kg⟩ := h.ident
    have lt {a b : W} (l : a < b) : k a ≠ k b := fun e =>
      point_new one h b (b := fun _ : Fin 1 => a) (fun _ => l) (funN_one hg) (valN_one.mpr (e ▸ kg a))
    intro a b e
    rcases lt_trichotomy a b with l | l | l
    · exact absurd e (lt l)
    · exact l
    · exact absurd e.symm (lt l)
  · intro D k h a b l x e
    obtain ⟨n, f, c, hf, hx⟩ := (h.at_ a).onto x
    have := h.maps a b l.le n f c x hf hx
    rw [e] at this
    exact point_new one (h.at_ b) ⟨a, l⟩ (fun x => (c x).2) hf this

end LogicUnity.CrossRepo.PlainMeas

import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothFill
import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpComp

/-!
# Patterns with order, sums and moving maps

`JPat n`: finitely many signed facts about n points of an iterate (order, sums, closed, 1, indecomposable, x·ω^(ω^j) = y), and finitely many movers, each a list of signed
facts "the map sends x a to x b".
`JCop P x`: the points x of the iterate along J are a copy of P if the facts have the given signs, and for each mover there is an increasing σ : J → J so that the shift
of σ has the given signs. The maps are the shifts of the iterate along J into itself; by `recover_facts` these are exactly the maps that keep the true facts of all finite tuples.

* `gen D v N`: the pattern given by a pattern D of seeds with movers and names v over these seeds: its points are the closure of the names and the seeds, it has all facts
  about them with maps j < N, and each mover has all signed facts that D decides.
* `gen_copy`: the copies of `gen D v N` are the renamings of the names by the copies of D.
* `gen_least`: if D is closed, then `gen D v N` has a least copy along every index order that carries a copy, with the same names for all orders.
* `gen_in`: every copy of a pattern P along an index order lies in a copy of some `gen D v N` with D closed that contains P.
-/

namespace LogicUnity.CrossRepo.MainMeasBoth
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainMeasMov (Data rel Ext)
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false

universe u v w

/-! ### Renaming -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]

omit [LinearOrder I] [LinearOrder J] in
theorem ev_rename (σ : I → J) (s : J → Pt θ) : ∀ L : Tm I, ev s (L.map (ren σ)) = ev (s ∘ σ) L
  | [] => rfl
  | (o, l) :: L => by
    rw [List.map_cons, ev, ev, ev_rename σ s L]
    cases o <;> rfl

/-- Renaming by an increasing map keeps the order of the points. -/
theorem ren_lt {f : I → J} (hf : StrictMono f) (L L' : Tm I) : pt r h (L.map (ren f)) < pt r h (L'.map (ren f)) ↔ pt r h L < pt r h L' := by
  classical
  obtain ⟨s, g⟩ := fine_nonempty r h ((supp (L ++ L')).image f)
  have o : ∀ t ∈ L ++ L', Over (supp (L ++ L')) t := fun t ht => over_supp _ ht
  have g' : Fine h (supp (L ++ L')) (s ∘ f) := ⟨fun i hi => g.1 _ (Finset.mem_image_of_mem f hi),
    fun i hi j hj l => g.2 _ (Finset.mem_image_of_mem f hi) _ (Finset.mem_image_of_mem f hj) (hf l)⟩
  have o' : ∀ K : Tm I, (∀ t ∈ K, t ∈ L ++ L') → ∀ t ∈ K.map (ren f), Over ((supp (L ++ L')).image f) t := by
    intro K hK t ht i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    obtain ⟨i', hi', rfl⟩ := Option.map_eq_some_iff.mp hi
    exact Finset.mem_image_of_mem f (o x (hK x hx) i' hi')
  rw [lt_at r h g (o' L fun _ => List.mem_append_left _) (o' L' fun _ => List.mem_append_right _), ev_rename, ev_rename,
    lt_at r h g' (fun t ht => o t (List.mem_append_left _ ht)) (fun t ht => o t (List.mem_append_right _ ht))]

theorem ren_eq {f : I → J} (hf : StrictMono f) (L L' : Tm I) : pt r h (L.map (ren f)) = pt r h (L'.map (ren f)) ↔ pt r h L = pt r h L' := by
  rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt, ren_lt r h hf, ren_lt r h hf]

/-- Renaming keeps all facts. -/
theorem alk_names {n : ℕ} {f : I → J} (hf : StrictMono f) (K : Fin n → Tm I) :
    Alk r h r h (fun _ => True) (fun a => pt r h (K a)) (fun a => pt r h ((K a).map (ren f))) := by
  obtain ⟨T, t, e⟩ := exists_table r h fun a => pt r h (K a)
  have := (alk_ren r h r h t f fun i _ j _ l => hf l).2
  rw [← e] at this
  have e' : ptT r h (T.map fun x => (ren f x.1, x.2)) = fun a => pt r h ((K a).map (ren f)) := funext fun a => by
    rw [ptT, nmT_ren]
    exact (ren_eq r h hf _ _).mpr (congrFun e a).symm
  rwa [e'] at this

omit [LinearOrder I] in
/-- Larger seeds give larger points. -/
theorem ren_mono {f f' : I → J} (H : ∀ i, f i ≤ f' i) (K : Tm I) : pt r h (K.map (ren f)) ≤ pt r h (K.map (ren f')) := by
  obtain ⟨s, g⟩ := fine_nonempty r h (supp (K.map (ren f) ++ K.map (ren f')))
  have o : ∀ t ∈ K.map (ren f) ++ K.map (ren f'), Over (supp (K.map (ren f) ++ K.map (ren f'))) t := fun t ht => over_supp _ ht
  rw [← not_lt, lt_at r h g (fun t ht => o t (List.mem_append_right _ ht)) (fun t ht => o t (List.mem_append_left _ ht)), not_lt, ev_rename, ev_rename]
  have : ∀ K' : Tm I, (∀ t ∈ K', t ∈ K) → ev (s ∘ f) K' ≤ ev (s ∘ f') K' := by
    intro K'
    induction K' with
    | nil => exact fun _ => le_rfl
    | cons t K' ih =>
      intro A
      refine add_le_add ?_ (ih fun x hx => A x (List.mem_cons_of_mem _ hx))
      have ht := A t List.mem_cons_self
      obtain ⟨_ | i, l⟩ := t
      · exact le_rfl
      · have m1 := o _ (List.mem_append_left _ (List.mem_map_of_mem ht)) (f i) rfl
        have m2 := o _ (List.mem_append_right _ (List.mem_map_of_mem ht)) (f' i) rfl
        have : (s (f i) : Ordinal.{u}) ≤ s (f' i) := by
          rcases (H i).eq_or_lt with c | c
          · rw [c]
          · exact (Subtype.coe_lt_coe.mpr (g.2 _ m1 _ m2 c)).le
        exact mul_le_mul_left this _
  exact this K fun _ h => h

omit [LinearOrder I] [LinearOrder J] in
theorem ren_comp {K : Type*} (f : I → J) (g : J → K) (L : Tm I) : (L.map (ren f)).map (ren g) = L.map (ren (g ∘ f)) := by
  rw [List.map_map]
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨_ | i, l⟩ := t <;> rfl

omit [LinearOrder I] [LinearOrder J] in
theorem ren_congr {f g : I → J} {L : Tm I} (H : ∀ t ∈ L, ∀ i, t.1 = some i → f i = g i) : L.map (ren f) = L.map (ren g) := by
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨_ | i, l⟩ := t
  · rfl
  · exact congrArg (fun j => (some j, l)) (H _ ht i rfl)

end

/-! ### Patterns -/

/-- A pattern of n points: signed facts, and movers with signed facts "x a goes to x b". -/
structure JPat (n : ℕ) where
  facts : List (Fx n × Bool)
  movs : List (List (Fin n × Fin n × Bool))

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type w} [LinearOrder J]

/-- **A copy**: the facts have their signs, and every mover is given by a shift of the iterate into itself. -/
def JCop {n : ℕ} (P : JPat n) (x : Fin n → (plus r h).Iter J) : Prop :=
  Cop r h P.facts x ∧ ∀ l ∈ P.movs, ∃ (σ : J → J) (hσ : StrictMono σ), ∀ q ∈ l, (plus r h).ext hσ (x q.1) = x q.2.1 ↔ q.2.2 = true

/-- Q contains P, the points of P being the points e of Q. -/
def JPat.In {n m : ℕ} (P : JPat n) (Q : JPat m) (e : Fin n → Fin m) : Prop :=
  (∀ f ∈ P.facts, (f.1.map e, f.2) ∈ Q.facts) ∧ ∀ l ∈ P.movs, ∃ l' ∈ Q.movs, ∀ q ∈ l, (e q.1, e q.2.1, q.2.2) ∈ l'

variable {r h}

/-- A copy of a pattern that contains P gives a copy of P. -/
theorem JPat.In.copy {n m : ℕ} {P : JPat n} {Q : JPat m} {e : Fin n → Fin m} (c : P.In Q e) {x : Fin m → (plus r h).Iter J}
    (hx : JCop r h Q x) : JCop r h P (x ∘ e) := by
  refine ⟨fun f hf => ?_, fun l hl => ?_⟩
  · rw [← fholds_map]; exact hx.1 _ (c.1 f hf)
  · obtain ⟨l', hl', H⟩ := c.2 l hl
    obtain ⟨σ, hσ, K⟩ := hx.2 l' hl'
    exact ⟨σ, hσ, fun q hq => K _ (H q hq)⟩

end

/-! ### Patterns given by seeds and names -/

section
variable {m : ℕ}

/-- The names of the seeds. -/
def sds (m : ℕ) : List (Tm (Fin m)) := (List.finRange m).map fun i => [(some i, [])]

/-- The names of the points: the closure of the names v and the seeds. -/
def nms (v : List (Tm (Fin m))) : List (Tm (Fin m)) := clo (v ++ sds m)

theorem mem_nms {v : List (Tm (Fin m))} {K : Tm (Fin m)} (hK : K ∈ v ++ sds m) : ∃ a : Fin (nms v).length, (nms v)[a] = K := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem (mem_clo.mpr (.inl hK) : K ∈ nms v)
  exact ⟨⟨k, hk⟩, e⟩

theorem seed_nms (v : List (Tm (Fin m))) (i : Fin m) : ∃ a : Fin (nms v).length, (nms v)[a] = [(some i, [])] :=
  mem_nms (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))

/-- The pairs l decide whether the name K goes to the name K'. -/
def Sent (l : List (ℕ × ℕ)) (K K' : Tm (Fin m)) (b : Bool) : Prop :=
  ∃ κ : Fin m → Fin m, (∀ t ∈ K, ∀ i, t.1 = some i → (i.val, (κ i).val) ∈ l) ∧ (nrm (K.map (ren κ)) = nrm K' ↔ b = true)

open Classical in
/-- All signed facts that the pairs l decide. -/
noncomputable def genM (v : List (Tm (Fin m))) (l : List (ℕ × ℕ)) : List (Fin (nms v).length × Fin (nms v).length × Bool) :=
  (Finset.univ.filter fun q : Fin (nms v).length × Fin (nms v).length × Bool => Sent l (nms v)[q.1] (nms v)[q.2.1] q.2.2).toList

theorem mem_genM {v : List (Tm (Fin m))} {l : List (ℕ × ℕ)} {q : Fin (nms v).length × Fin (nms v).length × Bool} :
    q ∈ genM v l ↔ Sent l (nms v)[q.1] (nms v)[q.2.1] q.2.2 := by
  classical
  simp [genM]
end

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type w} [LinearOrder J]

/-- **The pattern given by a pattern of seeds with movers and names over the seeds.** -/
noncomputable def gen (D : Data) (v : List (Tm (Fin D.1))) (N : ℕ) : JPat (nms v).length where
  facts := ty r h N (ptl r h (nms v))
  movs := D.2.map (genM v)

/-- The points of the names, with the seeds at ρ. -/
noncomputable def ptr {m : ℕ} (v : List (Tm (Fin m))) (ρ : Fin m → J) (a : Fin (nms v).length) : (plus r h).Iter J :=
  pt r h ((nms v)[a].map (ren ρ))

/-- **The copies are the renamings by copies of the pattern of seeds.** -/
theorem gen_copy [Nonempty J] (D : Data) (v : List (Tm (Fin D.1))) {N : ℕ} (hN : Pw N (v ++ sds D.1)) (y : Fin (nms v).length → (plus r h).Iter J) :
    JCop r h (gen r h D v N) y ↔ ∃ ρ : Fin D.1 → J, StrictMono ρ ∧ Ext (rel D) ρ ∧ y = ptr r h v ρ := by
  constructor
  · rintro ⟨H, M⟩
    obtain ⟨ρ, h1, h2⟩ := rigid r h r h hN H
    have sd (i : Fin D.1) : Sd (v ++ sds D.1) i := ⟨[(some i, [])], List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)),
      (some i, []), List.mem_cons_self, rfl⟩
    have hρ : StrictMono ρ := fun i j l => h1 i j (sd i) (sd j) l
    have ey : y = ptr r h v ρ := funext fun a => by
      rw [h2 a]
      exact (ren_eq r h hρ _ _).mpr ((pt_eq_iff r h _ _).mpr (nrm_idem _))
    refine ⟨ρ, hρ, fun a => ?_, ey⟩
    obtain ⟨σ, hσ, K⟩ := M _ (List.mem_map_of_mem a.2)
    refine ⟨σ, hσ, fun i j g => ?_⟩
    obtain ⟨p, ep⟩ := seed_nms v i
    obtain ⟨q, eq⟩ := seed_nms v j
    have s : Sent a.1 (nms v)[p] (nms v)[q] true := by
      rw [ep, eq]
      refine ⟨fun _ => j, fun t ht i' e => ?_, iff_of_true rfl rfl⟩
      rw [List.mem_singleton.mp ht] at e
      obtain rfl := Option.some.inj e
      exact g
    have := (K (p, q, true) (mem_genM.mpr s)).mpr rfl
    dsimp only at this
    have e1 : ptr r h v ρ p = (plus r h).seed (ρ i) := by rw [ptr, ep, ← pt_seed]; rfl
    have e2 : ptr r h v ρ q = (plus r h).seed (ρ j) := by rw [ptr, eq, ← pt_seed]; rfl
    rw [ey, e1, e2, (plus r h).ext_seed] at this
    exact (plus r h).seed_strict.injective this
  · rintro ⟨ρ, hρ, E, rfl⟩
    refine ⟨(cop_ty r h r h _).mpr fun f _ => alk_names r h hρ (fun a : Fin (nms v).length => (nms v)[a]) f (by
      rcases f with f | a | ⟨j, a, b⟩ <;> trivial), fun l' hl' => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨σ, hσ, K⟩ := E ⟨l, hl⟩
    refine ⟨σ, hσ, ?_⟩
    rintro ⟨a, b, s⟩ hq
    obtain ⟨κ, h1, h2⟩ := mem_genM.mp hq
    dsimp only at h1 h2 ⊢
    have e : ((nms v)[a].map (ren ρ)).map (ren σ) = ((nms v)[a].map (ren κ)).map (ren ρ) := by
      rw [ren_comp, ren_comp]
      exact ren_congr fun t ht i hi => K i (κ i) (h1 t ht i hi)
    rw [ptr, ptr, ext_name, e, ren_eq r h hρ, pt_eq_iff]
    exact h2

/-- **Closed patterns with order, sums and movers have a least copy** along every index order that carries a copy. The seeds are at the places `pl e i`, so the names
of the least copy do not depend on the index order. -/
theorem gen_least {α : Ordinal.{w}} [Nonempty (Iio α)] {D : Data} {e : List ℕ} (g : Gaps D e) (v : List (Tm (Fin D.1))) {N : ℕ} (hN : Pw N (v ++ sds D.1))
    {y : Fin (nms v).length → (plus r h).Iter (Iio α)} (hy : JCop r h (gen r h D v N) y) :
    ∃ b : ∀ i : Fin D.1, pl e i < α, JCop r h (gen r h D v N) (ptr r h v fun i => (⟨pl e i, b i⟩ : Iio α)) ∧
      ∀ z, JCop r h (gen r h D v N) z → ∀ a, ptr r h v (fun i => (⟨pl e i, b i⟩ : Iio α)) a ≤ z a := by
  obtain ⟨ρ, h1, h2, -⟩ := (gen_copy r h D v hN y).mp hy
  obtain ⟨b, h3, h4, -⟩ := closed_least g h1 h2
  refine ⟨b, (gen_copy r h D v hN _).mpr ⟨_, h3, h4, rfl⟩, fun z hz a => ?_⟩
  obtain ⟨τ, k1, k2, rfl⟩ := (gen_copy r h D v hN z).mp hz
  obtain ⟨_, _, _, le⟩ := closed_least g k1 k2
  exact ren_mono r h le _

/-- **Along which index orders**: a closed pattern occurs along α iff its pattern of seeds does. -/
theorem gen_along {α : Ordinal.{w}} [Nonempty (Iio α)] (D : Data) (v : List (Tm (Fin D.1))) {N : ℕ} (hN : Pw N (v ++ sds D.1)) :
    (∃ y : Fin (nms v).length → (plus r h).Iter (Iio α), JCop r h (gen r h D v N) y) ↔ MainMeasMov.Along α (rel D) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨ρ, h1, h2, -⟩ := (gen_copy r h D v hN y).mp hy
    exact ⟨ρ, h1, h2⟩
  · rintro ⟨ρ, h1, h2⟩
    exact ⟨_, (gen_copy r h D v hN _).mpr ⟨ρ, h1, h2, rfl⟩⟩

/-- The powers may be bounded by any larger number. -/
theorem Pw.up {I : Type*} [LinearOrder I] {N N' : ℕ} {v : List (Tm I)} (hN : Pw N v) (l : N ≤ N') : Pw N' v :=
  fun L hL t ht k hk => (hN L hL t ht k hk).trans_le l

/-- **Every copy of a pattern with order, sums and movers lies in a copy of a closed pattern that contains the pattern**, along every nonempty index order. -/
theorem gen_in {α : Ordinal.{w}} [Nonempty (Iio α)] {n : ℕ} (P : JPat n) (x : Fin n → (plus r h).Iter (Iio α)) (hx : JCop r h P x) :
    ∃ (D : Data) (v : List (Tm (Fin D.1))) (N : ℕ) (e : Fin n → Fin (nms v).length) (y : Fin (nms v).length → (plus r h).Iter (Iio α)),
      Closed D ∧ Pw N (v ++ sds D.1) ∧ P.In (gen r h D v N) e ∧ JCop r h (gen r h D v N) y ∧ y ∘ e = x := by
  classical
  obtain ⟨H, M⟩ := hx
  choose L hL using fun a => all_named r h (x a)
  choose! σ hσ Hσ using M
  -- the seeds of the points and their images
  obtain ⟨i0⟩ := ‹Nonempty (Iio α)›
  let F : Finset (Iio α) := insert i0 (Finset.univ.biUnion fun a => supp (L a))
  have hF {a : Fin n} {t : Nm (Iio α)} (ht : t ∈ L a) {i} (hi : t.1 = some i) : i ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, over_supp _ ht i hi⟩)
  let S : Finset (Iio α) := F ∪ P.movs.toFinset.biUnion fun l => F.image (σ l)
  let ρ : Fin S.card → Iio α := S.orderEmbOfFin rfl
  have hρ : StrictMono ρ := (S.orderEmbOfFin rfl).strictMono
  have sur (x : Iio α) (hx : x ∈ S) : ∃ i, ρ i = x := by
    have : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  have sF (x : Iio α) (hx : x ∈ F) : ∃ i, ρ i = x := sur x (Finset.mem_union_left _ hx)
  have sI {l} (hl : l ∈ P.movs) (x : Iio α) (hx : x ∈ F) : ∃ i, ρ i = σ l x :=
    sur _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, List.mem_toFinset.mpr hl, Finset.mem_image_of_mem _ hx⟩))
  -- the pattern of these seeds
  let mv (l : List (Fin n × Fin n × Bool)) : List (ℕ × ℕ) :=
    ((Finset.univ.filter fun q : Fin S.card × Fin S.card => σ l (ρ q.1) = ρ q.2).toList).map fun q => (q.1.val, q.2.val)
  have hmv (l) (i j : Fin S.card) : (i.val, j.val) ∈ mv l ↔ σ l (ρ i) = ρ j := by
    simp only [mv, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i', j'⟩, h, e1, e2⟩
      rwa [Fin.ext e1, Fin.ext e2] at h
    · exact fun h => ⟨(i, j), h, rfl, rfl⟩
  obtain ⟨Q, p, X, cQ, c, h1, h2, h3⟩ := fill (S.card, P.movs.map mv) (ρ := ρ) hρ (by
    rintro ⟨l', hl'⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    exact ⟨σ l, hσ l hl, fun i j g => (hmv l i j).mp g⟩)
  -- the names over the seeds of Q
  have ne : Nonempty (Fin S.card) := ⟨(sF i0 (Finset.mem_insert_self _ _)).choose⟩
  have : Nonempty (Iio α) := ⟨i0⟩
  choose! inv hinv using sF
  let nm (a : Fin n) : Tm (Fin Q.1) := (L a).map (ren fun i => p (inv i))
  have back (a : Fin n) : (nm a).map (ren X) = L a := by
    rw [ren_comp]
    conv_rhs => rw [← List.map_id (L a)]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨_ | i, l⟩ := t
    · rfl
    · have : X (p (inv i)) = i := (congrFun h3 (inv i)).trans (hinv i (hF ht rfl))
      exact congrArg (fun j => ((some j, l) : Nm (Iio α))) this
  let v : List (Tm (Fin Q.1)) := List.ofFn nm
  obtain ⟨N1, hN1⟩ := exists_pw (v ++ sds Q.1)
  obtain ⟨N2, hN2⟩ := MainMeasExp.exists_bound P.facts
  let N := max N1 N2
  have hN : Pw N (v ++ sds Q.1) := Pw.up hN1 (le_max_left _ _)
  choose e he using fun a => mem_nms (v := v) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨a, rfl⟩) : nm a ∈ v ++ sds Q.1)
  have hy : JCop r h (gen r h Q v N) (ptr r h v X) := (gen_copy r h Q v hN _).mpr ⟨X, h1, h2, rfl⟩
  have ye : ptr r h v X ∘ e = x := funext fun a => by
    change pt r h ((nms v)[e a].map (ren X)) = x a
    rw [he, back, hL]
  refine ⟨Q, v, N, e, _, cQ, hN, ⟨fun f hf => ?_, fun l hl => ?_⟩, hy, ye⟩
  · have w : (f.1.map e).In (· < N) := in_map e (by
      have := hN2 f hf
      rcases hf' : f.1 with b | a | ⟨j, a, b⟩
      · trivial
      · trivial
      · rw [hf'] at this
        exact lt_of_lt_of_le this (le_max_right _ _))
    refine (mem_ty r h).mpr ⟨w, ?_⟩
    have a1 := (cop_ty r h r h _).mp hy.1 (f.1.map e) w
    rw [a1, fholds_map, ye]
    exact H f hf
  · obtain ⟨l', hl', K⟩ := c.2 (mv l) (List.mem_map_of_mem hl)
    refine ⟨_, List.mem_map_of_mem hl', fun q hq => mem_genM.mpr ?_⟩
    have im := fun i (hi : i ∈ F) => sI hl i hi
    choose! iv hiv using im
    -- the partial map of the seeds
    let κ (k : Fin Q.1) : Fin Q.1 := if hk : ∃ i ∈ F, p (inv i) = k then p (iv hk.choose) else k
    have hκ (i : Iio α) (hi : i ∈ F) : κ (p (inv i)) = p (iv i) := by
      have hk : ∃ i' ∈ F, p (inv i') = p (inv i) := ⟨i, hi, rfl⟩
      simp only [κ, dif_pos hk]
      have e1 := c.1.injective hk.choose_spec.2
      have e2 : hk.choose = i := by rw [← hinv _ hk.choose_spec.1, e1, hinv i hi]
      rw [e2]
    dsimp only
    rw [he, he]
    refine ⟨κ, fun t ht k hk => ?_, ?_⟩
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hk
      have iF := hF ht' hi
      rw [hκ i iF]
      exact K _ _ ((hmv l _ _).mpr (by rw [hinv i iF, hiv i iF]))
    · rw [← pt_eq_iff r h, ← ren_eq r h h1, back, hL]
      have e1 : ((nm q.1).map (ren κ)).map (ren X) = (L q.1).map (ren (σ l)) := by
        rw [ren_comp, ren_comp]
        refine ren_congr fun t ht i hi => ?_
        have iF := hF ht hi
        change X (κ (p (inv i))) = σ l i
        rw [hκ i iF, ← hiv i iF]
        exact congrFun h3 _
      rw [e1, ← ext_name r h (hσ l hl), hL]
      exact Hσ l hl q hq

end

end LogicUnity.CrossRepo.MainMeasBoth

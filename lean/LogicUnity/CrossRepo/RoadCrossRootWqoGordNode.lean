import LogicUnity.CrossRepo.RoadCrossRootWqoGordMin
import LogicUnity.CrossRepo.RoadCrossRootWqoGapDer
/-!
# Trees with node shapes and labels from a well-order

`OSys e q node sz le`: a set `A` of trees; each has a label `q a` in a well-order `Λ` and a node, an element of the code `e` with smaller trees in its holes.
`le a b` holds at least if the label of `a` is at most that of `b`, and the nodes are related (root to root) or `a` goes into a tree in a hole of the node of `b`.
* **`gord`**: if `e` is good, `le` is a well-quasi-order on `A`.

The labels are here at the vertices. `gord` replaces `WqoGap.nest`, which has labels in `ℕ` only; from there only the closure of the good codes is used (`good_wq`, that is, Higman's lemma and its variants).
-/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoGord
open WqoGap (Code Ob its mp rel Wq Good good_wq ob_lift rel_mp)
section
variable {Λ : Type*} [LinearOrder Λ] {e : Code} {A : Type} {q : A → Λ} {node : A → Ob e A} {sz : A → ℕ} {le : A → A → Prop} {a b c : A} {m n : Λ}
/-- A system of trees with labels. -/
structure OSys (e : Code) (q : A → Λ) (node : A → Ob e A) (sz : A → ℕ) (le : A → A → Prop) : Prop where
  lt : ∀ a b, b ∈ its e (node a) → sz b < sz a
  refl : ∀ a, le a a
  lab : ∀ a b, le a b → q a ≤ q b
  up : ∀ a b, q a ≤ q b → rel le e (node a) (node b) → le a b
  deep : ∀ a b c, q a ≤ q b → c ∈ its e (node b) → le a c → le a b
/-- `b` is a proper part of `a`, and all labels strictly between them are at least `m`. -/
inductive Part (q : A → Λ) (node : A → Ob e A) (m : Λ) : A → A → Prop
  | child {a b : A} : b ∈ its e (node a) → Part q node m b a
  | step {a b c : A} : c ∈ its e (node a) → m ≤ q c → Part q node m b c → Part q node m b a
theorem Part.mono (h : Part q node m b a) (l : n ≤ m) : Part q node n b a := by
  induction h with
  | child h => exact .child h
  | step h k _ ih => exact .step h (l.trans k) ih
theorem Part.trans (h : Part q node m b a) (k : Part q node m c b) (l : m ≤ q b) : Part q node m c a := by
  induction h with
  | child h => exact .step h l k
  | step h w _ ih => exact .step h w (ih k l)
theorem Part.size (S : OSys e q node sz le) (h : Part q node m b a) : sz b < sz a := by
  induction h with
  | child h => exact S.lt _ _ h
  | step h _ _ ih => exact ih.trans (S.lt _ _ h)
theorem Part.up (S : OSys e q node sz le) (h : Part q node m b a) (k : le c b) (l : q c ≤ m) : q c ≤ q a → le c a := by
  induction h with
  | child h => exact fun w => S.deep _ _ _ w h k
  | step h w _ ih => exact fun w' => S.deep _ _ _ w' h (ih k (l.trans w))
/-- `b` is a proper part of `a`, and no label strictly between them is smaller than both of theirs. -/
def Sub (q : A → Λ) (node : A → Ob e A) (b a : A) : Prop := Part q node (min (q b) (q a)) b a

/-- **Trees of good shapes with labels in a well-order are well-quasi-ordered.** -/
theorem gord [WellFoundedLT Λ] (he : Good e) (S : OSys e q node sz le) : Wq le := by
  classical
  by_contra H
  obtain ⟨g,gb,gr,gm⟩ := min_gap (le:=le) (sub:=Sub q node) (q:=q) (Subrelation.wf (fun {b a} (h : Sub q node b a) => h.size S) (InvImage.wf sz wellFounded_lt))
    (fun r s t h k l => k.up S h (le_min (S.lab _ _ h) l) l)
    (fun a b c h k l => (k.mono (le_min ((min_le_right _ _).trans l) (min_le_right _ _))).trans (h.mono (le_min (min_le_left _ _) ((min_le_right _ _).trans l))) ((min_le_right _ _).trans l)) H
  -- the trees in the holes of the terms
  let Y := {y : A // ∃ i x, g i = some x ∧ y ∈ its e (node x)}
  have wY : Wq (fun y y' : Y => le y.1 y'.1) := by
    intro f
    by_contra! bad
    choose i x hx mem using fun n => (f n).2
    have tend : Filter.Tendsto i Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.mpr fun B => ?_
      by_contra c
      have inf : {n | i n < B}.Infinite := by
        rw [← Nat.frequently_atTop_iff_infinite]
        exact (Filter.not_eventually.mp c).mono fun _ h => not_le.mp h
      have fin : (⋃ p ∈ Set.Iio B, {y | ∃ x, g p = some x ∧ y ∈ its e (node x)}).Finite := by
        refine Set.Finite.biUnion (Set.finite_Iio B) fun p _ => ?_
        rcases h : g p with _|x
        · exact Set.finite_empty.subset fun y ⟨_,h',_⟩ => by cases h'
        · exact (List.finite_toSet (its e (node x))).subset fun y ⟨_,h',m⟩ => by cases h'; exact m
      obtain ⟨n,_,m,_,nm,eq⟩ := inf.exists_ne_map_eq_of_mapsTo (f:=fun n => (f n).1) (t:=⋃ p ∈ Set.Iio B, {y | ∃ x, g p = some x ∧ y ∈ its e (node x)}) (fun n hn => Set.mem_biUnion (Set.mem_Iio.mpr hn) (show ∃ x, g (i n) = some x ∧ _ ∈ its e (node x) from ⟨x n,hx n,mem n⟩)) fin
      have eq : (f n).1 = (f m).1 := eq
      rcases Nat.lt_or_gt_of_ne nm with w|w
      · exact bad n m w (by rw [eq]; exact S.refl _)
      · exact bad m n w (by rw [eq]; exact S.refl _)
    obtain ⟨φ,φm,iφ⟩ := Filter.strictMono_subseq_of_tendsto_atTop tend
    let h : ℕ → Option A := fun p => if c : ∃ k, i (φ k) = p then some (f (φ c.choose)).1 else none
    have hv : ∀ k, h (i (φ k)) = some (f (φ k)).1 := fun k => by
      have c : ∃ k', i (φ k') = i (φ k) := ⟨k,rfl⟩
      have := iφ.injective c.choose_spec
      simp only [h,dif_pos c,this]
    have hw : ∀ p y, h p = some y → ∃ k, i (φ k) = p ∧ y = (f (φ k)).1 := fun p y e => by
      by_cases c : ∃ k, i (φ k) = p
      · obtain ⟨k,rfl⟩ := c
        rw [hv k] at e; cases e; exact ⟨k,rfl,rfl⟩
      · simp only [h,dif_neg c] at e; cases e
    refine gm h ⟨fun n => ⟨i (φ n),iφ.le_apply,_,hv n⟩,fun p p' y y' pp a b => ?_⟩ fun p y a => ?_
    · obtain ⟨k,rfl,rfl⟩ := hw _ _ a
      obtain ⟨k',rfl,rfl⟩ := hw _ _ b
      exact bad _ _ (φm (iφ.lt_iff_lt.mp pp))
    · obtain ⟨k,rfl,rfl⟩ := hw _ _ a
      exact ⟨_,hx _,.child (mem _)⟩
  -- the nodes of the terms
  obtain ⟨ψ,ψm,hψ⟩ := Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr gb.inf)
  choose x hx using hψ
  have key : ∀ n, ∃ G : Ob e Y, mp Subtype.val e G = node (x n) ∧ ∀ y ∈ its e G, True := fun n =>
    ob_lift Subtype.val (fun _ => True) e (node (x n)) fun z hz => ⟨⟨z,ψ n,x n,hx n,hz⟩,rfl,trivial⟩
  choose nd hn _ using key
  obtain ⟨n,m,nm,r⟩ := good_wq he wY nd
  refine gb.bad _ _ _ _ (ψm nm) (hx n) (hx m) (S.up _ _ (gr _ _ _ _ (ψm nm) (hx n) (hx m)) ?_)
  rw [← hn,← hn]
  exact rel_mp e _ _ (fun _ _ _ _ h => h) r
end
end LogicUnity.CrossRepo.RoadCrossRoot.WqoGord

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.gord

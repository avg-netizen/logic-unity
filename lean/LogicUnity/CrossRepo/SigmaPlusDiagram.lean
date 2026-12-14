import LogicUnity.CrossRepo.ReflectionInterpolation

/-! # The positive-existential (Σ₁⁺) reflection diagram D⁺

Same two-phase recursion on the top point as `ReflectionDiagramRecursion`
(low views for step one, high views for higher steps, the high view
showing step-one facts at its own cap), with the elementary embedding
replaced by a **Σ₁⁺ map** (`PosMap`): a strictly increasing map that
carries rows forward and pulls back every finite configuration of the
target, with the points of its range pinned to their preimages.

For data whose rows are strictly increasing lists with bounded step (as
all the views here are), `PosMap.back` is exactly reflection of
positive existential formulas with parameters from the source: a
positive quantifier-free matrix is a disjunction of conjunctions of
order, equality and row atoms, and the pullback of the finite set of its
witnesses preserves all of them.

Main results: `system : Sys Ω`, `singleton : SingleInterp system` and
`imageSystem : ImageSys Ω`, with no seed. The clipping lemma `clip`
restricts a high map at any point of its source, to either view. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

open ReflectionCompletion

/-- A Σ₁⁺ map between two relational structures on linear orders. -/
structure PosMap {M N : Type*} [LinearOrder M] [LinearOrder N]
    (R₀ : List M → ℕ → Prop) (R₁ : List N → ℕ → Prop) where
  fn : M → N
  mono : StrictMono fn
  fwd : ∀ xs l, R₀ xs l → R₁ (xs.map fn) l
  back : ∀ F : Finset N, ∃ h : N → M,
    (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
    (∀ x ∈ F, ∀ p, fn p = x → h x = p) ∧
    (∀ zs l, R₁ zs l → (∀ z ∈ zs, z ∈ F) → R₀ (zs.map h) l)

variable {Ω : Type*} [LinearOrder Ω]

abbrev Point (d : Ω) := Set.Iic d
abbrev Data (Ω : Type*) := List Ω → ℕ → Prop

def Shape (xs : List Ω) (l : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ 0 < l ∧ l < xs.length

def view (R : Data Ω) (d : Ω) (high : Bool) : Data (Point d) :=
  fun xs l => R (xs.map Subtype.val) l ∧ ((∀ x ∈ xs, x.val < d) ∨ (high = true ∧ l = 1))

/-- The same mask read on lists of ambient points. -/
def Vis (R : Data Ω) (d : Ω) (high : Bool) (ys : List Ω) (m : ℕ) : Prop :=
  R ys m ∧ ((∀ y ∈ ys, y < d) ∨ (high = true ∧ m = 1))

theorem view_iff (R : Data Ω) (d : Ω) (high : Bool) (xs : List (Point d)) (l : ℕ) :
    view R d high xs l ↔ Vis R d high (xs.map Subtype.val) l := by
  simp [view, Vis]

abbrev Map (R : Data Ω) (e c : Ω) (high : Bool) := PosMap (view R e high) (view R c high)

structure Pins {e c : Ω} (f : Point e → Point c) (a : Ω) (xs : List Ω) (l : ℕ) : Prop where
  fixed : ∀ (x : Point e), x.val < a → (f x).val = x.val
  row : ∀ i (x : Point e) y, xs[i]? = some x.val → xs[i+l]? = some y → (f x).val = y
  cap : (f ⟨e,le_rfl⟩).val = c

def Witness {e c : Ω} (R₀ : Data (Point e)) (R₁ : Data (Point c))
    (a : Ω) (xs : List Ω) (l : ℕ) : Prop :=
  ∃ f : PosMap R₀ R₁, Pins f.fn a xs l

def candidate (R : Data Ω) (c : Ω) (xs : List Ω) (l : ℕ) (high : Bool) : Prop :=
  Shape xs l ∧ 3 ≤ xs.length ∧
  ∃ a e, xs.head? = some a ∧ xs[xs.length - 1 - l]? = some e ∧ e < c ∧
    Witness (view R e high) (view R c high) a xs l

theorem map_lt {M N : Type*} [LinearOrder M] [LinearOrder N] {R₀ : List M → ℕ → Prop}
    {R₁ : List N → ℕ → Prop} (f : PosMap R₀ R₁) {x y : M} (h : x < y) : f.fn x < f.fn y :=
  f.mono h

/-! ## Ambient forms of the two directions -/

/-- The pullback of a finite set of ambient points, read in the ambient order. -/
theorem back_ambient {R : Data Ω} {e c : Ω} {h₀ h₁ : Bool}
    (f : PosMap (view R e h₀) (view R c h₁)) (F : Finset Ω) (bounded : ∀ x ∈ F, x ≤ c) :
    ∃ h : Ω → Ω, (∀ x ∈ F, h x ≤ e) ∧ (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, ∀ p : Point e, (f.fn p).val = x → h x = p.val) ∧
      (∀ ys m, (∀ y ∈ ys, y ∈ F) → Vis R c h₁ ys m → Vis R e h₀ (ys.map h) m) := by
  classical
  let G : Finset (Point c) := F.subtype (· ∈ Set.Iic c)
  have memG (x : Ω) (hx : x ∈ F) : (⟨x, bounded x hx⟩ : Point c) ∈ G :=
    Finset.mem_subtype.mpr hx
  obtain ⟨g, gm, gp, gr⟩ := f.back G
  let h (x : Ω) : Ω := if hx : x ≤ c then (g ⟨x,hx⟩).val else x
  have eh (x : Ω) (hx : x ∈ F) : h x = (g ⟨x, bounded x hx⟩).val := dif_pos (bounded x hx)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [eh x hx]
    exact (g _).prop
  · intro x hx y hy xy
    rw [eh x hx, eh y hy]
    exact gm _ (memG x hx) _ (memG y hy) xy
  · intro x hx p hp
    rw [eh x hx]
    exact congrArg Subtype.val (gp _ (memG x hx) p (Subtype.ext hp))
  · intro ys m sub vis
    let zs : List (Point c) := ys.attach.map (fun y => ⟨y.val, bounded _ (sub _ y.prop)⟩)
    have zv : zs.map Subtype.val = ys := by
      simp only [zs, List.map_map]
      exact List.attach_map_subtype_val ys
    have inG : ∀ z ∈ zs, z ∈ G := by
      intro z hz
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
      exact memG _ (sub _ y.prop)
    have src : view R c h₁ zs m := by
      rw [view_iff, zv]
      exact vis
    have out := gr zs m src inG
    rw [view_iff] at out
    have eq : (zs.map g).map Subtype.val = ys.map h := by
      simp only [zs, List.map_map]
      calc
        _ = ys.attach.map (h ∘ Subtype.val) := by
          apply List.map_congr_left
          intro y _
          exact (eh y.val (sub _ y.prop)).symm
        _ = _ := by rw [← List.map_map, List.attach_map_subtype_val]
    rwa [eq] at out

/-- Ambient extension of the map's function; the identity outside its domain. -/
noncomputable def ext {e c : Ω} {R₀ : Data (Point e)} {R₁ : Data (Point c)} (f : PosMap R₀ R₁) (x : Ω) : Ω :=
  if hx : x ≤ e then (f.fn ⟨x,hx⟩).val else x

theorem ext_apply {e c : Ω} {R₀ : Data (Point e)} {R₁ : Data (Point c)} (f : PosMap R₀ R₁)
    (p : Point e) : ext f p.val = (f.fn p).val := by
  unfold ext
  split_ifs with hx
  · rfl
  · exact absurd p.prop hx

theorem fwd_ambient {R : Data Ω} {e c : Ω} {h₀ h₁ : Bool}
    (f : PosMap (view R e h₀) (view R c h₁)) (xs : List Ω) (m : ℕ)
    (inside : ∀ x ∈ xs, x ≤ e) (vis : Vis R e h₀ xs m) : Vis R c h₁ (xs.map (ext f)) m := by
  let zs : List (Point e) := xs.attach.map (fun x => ⟨x.val, inside _ x.prop⟩)
  have zv : zs.map Subtype.val = xs := by
    simp only [zs, List.map_map]
    exact List.attach_map_subtype_val xs
  have src : view R e h₀ zs m := by
    rw [view_iff, zv]
    exact vis
  have out := f.fwd zs m src
  rw [view_iff] at out
  have eq : (zs.map f.fn).map Subtype.val = xs.map (ext f) := by
    simp only [zs, List.map_map]
    calc
      _ = xs.attach.map (ext f ∘ Subtype.val) := by
        apply List.map_congr_left
        intro x _
        exact (ext_apply f ⟨x.val, inside _ x.prop⟩).symm
      _ = _ := by rw [← List.map_map, List.attach_map_subtype_val]
  rwa [eq] at out

/-! ## The recursion on the top point -/

section Recursion

variable [WellFoundedLT Ω]

def older (c : Ω) (prev : ∀ d < c, Data Ω) : Data Ω :=
  fun xs l => ∃ d, xs.getLast? = some d ∧ ∃ h : d < c, prev d h xs l

def early (c : Ω) (prev : ∀ d < c, Data Ω) (xs : List Ω) : Prop :=
  candidate (older c prev) c xs 1 false

def afterEarly (c : Ω) (prev : ∀ d < c, Data Ω) : Data Ω :=
  fun xs l => older c prev xs l ∨
    (xs.getLast? = some c ∧ l = 1 ∧ early c prev xs)

def step (c : Ω) (prev : ∀ d < c, Data Ω) : Data Ω :=
  fun xs l => if l = 1 then early c prev xs
    else candidate (afterEarly c prev) c xs l true

noncomputable def atTop (c : Ω) : Data Ω := wellFounded_lt.fix step c

/-- The Σ₁⁺ diagram D⁺. -/
def Fact : Data Ω :=
  fun xs l => match xs.getLast? with
  | none => False
  | some c => atTop c xs l

theorem unfold_atTop (c : Ω) : atTop c = step c (fun d _ => atTop d) :=
  wellFounded_lt.fix_eq _ _

theorem fact_shape {xs : List Ω} {l : ℕ} (h : Fact xs l) : Shape xs l ∧ 3 ≤ xs.length := by
  unfold Fact at h
  cases hx : xs.getLast? with
  | none => simp [hx] at h
  | some c =>
    rw [hx] at h
    change atTop c xs l at h
    rw [unfold_atTop, step] at h
    split_ifs at h with e
    · exact (e ▸ And.intro h.1 h.2.1)
    · exact ⟨h.1,h.2.1⟩

theorem older_iff {c : Ω} {xs : List Ω} {l : ℕ}
    (below : ∀ t, xs.getLast? = some t → t < c) :
    older c (fun d _ => atTop d) xs l ↔ Fact xs l := by
  unfold older Fact
  cases hx : xs.getLast? with
  | none => simp
  | some d =>
    have dh := below d hx
    exact ⟨by rintro ⟨t,eq,lt,f⟩; cases eq; exact f,
      fun f => ⟨d,rfl,dh,f⟩⟩

theorem afterEarly_iff {c : Ω} {xs : List Ω} {l : ℕ}
    (bound : ∀ t, xs.getLast? = some t → t < c ∨ t = c ∧ l = 1) :
    afterEarly c (fun d _ => atTop d) xs l ↔ Fact xs l := by
  cases hx : xs.getLast? with
  | none => simp [afterEarly,older,Fact,hx]
  | some d =>
    rcases bound d hx with lt | ⟨rfl,rfl⟩
    · rw [afterEarly,older_iff (by intro t h; rw [hx] at h; cases h; exact lt)]
      simp [hx,ne_of_lt lt]
    · have eqFact : Fact xs 1 ↔ early d (fun d _ => atTop d) xs := by
        unfold Fact
        rw [hx]
        change atTop d xs 1 ↔ _
        rw [unfold_atTop, step, if_pos rfl]
      rw [eqFact]
      simp [afterEarly, older, hx]

omit [WellFoundedLT Ω] in
private theorem last_bound {d : Ω} {xs : List (Point d)} {t : Ω}
    (h : (xs.map Subtype.val).getLast? = some t) : t ≤ d := by
  have mem := List.mem_of_getLast? h
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
  exact w.prop

omit [WellFoundedLT Ω] in
private theorem last_lt {d : Ω} {xs : List (Point d)} {t : Ω}
    (inside : ∀ x ∈ xs, x.val < d)
    (h : (xs.map Subtype.val).getLast? = some t) : t < d := by
  have mem := List.mem_of_getLast? h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
  exact inside w hw

theorem older_view_at {e c : Ω} (lt : e < c) (high : Bool) :
    view (older c (fun d _ => atTop d)) e high = view Fact e high := by
  funext xs l
  unfold view
  rw [older_iff (fun _ h => (last_bound h).trans_lt lt)]

theorem low_view_at (c : Ω) :
    view (older c (fun d _ => atTop d)) c false = view Fact c false := by
  funext xs l
  apply propext
  simp only [view, Bool.false_eq_true, false_and, or_false]
  apply and_congr_left
  intro inside
  exact older_iff (fun _ h => last_lt inside h)

theorem high_view_at {e c : Ω} (le : e ≤ c) (high : Bool) :
    view (afterEarly c (fun d _ => atTop d)) e high = view Fact e high := by
  funext xs l
  apply propext
  unfold view
  apply and_congr_left
  intro mask
  apply afterEarly_iff
  intro t ht
  rcases mask with small | ⟨_,rfl⟩
  · exact Or.inl ((last_lt small ht).trans_le le)
  · rcases lt_or_eq_of_le ((last_bound ht).trans le) with lt | eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq,rfl⟩

/-- A fact is exactly a pinned Σ₁⁺ map of the globally interpreted views:
low views at step one, high views at higher steps. -/
theorem fact_iff_candidate {xs : List Ω} {c : Ω} {l : ℕ}
    (endp : xs.getLast? = some c) :
    Fact xs l ↔ candidate Fact c xs l (l != 1) := by
  classical
  unfold Fact
  rw [endp]
  change atTop c xs l ↔ _
  rw [unfold_atTop, step]
  by_cases one : l = 1
  · subst l
    simp only [early]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply exists_congr
    intro a
    apply exists_congr
    intro e
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply and_congr_right
    intro he
    rw [older_view_at he,low_view_at c]
    rfl
  · simp only [if_neg one, bne_iff_ne.mpr one]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply exists_congr
    intro a
    apply exists_congr
    intro e
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply and_congr_right
    intro he
    rw [high_view_at he.le,high_view_at le_rfl]
    rfl

/-! ## Reflection and pointer -/

theorem reflect_fact_bounded (xs : List Ω) (c : Ω) (l : ℕ) (A : Fact (xs ++ [c]) l)
    (F : Finset Ω) (before : ∀ x ∈ F, x < c) :
    ∃ h : Ω → Ω, (∀ x ∈ F, h x < c) ∧ (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, (∀ z ∈ xs, x < z) → h x = x) ∧
      (∀ i x y, xs[i]? = some x → xs[i+l]? = some y → y ∈ F → h y = x) ∧
      (∀ ys m, Fact ys m → (∀ y ∈ ys, y ∈ F) → Fact (ys.map h) m) := by
  have endp : (xs ++ [c]).getLast? = some c := by simp
  obtain ⟨⟨inc,lp,fit⟩,enough,a,e,hd,cap,ec,f,pins⟩ := (fact_iff_candidate endp).1 A
  let dist := (xs ++ [c]).length - 1 - l
  have hidx : dist < (xs ++ [c]).length := by dsimp [dist]; omega
  have val : (xs ++ [c])[dist] = e :=
    Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans cap)
  have head : (xs ++ [c])[0]? = some a := by rwa [← List.head?_eq_getElem?]
  have le_idx (i : ℕ) (x : Ω) (ix : (xs ++ [c])[i]? = some x) (le : i ≤ dist) : x ≤ e := by
    obtain ⟨bound,hx⟩ := List.getElem?_eq_some_iff.mp ix
    rcases lt_or_eq_of_le le with ilt | rfl
    · rw [← hx, ← val]
      exact (List.pairwise_iff_getElem.mp inc i dist bound hidx ilt).le
    · exact (hx.symm.trans val).le
  have ae := le_idx 0 a head (Nat.zero_le _)
  have nonempty : xs ≠ [] := by intro eq; simp [eq] at enough
  have hda : xs.head? = some a := by simpa only [List.head?_append_of_ne_nil _ nonempty] using hd
  obtain ⟨h,hb,hm,hp,hr⟩ := back_ambient f F (fun x hx => (before x hx).le)
  refine ⟨h,fun x hx => (hb x hx).trans_lt ec,hm,?_,?_,?_⟩
  · intro x hx cut
    have xa : x < a := cut a (List.mem_of_head? hda)
    exact hp x hx ⟨x,xa.le.trans ae⟩ (pins.fixed _ xa)
  · intro i x y ax ay hy
    have xb := (List.getElem?_eq_some_iff.mp ax).1
    have yb := (List.getElem?_eq_some_iff.mp ay).1
    have liftx : (xs ++ [c])[i]? = some x := by rwa [List.getElem?_append_left xb]
    have lifty : (xs ++ [c])[i+l]? = some y := by rwa [List.getElem?_append_left yb]
    have xe : x ≤ e := by
      apply le_idx i x liftx
      simp only [dist,List.length_append,List.length_singleton]
      omega
    exact hp y hy ⟨x,xe⟩ (pins.row i _ _ liftx lifty)
  · intro ys m old supports
    have vis : Vis Fact c (l != 1) ys m :=
      ⟨old, Or.inl (fun y hy => before y (supports y hy))⟩
    exact (hr ys m supports vis).1

theorem reflect_fact (xs : List Ω) (c : Ω) (l : ℕ) (A : Fact (xs ++ [c]) l)
    (F : Finset Ω) (before : ∀ x ∈ F, x < c) :
    ∃ h : Ω → Ω, (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, (∀ z ∈ xs, x < z) → h x = x) ∧
      (∀ i x y, xs[i]? = some x → xs[i+l]? = some y → y ∈ F → h y = x) ∧
      (∀ ys m, Fact ys m → (∀ y ∈ ys, y ∈ F) → Fact (ys.map h) m) := by
  obtain ⟨h,_,good⟩ := reflect_fact_bounded xs c l A F before
  exact ⟨h,good⟩

theorem pointer_fact (x₀ x₁ x₂ a b c : Ω)
    (prior : Fact [x₀,x₁,x₂] 1) (A : Fact [x₀,x₁,x₂,a,b,c] 3) : Fact [a,b,c] 1 := by
  obtain ⟨⟨inc,_,_⟩,_,u,e,hd,cap,ec,f,pins⟩ :=
    (fact_iff_candidate (by rfl : [x₀,x₁,x₂,a,b,c].getLast? = some c)).1 A
  have he : e = x₂ := by simpa using cap.symm
  subst e
  have x0 : x₀ ≤ x₂ := (List.pairwise_iff_getElem.mp inc 0 2 (by simp) (by simp) (by decide)).le
  have x1 : x₁ ≤ x₂ := (List.pairwise_iff_getElem.mp inc 1 2 (by simp) (by simp) (by decide)).le
  have vis : Vis Fact x₂ ((3 : ℕ) != 1) [x₀,x₁,x₂] 1 := ⟨prior, Or.inr ⟨rfl,rfl⟩⟩
  have out := fwd_ambient f [x₀,x₁,x₂] 1 (by simp [x0,x1]) vis
  have a₀ : ext f x₀ = a := (ext_apply f ⟨x₀,x0⟩).trans (pins.row 0 _ _ rfl rfl)
  have a₁ : ext f x₁ = b := (ext_apply f ⟨x₁,x1⟩).trans (pins.row 1 _ _ rfl rfl)
  have a₂ : ext f x₂ = c := (ext_apply f ⟨x₂,le_rfl⟩).trans pins.cap
  simpa only [List.map_cons, List.map_nil, a₀, a₁, a₂] using out.1

/-- D⁺ satisfies the full reflection and pointer interface. -/
noncomputable def system : Sys Ω where
  Fact := Fact
  reflect := reflect_fact
  pointer := pointer_fact

end Recursion

/-! ## Clipping a high map at any source point -/

def lift {e : Ω} (t : Point e) (x : Point t.val) : Point e :=
  ⟨x.val,x.prop.trans t.prop⟩

theorem lift_vals {e : Ω} (t : Point e) (zs : List (Point t.val)) :
    (zs.map (lift t)).map Subtype.val = zs.map Subtype.val := by
  rw [List.map_map]; rfl

def clipFn {R : Data Ω} {e c : Ω} (f : Map R e c true) (t : Point e) (d : Ω)
    (hd : (f.fn t).val = d) (x : Point t.val) : Point d :=
  ⟨(f.fn (lift t x)).val, (show (f.fn (lift t x)).val ≤ (f.fn t).val from
      f.mono.monotone (show lift t x ≤ t from x.prop)).trans_eq hd⟩

theorem clipFn_lt {R : Data Ω} {e c : Ω} (f : Map R e c true) (t : Point e) (d : Ω)
    (hd : (f.fn t).val = d) (x : Point t.val) (hx : x.val < t.val) :
    (clipFn f t d hd x).val < d :=
  (show (f.fn (lift t x)).val < (f.fn t).val from
    f.mono (show lift t x < t from hx)).trans_eq hd

/-- Restrict a high map to the initial segment up to `t`, in either view.
`d` names the image of `t`. -/
def clip {R : Data Ω} {e c : Ω} (f : Map R e c true) (t : Point e) (d : Ω)
    (hd : (f.fn t).val = d) (high : Bool) : Map R t.val d high where
  fn := clipFn f t d hd
  mono := fun x y xy => f.mono (show lift t x < lift t y from xy)
  fwd := by
    intro zs l v
    obtain ⟨vr, vm⟩ := v
    have src : view R e true (zs.map (lift t)) l := by
      refine ⟨by rw [lift_vals]; exact vr, ?_⟩
      by_cases one : l = 1
      · exact Or.inr ⟨rfl, one⟩
      · left
        rcases vm with small | ⟨_, one'⟩
        · intro x hx
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
          exact (small z hz).trans_le t.prop
        · exact absurd one' one
    have out := f.fwd _ l src
    have eq : ((zs.map (lift t)).map f.fn).map Subtype.val =
        (zs.map (clipFn f t d hd)).map Subtype.val := by
      simp only [List.map_map]; rfl
    refine ⟨by rw [← eq]; exact out.1, ?_⟩
    rcases vm with small | right
    · left
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact clipFn_lt f t d hd z (small z hz)
    · exact Or.inr right
  back := by
    classical
    intro F
    let liftC (y : Point d) : Point c :=
      ⟨y.val, y.prop.trans (hd ▸ (f.fn t).prop)⟩
    have liftC_inj : Function.Injective liftC := by
      intro y z h
      apply Subtype.ext
      have := congrArg Subtype.val h
      simpa [liftC] using this
    let G : Finset (Point c) := insert (f.fn t) (F.map ⟨liftC, liftC_inj⟩)
    have topG : f.fn t ∈ G := Finset.mem_insert_self _ _
    have memG (y : Point d) (hy : y ∈ F) : liftC y ∈ G :=
      Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hy)
    obtain ⟨g, gm, gp, gr⟩ := f.back G
    have gt : g (f.fn t) = t := gp _ topG t rfl
    have below (y : Point d) (hy : y ∈ F) : (g (liftC y)).val ≤ t.val := by
      have le : liftC y ≤ f.fn t := by
        change y.val ≤ (f.fn t).val
        rw [hd]; exact y.prop
      rcases lt_or_eq_of_le le with lt | eq
      · have := gm _ (memG y hy) _ topG lt
        rw [gt] at this
        exact this.le
      · rw [eq, gt]
    have belowLt (y : Point d) (hy : y ∈ F) (lt : y.val < d) : (g (liftC y)).val < t.val := by
      have l2 : liftC y < f.fn t := by
        change y.val < (f.fn t).val
        rw [hd]; exact lt
      have := gm _ (memG y hy) _ topG l2
      rw [gt] at this
      exact this
    let h (y : Point d) : Point t.val := ⟨min (g (liftC y)).val t.val, min_le_right _ _⟩
    have hv (y : Point d) (hy : y ∈ F) : (h y).val = (g (liftC y)).val :=
      min_eq_left (below y hy)
    refine ⟨h, ?_, ?_, ?_⟩
    · intro x hx y hy xy
      change (h x).val < (h y).val
      rw [hv x hx, hv y hy]
      exact gm _ (memG x hx) _ (memG y hy) xy
    · intro x hx p hp
      apply Subtype.ext
      have eq : f.fn (lift t p) = liftC x := by
        apply Subtype.ext
        have := congrArg Subtype.val hp
        exact this
      have := gp _ (memG x hx) (lift t p) eq
      change min (g (liftC x)).val t.val = p.val
      rw [this]
      exact min_eq_left p.prop
    · intro zs l v sub
      obtain ⟨vr, vm⟩ := v
      have wsv : (zs.map liftC).map Subtype.val = zs.map Subtype.val := by
        rw [List.map_map]; rfl
      have src : view R c true (zs.map liftC) l := by
        refine ⟨by rw [wsv]; exact vr, ?_⟩
        rcases vm with small | ⟨_, one⟩
        · left
          intro w hw
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
          exact (small y hy).trans_le (hd ▸ (f.fn t).prop)
        · exact Or.inr ⟨rfl, one⟩
      have inG : ∀ w ∈ zs.map liftC, w ∈ G := by
        intro w hw
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
        exact memG y (sub y hy)
      have out := (gr _ l src inG).1
      have eq : ((zs.map liftC).map g).map Subtype.val = (zs.map h).map Subtype.val := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro y hy
        exact (hv y (sub y hy)).symm
      refine ⟨by rw [← eq]; exact out, ?_⟩
      rcases vm with small | right
      · left
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        rw [hv x (sub x hx)]
        exact belowLt x (sub x hx) (small x hx)
      · exact Or.inr right

@[simp] theorem clip_apply {R : Data Ω} {e c : Ω} (f : Map R e c true) (t : Point e) (d : Ω)
    (hd : (f.fn t).val = d) (high : Bool) (x : Point t.val) :
    ((clip f t d hd high).fn x).val = (f.fn (lift t x)).val := rfl

end LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.fact_iff_candidate
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.system
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.clip

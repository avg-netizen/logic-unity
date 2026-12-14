import LogicUnity.CrossRepo.ReflectionDiagramLanguage

/-! Canonical full row facts from two views of the same ordered relational
structure. The early stage reads only lower tops; the late stage can also
read step one at its own cap, never another late fact there. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open FirstOrder
open ReflectionCompletion.ShapedFacts

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

abbrev Point (d : Ω) := Set.Iic d
abbrev Data (Ω : Type*) := List Ω → ℕ → Prop

def view (R : Data Ω) (d : Ω) (high : Bool) : Data (Point d) :=
  fun xs l => R (xs.map Subtype.val) l ∧ ((∀ x ∈ xs, x.val < d) ∨ (high = true ∧ l = 1))

abbrev Map (R : Data Ω) (e c : Ω) (high : Bool) :=
  @FirstOrder.Language.ElementaryEmbedding DiagramLanguage.language
    (Point e) (Point c) (DiagramLanguage.structureOf (view R e high))
    (DiagramLanguage.structureOf (view R c high))

/-- Write the underlying function without making a particular view the
ambient typeclass instance of the ordinal subtype. -/
def Map.fn {R : Data Ω} {e c : Ω} {high : Bool} (f : Map R e c high) : Point e → Point c :=
  @FirstOrder.Language.ElementaryEmbedding.toFun DiagramLanguage.language (Point e) (Point c)
    (DiagramLanguage.structureOf (view R e high)) (DiagramLanguage.structureOf (view R c high)) f

structure Pins {e c : Ω} (f : Point e → Point c) (a : Ω) (xs : List Ω) (l : ℕ) : Prop where
  fixed : ∀ (x : Point e), x.val < a → (f x).val = x.val
  row : ∀ i (x : Point e) y, xs[i]? = some x.val → xs[i+l]? = some y → (f x).val = y
  cap : (f ⟨e,le_rfl⟩).val = c

def Witness {e c : Ω} (R₀ : Data (Point e)) (R₁ : Data (Point c))
    (a : Ω) (xs : List Ω) (l : ℕ) : Prop :=
  ∃ f : @FirstOrder.Language.ElementaryEmbedding DiagramLanguage.language
      (Point e) (Point c) (DiagramLanguage.structureOf R₀) (DiagramLanguage.structureOf R₁),
    Pins (@FirstOrder.Language.ElementaryEmbedding.toFun DiagramLanguage.language
      (Point e) (Point c) (DiagramLanguage.structureOf R₀) (DiagramLanguage.structureOf R₁) f) a xs l

def candidate (R : Data Ω) (c : Ω) (xs : List Ω) (l : ℕ) (high : Bool) : Prop :=
  Shape xs l ∧ 3 ≤ xs.length ∧
  ∃ a e, xs.head? = some a ∧ xs[xs.length - 1 - l]? = some e ∧ e < c ∧
    Witness (view R e high) (view R c high) a xs l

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

/-- At each view in the recursion the interpreted predicate agrees
with the globally defined fact, with exactly that view's mask. -/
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

/-- Every globally true fact has a pinned elementary map of the
globally interpreted (but clipped) views. -/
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

/-- All lower test facts are visible in both modes. -/
theorem reflect_with_map_bounded {a e c : Ω} {xs : List Ω} {l : ℕ} {high : Bool}
    (f : Map Fact e c high) (P : Pins f.fn a (xs ++ [c]) l) (ae : a ≤ e)
    (F : Finset Ω) (below : ∀ x ∈ F, x < c)
    (source_le : ∀ i x y, xs[i]? = some x → xs[i+l]? = some y → x ≤ e) :
    ∃ h : Ω → Ω, (∀ x ∈ F, h x ≤ e) ∧ (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, x < a → h x = x) ∧
      (∀ i x y, xs[i]? = some x → xs[i+l]? = some y → y ∈ F → h y = x) ∧
      (∀ ys m, Fact ys m → (∀ y ∈ ys, y ∈ F) → Fact (ys.map h) m) := by
  classical
  let v (x : F) : Point c := ⟨x.val, (below x.val x.prop).le⟩
  have hs (zs : List (Point c)) (l : ℕ) (z : view Fact c high zs l) :
      zs.Pairwise (· < ·) ∧ l < zs.length := by
    obtain ⟨pair,_,fit⟩ := (fact_shape z.1).1
    rw [List.pairwise_map] at pair
    exact ⟨pair,by simpa only [List.length_map] using fit⟩
  obtain ⟨g,gm,gp,gr⟩ := DiagramLanguage.reflect_shaped_diagram
    (view Fact e high) (view Fact c high) f v hs
  let h (x : Ω) := if hx : x ∈ F then (g ⟨x,hx⟩).val else x
  have eh (x : Ω) (hx : x ∈ F) : h x = (g ⟨x,hx⟩).val := dif_pos hx
  have pinned (x : Ω) (hx : x ∈ F) (p : Point e) (eq : (f.fn p).val = x) :
      h x = p.val := by
    rw [eh x hx]
    have pair : v ⟨x,hx⟩ = f.fn p := Subtype.ext eq.symm
    exact congrArg Subtype.val (gp ⟨x,hx⟩ p pair)
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [eh x hx]
    exact (g ⟨x,hx⟩).prop
  · intro x hx y hy xy
    rw [eh x hx,eh y hy]
    exact gm ⟨x,hx⟩ ⟨y,hy⟩ xy
  · intro x hx xa
    exact pinned x hx ⟨x,xa.le.trans ae⟩ (P.fixed _ xa)
  · intro i x y ax ay hy
    have xi := List.getElem?_append_left (l₂ := [c])
      (List.getElem?_eq_some_iff.mp ax).1
    have yi := List.getElem?_append_left (l₂ := [c])
      (List.getElem?_eq_some_iff.mp ay).1
    rw [ax] at xi
    rw [ay] at yi
    exact pinned y hy ⟨x,source_le i x y ax ay⟩ (P.row i _ _ xi yi)
  · intro ys m old supports
    let zs : List F := ys.attach.map (fun x => ⟨x.val,supports x.val x.prop⟩)
    have eq : (zs.map v).map Subtype.val = ys := by
      simp only [zs, List.map_map]
      exact List.attach_map_subtype_val ys
    have visible : view Fact c high (zs.map v) m := by
      refine ⟨by rwa [eq],Or.inl ?_⟩
      intro x hx
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
      exact below _ w.prop
    have moved := (gr zs m visible).1
    have map_eq : (zs.map g).map Subtype.val = ys.map h := by
      simp only [zs,List.map_map]
      calc
        _ = ys.attach.map (h ∘ Subtype.val) := by
          apply List.map_congr_left
          intro x hx
          exact (eh x.val (supports x.val x.prop)).symm
        _ = _ := by rw [← List.map_map, List.attach_map_subtype_val]
    rwa [map_eq] at moved

theorem reflect_with_map {a e c : Ω} {xs : List Ω} {l : ℕ} {high : Bool}
    (f : Map Fact e c high) (P : Pins f.fn a (xs ++ [c]) l) (ae : a ≤ e)
    (F : Finset Ω) (below : ∀ x ∈ F, x < c)
    (source_le : ∀ i x y, xs[i]? = some x → xs[i+l]? = some y → x ≤ e) :
    ∃ h : Ω → Ω, (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, x < a → h x = x) ∧
      (∀ i x y, xs[i]? = some x → xs[i+l]? = some y → y ∈ F → h y = x) ∧
      (∀ ys m, Fact ys m → (∀ y ∈ ys, y ∈ F) → Fact (ys.map h) m) := by
  obtain ⟨h,_,good⟩ := reflect_with_map_bounded f P ae F below source_le
  exact ⟨h,good⟩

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
  have source_le : ∀ i x y, xs[i]? = some x → xs[i+l]? = some y → x ≤ e := by
    intro i x y ax ay
    have xb := (List.getElem?_eq_some_iff.mp ax).1
    have yb := (List.getElem?_eq_some_iff.mp ay).1
    have lift : (xs ++ [c])[i]? = some x := by rwa [List.getElem?_append_left xb]
    apply le_idx i x lift
    simp only [dist,List.length_append,List.length_singleton]
    omega
  obtain ⟨h,hb,hm,hf,hp,hr⟩ := reflect_with_map_bounded f pins ae F before source_le
  refine ⟨h,fun x hx => (hb x hx).trans_lt ec,hm,?_,hp,hr⟩
  intro x hx cut
  apply hf x hx
  apply cut a
  have nonempty : xs ≠ [] := by intro eq; simp [eq] at enough
  have hda : xs.head? = some a := by simpa only [List.head?_append_of_ne_nil _ nonempty] using hd
  exact List.mem_of_head? hda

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
  let X : List (Point x₂) := [⟨x₀,x0⟩,⟨x₁,x1⟩,⟨x₂,le_rfl⟩]
  have win : view Fact x₂ true X 1 := ⟨prior,Or.inr ⟨rfl,rfl⟩⟩
  have F := (DiagramLanguage.map_row_iff (view Fact x₂ true) (view Fact c true) f X 1).2 win
  have a₀ : (Map.fn (R := Fact) (high := true) f ⟨x₀,x0⟩).val = a := pins.row 0 _ _ rfl rfl
  have a₁ : (Map.fn (R := Fact) (high := true) f ⟨x₁,x1⟩).val = b := pins.row 1 _ _ rfl rfl
  have a₂ : (Map.fn (R := Fact) (high := true) f ⟨x₂,le_rfl⟩).val = c := pins.cap
  have left := F.1
  change Fact [(Map.fn (R := Fact) (high := true) f ⟨x₀,x0⟩).val,(Map.fn (R := Fact) (high := true) f ⟨x₁,x1⟩).val,(Map.fn (R := Fact) (high := true) f ⟨x₂,le_rfl⟩).val] 1 at left
  simpa only [a₀,a₁,a₂] using left

/-- The full reflection and pointer interface, without requiring a seed. -/
noncomputable def system : Sys Ω where
  Fact := Fact
  reflect := reflect_fact
  pointer := pointer_fact

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.fact_iff_candidate

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.system

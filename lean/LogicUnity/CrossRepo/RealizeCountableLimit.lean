import LogicUnity.CrossRepo.RealizeForwardProduct

/-!
# Countable direct limits on slots

A cone of injections covering the target is already a colimit. For
regular profiles, bounded propagation is equivalent to bounded orbits
of the critical indices, or to any strict cocone into the slots.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open Filter Topology LaverDoughertyJech AppDyadicCritical RealizeDyadicSlots

section Chain

variable {X Y Z : Type*} {d : ℕ → X → X} {l : ℕ → X → Y}

def Compatible (d : ℕ → X → X) (l : ℕ → X → Y) :=
  ∀ i x, l (i+1) (d i x) = l i x

theorem Compatible.push {g : ℕ → X → Z} (a : Compatible d l) (b : Compatible d g)
    {i j : ℕ} (p : i ≤ j) (x : X) :
    ∃ y, l j y = l i x ∧ g j y = g i x := by
  induction j,p using Nat.le_induction with
  | base => exact ⟨x,rfl,rfl⟩
  | succ j _ ih =>
    obtain ⟨y,u,v⟩ := ih
    exact ⟨d j y,(a j y).trans u,(b j y).trans v⟩

theorem Compatible.joint {g : ℕ → X → Z} (a : Compatible d l) (b : Compatible d g)
    (i j : ℕ) (x y : X) :
    ∃ m u v, l m u = l i x ∧ l m v = l j y ∧ g m u = g i x ∧ g m v = g j y := by
  obtain ⟨u,c,e⟩ := a.push b (le_max_left i j) x
  obtain ⟨v,s,h⟩ := a.push b (le_max_right i j) y
  exact ⟨_,u,v,c,s,e,h⟩

theorem Compatible.colimit (a : Compatible d l) (inj : ∀ i, Function.Injective (l i))
    (full : ∀ y, ∃ i x, l i x = y) (g : ℕ → X → Z) (b : Compatible d g) :
    ∃! G : Y → Z, ∀ i x, G (l i x) = g i x := by
  choose k w e using full
  let G (y : Y) := g (k y) (w y)
  refine ⟨G,?_,?_⟩
  · intro i x
    obtain ⟨m,u,v,c,s,p,q⟩ := a.joint b (k (l i x)) i (w (l i x)) x
    have eq := inj m ((c.trans (e _)).trans s.symm)
    exact p.symm.trans (eq ▸ q)
  · intro F t
    funext y
    have h := t (k y) (w y)
    rwa [e] at h

theorem Compatible.strict [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
    (a : Compatible d l) (m : ∀ i, StrictMono (l i)) (full : ∀ y, ∃ i x, l i x = y)
    {g : ℕ → X → Z} (b : Compatible d g) (s : ∀ i, StrictMono (g i))
    {G : Y → Z} (e : ∀ i x, G (l i x) = g i x) : StrictMono G := by
  intro x y h
  obtain ⟨i,u,rfl⟩ := full x
  obtain ⟨j,v,rfl⟩ := full y
  obtain ⟨r,p,q,c,t,f,w⟩ := a.joint b i j u v
  rw [←c,←t] at h
  rw [e,e,←f,←w]
  exact s r ((m r).lt_iff_lt.mp h)

end Chain

variable {x y : Point}

@[simp] theorem image_id (k : ℕ) : image regular_top k = k :=
  le_antisymm (by simpa using (image_spec regular_top k _).mp le_rfl) (image_ge _ _)

theorem render_id : render regular_top = id := by
  funext i
  rw [render,image_id,top_app]
  exact encode i

theorem render_mono (r : Regular x) : StrictMono (render r) := by
  by_cases h : x = top
  · subst x
    rw [render_id]
    exact strictMono_id
  · exact (closed r (leveled_of_F (criterion.mpr ⟨_,h,r⟩))).mono

theorem render_congr (r : Regular x) (s : Regular y) (e : x = y) : render r = render s := by
  subst y
  rfl

theorem render_split (r : Regular x) (s : Regular y) :
    render (r.comp s) = render r ∘ render s := by
  by_cases h : x = top
  · subst x
    rw [render_id,Function.id_comp]
    exact render_congr _ _ (top_comp _)
  · exact render_comp r s (leveled_of_F (criterion.mpr ⟨_,h,r⟩))

theorem render_start (r : Regular x) (n : ℕ) :
    render r (start n) = start (image r n) := by
  have e : level (start n) = n := by rw [←mark_top,level_mark]
  have p : (word (label (start n))).val n = 2^n := by
    rw [←mark_top]
    change LaverFBridge.evalL n _ = _
    rw [decode,dyadic_eval,Proofs.III25.positiveResidue_identity (Nat.two_pow_pos _) le_rfl]
  have h := (app_top_iff x (word (label (start n))) (image r n)).mpr
    (by rw [width_image];exact p)
  simp only [render,e,h,Nat.sub_self,Nat.add_zero]

theorem render_eventually {f : ℕ → Point} (r : ∀ i, Regular (f i))
    (t : Tendsto f atTop (𝓝 top)) (j : ℕ) : ∀ᶠ i in atTop, render (r i) j = j := by
  filter_upwards [tends_iff_reads.mp t (image regular_top (level j) + 1)] with i e
  exact (render_eq_of_read regular_top (r i) e.symm (Nat.lt_succ_self _)).symm.trans
    (congrFun render_id j)

variable {f : ℕ → Point} (r : ∀ i, Regular (f i))

theorem prefix_regular (s i : ℕ) : (∀ j, Regular (f j)) → Regular (forward f s i) := by
  intro a
  induction i with
  | zero => exact regular_top
  | succ i ih => exact (a _).comp ih

theorem bounded_images :
    Bounded f ↔ ∀ k, ∃ n, ∀ i, image (prefix_regular 0 i r) k < n := by
  simp only [Bounded,←not_le,image_spec]

theorem leg_compatible (b : Bounded f) :
    Compatible (fun i => render (r i)) (fun i => render (leg_regular b i)) := by
  intro i j
  have e := render_congr ((leg_regular b (i+1)).comp (r i)) (leg_regular b i) (leg_step b i)
  rw [render_split] at e
  exact congrFun e j

theorem leg_cover (b : Bounded f) (j : ℕ) :
    ∃ i x, render (leg_regular b i) x = j := by
  obtain ⟨i,e⟩ := (render_eventually (leg_regular b) (tends_leg b) j).exists
  exact ⟨i,j,e⟩

theorem slot_colimit (b : Bounded f) {Y : Type*} (g : ℕ → ℕ → Y)
    (h : Compatible (fun i => render (r i)) g) :
    ∃! G : ℕ → Y, ∀ i x, G (render (leg_regular b i) x) = g i x :=
  (leg_compatible r b).colimit (fun _ => (render_mono _).injective) (leg_cover b) _ h

theorem slot_run {Y : Type*} (g : ℕ → ℕ → Y)
    (h : Compatible (fun i => render (r i)) g) (k i : ℕ) :
    g i (render (prefix_regular 0 i r) k) = g 0 k := by
  induction i with
  | zero =>
    change g 0 (render regular_top k) = _
    rw [render_id];rfl
  | succ i ih =>
    have e := render_split (r (0+i)) (prefix_regular 0 i r)
    change g (i+1) (render ((r (0+i)).comp (prefix_regular 0 i r)) k) = _
    rw [e,Function.comp_apply,render_congr (r (0+i)) (r i) (congrArg f (Nat.zero_add i)),h,ih]

theorem slot_cocone :
    (∃ g : ℕ → ℕ → ℕ, (∀ i, StrictMono (g i)) ∧
      Compatible (fun i => render (r i)) g) ↔ Bounded f := by
  refine ⟨?_,fun b => ⟨_,fun _ => render_mono _,leg_compatible r b⟩⟩
  rintro ⟨g,m,h⟩
  rw [bounded_images r]
  intro k
  refine ⟨g 0 (start k)+1,fun i => ?_⟩
  have e := slot_run r g h (start k) i
  rw [render_start] at e
  exact Nat.lt_succ_of_le ((start_mono.id_le _).trans (((m i).id_le _).trans_eq e))

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Compatible.colimit
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Compatible.strict
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.bounded_images
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.slot_colimit
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.slot_cocone

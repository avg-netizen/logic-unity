import LogicUnity.CrossRepo.ImageCoreCofinalLiftHull

/-!
# Signed finite maps between two collapsed hulls

An initial copy of each countable hull sits in any regular well-order.
The two copies agree below the first point with uncountably many
predecessors. Finite diagrams in the larger copy move back to the
smaller copy, with every named point of the smaller hull prescribed.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageInvariance

universe u v
variable {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
variable {Ω : Type v} [LinearOrder Ω] [WellFoundedLT Ω]
variable {p q r x y z : Λ} {B C : Set Λ} {f g : Λ → Ω}
variable {a b c : Ω} {F : Finset Ω}

structure Collapse (B : Set Λ) (f : Λ → Ω) : Prop where
  mono : ∀ x ∈ B, ∀ y ∈ B, x < y → f x < f y
  init : ∀ x ∈ B, ∀ a < f x, ∃ y ∈ B, f y = a
  facts : ∀ zs l, (∀ x ∈ zs, x ∈ B) → (Fact zs l ↔ Fact (zs.map f) l)

theorem DiagramHull.collapse (v : DiagramHull B) (reg : Reg Ω)
    (u : ∀ x : Λ, ∃ y, x < y) : ∃ f : Λ → Ω, Collapse B f := by
  classical
  haveI := v.count.to_subtype
  rcases InitialSeg.total (α:=B) (β:=Ω) (· < ·) (· < ·) with h|h
  · let f (x : Λ) := if i : x ∈ B then h ⟨x,i⟩ else ImageCoreStageOne.botI reg
    have fe (x) (i : x ∈ B) : f x = h ⟨x,i⟩ := dif_pos i
    have mono : StrictMono h := fun _ _ e => h.map_rel_iff.mpr e
    have ini : ∀ x a, a < h x → a ∈ Set.range h := fun _ _ e => h.mem_range_of_rel e
    refine ⟨f,?_,?_,?_⟩
    · intro x i y j l
      rw [fe _ i,fe _ j]
      exact mono l
    · intro x i a e
      rw [fe _ i] at e
      obtain ⟨y,k⟩ := ini _ _ e
      exact ⟨y,y.2,(fe _ y.2).trans k⟩
    intro zs l w
    obtain ⟨ys,e⟩ := lift_list zs w
    have k : zs.map f = ys.map h := by
      rw [← e,List.map_map]
      exact List.map_congr_left fun z _ => fe z z.2
    rw [k,← e,← hull_fact v.closed ys l]
    exact fact_initial mono ini (v.no_max u) ys l
  haveI : Countable Ω := h.injective.countable
  obtain ⟨b,w⟩ := reg Set.univ Set.countable_univ
  exact (w _ (Set.mem_univ b)).false.elim

theorem Collapse.lt_iff (k : Collapse B f) (i : x ∈ B) (j : y ∈ B) :
    f x < f y ↔ x < y := by
  refine ⟨fun t => lt_of_not_ge fun m => ?_,k.mono _ i _ j⟩
  rcases m.eq_or_lt with e|e
  · exact t.ne (congrArg f e.symm)
  exact t.not_gt (k.mono _ j _ i e)

theorem Collapse.inj (k : Collapse B f) (i : x ∈ B) (j : y ∈ B) (e : f x = f y) :
    x = y := by
  rcases lt_trichotomy x y with l|l|l
  exacts [((k.mono _ i _ j l).ne e).elim,l,((k.mono _ j _ i l).ne e.symm).elim]

theorem Collapse.small (k : Collapse B f) (v : DiagramHull B) (i : x ∈ B) :
    (Set.Iio (f x)).Countable :=
  (v.count.image f).mono fun _ l => k.init _ i _ l

theorem Collapse.agree (k : Collapse B f) (m : Collapse C g) (v : DiagramHull B)
    (bc : B ⊆ C) (i : x ∈ B) (s : (Set.Iio x).Countable) : f x = g x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases lt_trichotomy (f x) (g x) with l|l|l
    · obtain ⟨y,j,e⟩ := m.init _ (bc i) _ l
      have yx := (m.lt_iff j (bc i)).mp (e.trans_lt l)
      have u := v.down _ i s _ yx
      exact ((k.mono _ u _ i yx).ne
        ((ih y yx u (s.mono (fun _ t => t.trans yx))).trans e)).elim
    · exact l
    obtain ⟨y,j,e⟩ := k.init _ i _ l
    have yx := (k.lt_iff j i).mp (e.trans_lt l)
    exact ((m.mono _ (bc j) _ (bc i) yx).ne
      ((ih y yx j (s.mono (fun _ t => t.trans yx))).symm.trans e)).elim

theorem Collapse.moved (k : Collapse B f) (m : Collapse C g) (v : DiagramHull B)
    (bc : B ⊆ C) (i : p ∈ B) (s : ∀ x < p, (Set.Iio x).Countable)
    (j : q ∈ C) (u : q < p) (w : q ∉ B) : f p < g p := by
  have t : f p ≤ g q := by
    by_contra! l
    obtain ⟨y,h,e⟩ := k.init _ i _ l
    have yp := (k.lt_iff h i).mp (e.trans_lt l)
    have yq := m.inj (bc h) j ((k.agree m v bc h (s _ yp)).symm.trans e)
    exact w (yq ▸ h)
  exact t.trans_lt (m.mono _ j _ (bc i) u)

/-- Pull an arbitrary finite set of points in the larger copy through
the smaller hull. Every common point is sent to its own smaller image. -/
theorem Collapse.pull (k : Collapse B f) (m : Collapse C g) (v : DiagramHull B)
    (bc : B ⊆ C) (i : p ∈ B) (s : ∀ x < p, (Set.Iio x).Countable)
    (t : ∀ a ∈ F, ∃ x ∈ C, g x = a) :
    ∃ h, Copy (f p) F h ∧ ∀ x ∈ B, g x ∈ F → h (g x) = f x := by
  classical
  have inv (a : Ω) : ∃ x, a ∈ F → x ∈ C ∧ g x = a := by
    by_cases ha : a ∈ F
    · obtain ⟨y,j,e⟩ := t _ ha
      exact ⟨y,fun _ => ⟨j,e⟩⟩
    exact ⟨p,fun e => (ha e).elim⟩
  choose r hr using inv
  have sub (a) (j : a ∈ F) := Finset.mem_image_of_mem r j
  obtain ⟨u,su,bnd,e,keep⟩ := v.diagram (F.image r)
  let h := f ∘ u ∘ r
  have fix (x) (j : x ∈ B) (w : g x ∈ F) : h (g x) = f x := by
    have l := m.inj (hr _ w).1 (bc j) (hr _ w).2
    have o := sub _ w
    rw [l] at o
    simp only [h,Function.comp_apply,l,e _ o j]
  refine ⟨h,⟨?_,?_,?_⟩,fix⟩
  · intro a ia b ib ab
    have t' := (m.lt_iff (hr _ ia).1 (hr _ ib).1).mp
      ((hr _ ia).2.trans_lt (ab.trans_eq (hr _ ib).2.symm))
    exact k.mono _ (bnd _ (sub _ ia)) _ (bnd _ (sub _ ib))
      (su _ (sub _ ia) _ (sub _ ib) t')
  · intro a ia l
    obtain ⟨x,j,rfl⟩ := k.init _ i _ l
    have eq := k.agree m v bc j (s _ ((k.lt_iff j i).mp l))
    rw [eq] at ia ⊢
    exact (fix _ j ia).trans eq
  intro zs l onF
  have zsC (x) (j : x ∈ zs.map r) : x ∈ C := by
    obtain ⟨a,w,rfl⟩ := List.mem_map.mp j
    exact (hr _ (onF _ w)).1
  have zsR (x) (j : x ∈ zs.map r) : x ∈ F.image r := by
    obtain ⟨a,w,rfl⟩ := List.mem_map.mp j
    exact sub _ (onF _ w)
  have zsB (x) (j : x ∈ (zs.map r).map u) : x ∈ B := by
    obtain ⟨a,w,rfl⟩ := List.mem_map.mp j
    exact bnd _ (zsR _ w)
  have eq : (zs.map r).map g = zs := by
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) (fun _ j => (hr _ (onF _ j)).2)).trans (List.map_id _)
  have e' := (m.facts _ l zsC).symm.trans ((keep _ _ zsR).trans (k.facts _ _ zsB))
  rw [eq,List.map_map,List.map_map] at e'
  exact e'

theorem Collapse.pull_below (k : Collapse B f) (m : Collapse C g) (v : DiagramHull B)
    (bc : B ⊆ C) (i : p ∈ B) (s : ∀ x < p, (Set.Iio x).Countable)
    (j : z ∈ B) (t : ∀ a ∈ F, a < g z) :
    ∃ h, Copy (f p) F h ∧ (∀ a ∈ F, h a < f z) ∧
      ∀ x ∈ B, g x ∈ F → h (g x) = f x := by
  have l (a) (u : a ∈ insert (g z) F) : ∃ x ∈ C, g x = a := by
    rcases Finset.mem_insert.mp u with e|e
    · exact ⟨z,bc j,e.symm⟩
    exact m.init _ (bc j) _ (t _ e)
  obtain ⟨h,w,e⟩ := k.pull m v bc i s l
  have sub := Finset.subset_insert (g z) F
  have roof := Finset.mem_insert_self (g z) F
  exact ⟨h,ImageCoreStageOne.copy_mono_subset w sub,
    fun _ u => (w.1 _ (sub u) _ roof (t _ u)).trans_eq (e _ j roof),
    fun _ h t => e _ h (sub t)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.DiagramHull.collapse
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Collapse.agree
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Collapse.moved
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Collapse.pull_below

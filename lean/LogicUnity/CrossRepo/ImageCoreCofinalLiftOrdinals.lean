import LogicUnity.CrossRepo.ImageCoreCofinalLiftSetHull

/-!
# Triples above arbitrary small ordinals

Two set-sized hulls in the small ordinals followed by the natural
numbers contain a common point p just above all small ordinals. Their
collapses agree on each common point below p, and the second collapse
puts p strictly higher. Every finite diagram below the higher cut
pulls back exactly to the lower cut, giving a pin.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse

namespace SetHull

private abbrev O := Ordinal.{0}

section Pull
variable {Λ : Type 1} [LinearOrder Λ] [WellFoundedLT Λ]
variable {p q r x y z : Λ} {B C : Set Λ} {f g : Λ → O}
variable {a b c : O} {F : Finset O}
theorem agree (k : Collapse B f) (m : Collapse C g) (v : SetHull B)
    (bc : B ⊆ C) (i : x ∈ B) (s : _root_.Small.{0} (Set.Iio x)) : f x = g x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases lt_trichotomy (f x) (g x) with l|l|l
    · obtain ⟨y,j,e⟩ := m.init _ (bc i) _ l
      have yx := (m.lt_iff j (bc i)).mp (e.trans_lt l)
      have u := v.down _ i s _ yx
      exact ((k.mono _ u _ i yx).ne
        ((ih y yx u (small_subset (s:=Set.Iio x) (fun _ t => t.trans yx))).trans e)).elim
    · exact l
    obtain ⟨y,j,e⟩ := k.init _ i _ l
    have yx := (k.lt_iff j i).mp (e.trans_lt l)
    exact ((m.mono _ (bc j) _ (bc i) yx).ne
      ((ih y yx j (small_subset (s:=Set.Iio x) (fun _ t => t.trans yx))).symm.trans e)).elim

theorem moved (k : Collapse B f) (m : Collapse C g) (v : SetHull B)
    (bc : B ⊆ C) (i : p ∈ B) (s : ∀ x < p, _root_.Small.{0} (Set.Iio x))
    (j : q ∈ C) (u : q < p) (w : q ∉ B) : f p < g p := by
  have t : f p ≤ g q := by
    by_contra! l
    obtain ⟨y,h,e⟩ := k.init _ i _ l
    have yp := (k.lt_iff h i).mp (e.trans_lt l)
    have yq := m.inj (bc h) j ((agree k m v bc h (s _ yp)).symm.trans e)
    exact w (yq ▸ h)
  exact t.trans_lt (m.mono _ j _ (bc i) u)

/-- Pull an arbitrary finite set of points in the larger copy through
the smaller hull. Every common point is sent to its own smaller image. -/
theorem pull (k : Collapse B f) (m : Collapse C g) (v : SetHull B)
    (bc : B ⊆ C) (i : p ∈ B) (s : ∀ x < p, _root_.Small.{0} (Set.Iio x))
    (t : ∀ a ∈ F, ∃ x ∈ C, g x = a) :
    ∃ h, Copy (f p) F h ∧ ∀ x ∈ B, g x ∈ F → h (g x) = f x := by
  classical
  have inv (a : O) : ∃ x, a ∈ F → x ∈ C ∧ g x = a := by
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
    have eq := agree k m v bc j (s _ ((k.lt_iff j i).mp l))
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


theorem pin (k : Collapse B f) (m : Collapse C g) (v : SetHull B)
    (bc : B ⊆ C) (i : p ∈ B) (s : ∀ x < p, _root_.Small.{0} (Set.Iio x))
    (l : f p < g p) : Pin (f p) (g p) := by
  have e := cov_step reg_ordinal (g p)
  refine ⟨_,(triple_iff l e.1).mpr ?_⟩
  intro F j lt
  have sub (a) (u : a ∈ F) : ∃ x ∈ C, g x = a := by
    rcases (le_of_not_gt fun t => e.2 t (lt _ u)).lt_or_eq with h|h
    · exact m.init _ (bc i) _ h
    exact ⟨_,bc i,h.symm⟩
  obtain ⟨h,u,w⟩ := pull k m v bc i s sub
  refine ⟨_,posCopy_of_copy u,w _ i j,?_⟩
  intro a t
  rcases (le_of_not_gt fun t' => e.2 t' (lt _ t)).lt_or_eq with r|r
  · exact ((u.1 _ t _ j r).trans_eq (w _ i j)).trans (l.trans e.1)
  rw [r,w _ i j];exact l.trans e.1

end Pull

private abbrev World := O ⊕ₗ ℕ

private local instance wf : WellFoundedLT World :=
  ⟨Sum.lex_wf (wellFounded_lt (α:=O)) (wellFounded_lt (α:=ℕ))⟩

private def lo (x : O) : World := toLex (.inl x)
private def top : World := toLex (.inr 0)

private theorem ll {x y : O} : lo x < lo y ↔ x < y := Sum.Lex.inl_lt_inl_iff

private theorem lh (x : O) : lo x < top := Sum.Lex.inl_lt_inr _ _

private theorem nomax (x : World) : ∃ y, x < y := by
  rcases x with (x|i)
  · exact ⟨_,lh _⟩
  exact ⟨toLex (.inr (i+1)),Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self _)⟩

private theorem sm (x : World) (u : x < top) : _root_.Small.{0} (Set.Iio x) := by
  rcases x with (a|i)
  · refine small_subset (s:=lo '' Set.Iio a) ?_
    rintro (y|n) h
    · exact ⟨y,ll.mp h,rfl⟩
    exact (show ¬toLex (Sum.inr n) < lo a from
      (Sum.Lex.inl_lt_inr _ _).not_gt) h |>.elim
  exact (Nat.not_lt_zero i (Sum.Lex.inr_lt_inr_iff.mp u)).elim

private theorem lower {B : Set World} {f : World → O} {a : O}
    (k : Collapse B f) (v : SetHull B) (i : lo a ∈ B) : a ≤ f (lo a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_contra! l
    have e := ll.mpr l
    have j := v.down _ i (sm _ (lh a)) _ e
    exact (k.mono _ j _ i e).not_ge (ih _ l j)

theorem above (a : Ordinal.{0}) :
    ∃ x y z : Ordinal.{0}, a < x ∧ Fact [x,y,z] 1 := by
  obtain ⟨B,sub,v⟩ := exists_above (A:={top,lo a}) top (by infer_instance)
  have it := sub (show top ∈ ({top,lo a} : Set World) by simp)
  have ia := sub (show lo a ∈ ({top,lo a} : Set World) by simp)
  obtain ⟨f,k⟩ := v.collapse nomax
  have l := (lower k v ia).trans_lt (k.mono _ ia _ it (lh _))
  have miss : lo (f top) ∉ B := fun i =>
    (k.mono _ i _ it (lh _)).not_ge (lower k v i)
  haveI := v.small
  obtain ⟨C,m,w⟩ := exists_above (A:=insert (lo (f top)) B) top (by infer_instance)
  have bc : B ⊆ C := (Set.subset_insert _ _).trans m
  obtain ⟨g,d⟩ := w.collapse nomax
  have e := moved k d v bc it sm (m (Set.mem_insert _ _)) (lh _) miss
  obtain ⟨z,t⟩ := pin k d v bc it sm e
  exact ⟨_,_,z,l,t⟩

end SetHull

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SetHull.pin
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SetHull.above

import LogicUnity.CrossRepo.ImageCoreCofinalLiftTraces

/-!
# Removing all parameters below a stopped point from a reflection test

A single map on H suffices, provided its lower part can be realized
against every finite list of lower tests. On this formulation the
upper entries and the lower entries can be moved independently.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z q x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


def fallen (d : Ω) (H : Finset Ω) (h : Ω → Ω) : Finset Ω :=
  H.filter (fun x => h x < d)

omit [WellFoundedLT Ω] in
theorem mem_fallen : x ∈ fallen d H h ↔ x ∈ H ∧ h x < d := Finset.mem_filter

omit [WellFoundedLT Ω] in
theorem fallen_sub : fallen d H h ⊆ H := fun _ i => (mem_fallen.mp i).1

structure Plan (d c : Ω) (xs : List Ω) (l : ℕ) (H : Finset Ω) (h : Ω → Ω) : Prop where
  bound : ∀ x ∈ H, h x < c
  pos : PosCopy d H h
  fixed : ∀ x ∈ H, (∀ z ∈ xs, x < z) → h x = x
  pin : ∀ i a b, xs[i]? = some a → xs[i+l]? = some b → b ∈ H → h b = a
  echo : Echo d H (fallen d H h)

theorem plan_of_refl (s : Stopped d) (reach : Reach d c)
    (rangeXs : ∀ x ∈ xs, d ≤ x ∧ x < c)
    (u : Refl (BelowR Fact c) xs c l)
    (inside : ∀ x ∈ H, d ≤ x ∧ x < c) :
    ∃ h, Plan d c xs l H h := by
  obtain ⟨F,low,guard⟩ := trace_guard d H
  have sf : F ⊆ F ∪ H := Finset.subset_union_left
  have sh : H ⊆ F ∪ H := Finset.subset_union_right
  have lim (x) (i : x ∈ F ∪ H) : x < c :=
    (Finset.mem_union.mp i).elim (fun j => (low _ j).trans_le reach.1)
      (fun j => (inside _ j).2)
  obtain ⟨h,b,m,t,p,w⟩ := bounded_refl (fun _ i => (rangeXs _ i).2) u lim
  have pin (x) (i : x ∈ F) : h x = x :=
    t _ (sf i) (fun _ j => (low _ i).trans_le (rangeXs _ j).1)
  have k : PosCopy d (F ∪ H) h := by
    refine ⟨m,fun x i v => pin _ ?_,fun _ _ a j => w _ _ j a⟩
    exact (Finset.mem_union.mp i).resolve_right (fun o => v.not_ge (inside _ o).1)
  refine ⟨h,fun _ i => b _ (sh i),posCopy_mono_subset k sh,fun _ j => t _ (sh j),
    fun _ _ _ i j o => p _ _ _ i j (sh o),guard _ fallen_sub h ?_⟩
  have sub : fallen d H h ⊆ F ∪ H := fallen_sub.trans sh
  refine ⟨fun _ i _ j => m _ (sub i) _ (sub j),fun _ i => (mem_fallen.mp i).2,
    ?_,?_,fun _ _ a j => w _ _ j (fun _ i => sub (a _ i)),?_⟩
  · intro x i y j
    exact (pin _ j).symm.trans_lt (m _ (sf j) _ (sub i)
      ((low _ j).trans_le (inside _ (fallen_sub i)).1))
  · intro x i
    have r := inside _ (fallen_sub i)
    have tests : Tests F d x := by
      unfold Tests
      rw [low_type s low reach r.1 r.2.le]
      exact fun _ _ => id
    exact tests.transfer k sf low (sub i)
  intro ys n a z i j v
  have last : d ≤ h z := not_lt.mp fun b => j (mem_fallen.mpr ⟨i,b⟩)
  have e : Fact (ys.map h ++ [h z]) n := by
    rw [← List.map_singleton,← List.map_append]
    exact w _ _ v (fun y k => (List.mem_append.mp k).elim (fun t => sub (a _ t))
      (fun t => (List.mem_singleton.mp t).symm ▸ sh i))
  let L := (fallen d H h).image h
  have onL (x) (k : x ∈ ys.map h) : x ∈ L := by
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp k
    exact Finset.mem_image_of_mem h (a _ t)
  have bd (x) (k : x ∈ L) : x < d := by
    obtain ⟨_,t,rfl⟩ := Finset.mem_image.mp k
    exact (mem_fallen.mp t).2
  exact (show TerminalType L d (ys.map h) n from
    (low_type s bd reach last (b _ (sh i)).le) ▸
      (show TerminalType L (h z) (ys.map h) n from ⟨onL,e⟩)).2

def moved (d : Ω) (h f k : Ω → Ω) (x : Ω) : Ω :=
  if h x < d then k x else f (h x)

omit [WellFoundedLT Ω] in
theorem moved_low (t : h x < d) : moved d h f k x = k x := if_pos t
omit [WellFoundedLT Ω] in
theorem moved_high (t : d ≤ h x) : moved d h f k x = f (h x) := if_neg t.not_gt

/-- The high interval map need only preserve order and positive signs
strictly before the roof. -/
structure OnPrefix (d c e q : Ω) (f : Ω → Ω) : Prop where
  inside : ∀ x, d ≤ x → x < c → e ≤ f x ∧ f x < q
  strict : ∀ x y, d ≤ x → x < y → y < c → f x < f y
  positive : ∀ zs l, (∀ x ∈ zs, d ≤ x ∧ x < c) → Fact zs l → Fact (zs.map f) l

namespace Plan

variable (p : Plan d c xs l H h) (r : OnPrefix d c e q f)
variable (t : Trace e H (fallen d H h) L k)
include p r t

theorem strict (i : x ∈ H) (j : y ∈ H) (lt : x < y) :
    moved d h f k x < moved d h f k y := by
  have m := p.pos.1 _ i _ j lt
  rcases lt_or_ge (h y) d with u|u
  · rw [moved_low u,moved_low (m.trans u)]
    exact t.strict _ (mem_fallen.mpr ⟨i,m.trans u⟩) _ (mem_fallen.mpr ⟨j,u⟩) lt
  rw [moved_high u]
  rcases lt_or_ge (h x) d with v|v
  · rw [moved_low v]
    exact (t.low _ (mem_fallen.mpr ⟨i,v⟩)).trans_le (r.inside _ u (p.bound _ j)).1
  rw [moved_high v]
  exact r.strict _ _ v m (p.bound _ j)

theorem range (low : ∀ x ∈ L, x < e) (eq : e ≤ q) (i : x ∈ H) :
    moved d h f k x < q ∧ (∀ y ∈ L, y < moved d h f k x) ∧
      (moved d h f k x < e → Tests L e (moved d h f k x)) := by
  rcases lt_or_ge (h x) d with u|u
  · have j := mem_fallen.mpr ⟨i,u⟩
    rw [moved_low u]
    exact ⟨(t.low _ j).trans_le eq,t.high _ j,fun _ => t.test _ j⟩
  have m := r.inside _ u (p.bound _ i)
  rw [moved_high u]
  exact ⟨m.2,fun _ a => (low _ a).trans_le m.1,fun v => (v.not_ge m.1).elim⟩

theorem positive (s : Stopped d) (reach : Reach e q) (sub : ∀ x ∈ zs, x ∈ H)
    (v : Fact zs n) : Fact (zs.map (moved d h f k)) n := by
  by_cases high : ∀ x ∈ zs, d ≤ h x
  · have u := p.pos.2.2 _ _ sub v
    have inside (x) (i : x ∈ zs.map h) : d ≤ x ∧ x < c := by
      obtain ⟨a,j,rfl⟩ := List.mem_map.mp i
      exact ⟨high _ j,p.bound _ (sub _ j)⟩
    rw [List.map_congr_left (g:=f ∘ h) (fun _ i => moved_high (high _ i)),←List.map_map]
    exact r.positive _ _ inside u
  rcases lt_or_ge zs.length (n+2) with w|w
  · exact (fact_iff_shape_of_len_lt (by simpa using w)).mpr
      ((shape_map_iff_of_strictMonoOn (fun _ i _ j => p.strict r t i j) sub).mp (fact_shape v))
  push Not at high
  obtain ⟨a,i,u⟩ := high
  have m := Stopped.below s (p.pos.2.2 _ _ sub v) (by simpa) ⟨_,List.mem_map_of_mem i,u⟩
  have lower (x) (j : x ∈ zs.dropLast) : h x < d :=
    m _ (by rw [←List.map_dropLast];exact List.mem_map_of_mem j)
  have pre (x) (j : x ∈ zs.dropLast) : x ∈ fallen d H h :=
    mem_fallen.mpr ⟨sub _ (List.mem_of_mem_dropLast j),lower _ j⟩
  have ne : zs ≠ [] := by intro l; simp [l] at w
  have last := sub _ (List.getLast_mem ne)
  rw [← List.dropLast_append_getLast ne,List.map_append,List.map_singleton,
    List.map_congr_left (g:=k) (fun _ j => moved_low (lower _ j))]
  rcases lt_or_ge (h (zs.getLast ne)) d with b|b
  · rw [moved_low b,← List.map_singleton,← List.map_append,List.dropLast_append_getLast ne]
    apply t.positive _ _ _ v
    intro x j
    rw [← List.dropLast_append_getLast ne] at j
    exact (List.mem_append.mp j).elim (pre _) (fun z =>
      (List.mem_singleton.mp z).symm ▸ mem_fallen.mpr ⟨last,b⟩)
  rw [moved_high b]
  exact lift_fact (reach.trim (r.inside _ b (p.bound _ last)).1
    (r.inside _ b (p.bound _ last)).2.le) (t.endrow _ _ pre _ last
      (fun i => b.not_gt (mem_fallen.mp i).2) (by rwa [List.dropLast_append_getLast ne]))

end Plan

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.plan_of_refl
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Plan.positive


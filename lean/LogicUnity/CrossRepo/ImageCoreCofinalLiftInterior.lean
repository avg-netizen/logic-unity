import LogicUnity.CrossRepo.ImageCoreCofinalLiftDepthWindows

/-!
# Reflection strictly above the left end of a window

Adjoin the left endpoint to every challenge. A reflection test
whose prescribed labels are all strictly higher fixes it. The
whole response then stays in the matched interval. Consequently
the interior reflection tests need no comparison of terminal
patterns below the two endpoints.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


structure Interior (d c e q : Ω) (f g : Ω → Ω) : Prop where
  left : d < c
  right : Stopped e
  toQ : Reach e q
  push : OnPrefix d c e q f
  pull : OnPrefix e q d c g
  gf : ∀ x, d ≤ x → x < c → g (f x) = x
  fg : ∀ x, e ≤ x → x < q → f (g x) = x

namespace Interior
variable (w : Interior d c e q f g)
include w

theorem solve (lim : ∀ x ∈ xs, d < x ∧ x < c)
    (u : Refl (BelowR Fact c) xs c l) (inside : ∀ x ∈ G, e ≤ x ∧ x < q) :
    ∃ m, PosCopy e G m ∧ (∀ x ∈ G, e ≤ m x ∧ m x < q) ∧
      (∀ x ∈ G, (∀ z ∈ xs.map f, x < z) → m x = x) ∧
      ∀ i a b, (xs.map f)[i]? = some a → (xs.map f)[i+l]? = some b → b ∈ G → m b = a := by
  let H := insert d (G.image g)
  have sub (x) (i : x ∈ G) : g x ∈ H :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i)
  have idm : d ∈ H := Finset.mem_insert_self _ _
  have low (x) (i : x ∈ H) : d ≤ x ∧ x < c := by
    rcases Finset.mem_insert.mp i with rfl|j
    · exact ⟨le_rfl,w.left⟩
    obtain ⟨t,v,rfl⟩ := Finset.mem_image.mp j
    exact w.pull.inside _ (inside _ v).1 (inside _ v).2
  obtain ⟨h,b,r,t,p,v⟩ := bounded_refl (fun _ i => (lim _ i).2) u (fun _ i => (low _ i).2)
  have hd := t d idm (fun _ i => (lim _ i).1)
  have held (x) (i : x ∈ H) : d ≤ h x ∧ h x < c := by
    refine ⟨?_,b _ i⟩
    rcases (low _ i).1.eq_or_lt with rfl|j
    exacts [hd.ge,(hd.symm.trans_lt (r _ idm _ i j)).le]
  let m := f ∘ h ∘ g
  have map (x) (i : x ∈ G) := w.push.inside _ (held _ (sub x i)).1 (held _ (sub x i)).2
  refine ⟨m,⟨?_,fun _ i e => (e.not_ge (inside _ i).1).elim,?_⟩,map,?_,?_⟩
  · intro x i y j a
    exact w.push.strict _ _ (held _ (sub x i)).1 (r _ (sub _ i) _ (sub _ j)
      (w.pull.strict _ _ (inside _ i).1 a (inside _ j).2)) (held _ (sub y j)).2
  · intro ys n s k
    have b (x) (i : x ∈ ys.map g) : x ∈ H := by
      obtain ⟨z,j,rfl⟩ := List.mem_map.mp i
      exact sub _ (s _ j)
    have a := w.pull.positive _ _ (fun _ i => inside _ (s _ i)) k
    rw [show m = f ∘ h ∘ g from rfl,← List.map_map,← List.map_map]
    apply w.push.positive _ _ _ (v _ _ a b)
    intro x i
    obtain ⟨z,j,rfl⟩ := List.mem_map.mp i
    exact held _ (b _ j)
  · intro x i l
    have e : h (g x) = g x := by
      apply t _ (sub _ i)
      intro y j
      have a := lim _ j
      exact (w.pull.strict _ _ (inside _ i).1 (l _ (List.mem_map_of_mem j))
        (w.push.inside _ a.1.le a.2).2).trans_eq (w.gf _ a.1.le a.2)
    exact (congrArg f e).trans (w.fg _ (inside _ i).1 (inside _ i).2)
  intro n a b i j s
  simp only [List.getElem?_map,Option.map_eq_some_iff] at i j
  obtain ⟨x,ix,rfl⟩ := i
  obtain ⟨y,iy,rfl⟩ := j
  have a := lim y (List.mem_of_getElem? iy)
  have e := w.gf y a.1.le a.2
  have key : h (g (f y)) = x := by
    have q := sub _ s
    rw [e] at q ⊢
    exact p _ _ _ ix iy q
  exact congrArg f key

theorem refl (rangeXs : ∀ x ∈ xs, d < x ∧ x < c)
    (u : Refl (BelowR Fact c) xs c l) :
    Refl (BelowR Fact q) (xs.map f) q l := by
  intro F lim
  let L := F.filter (· < e)
  let G := F.filter (e ≤ ·)
  have low (x) (i : x ∈ L) := (Finset.mem_filter.mp i).2
  have hi (x) (i : x ∈ G) : e ≤ x ∧ x < q :=
    ⟨(Finset.mem_filter.mp i).2,lim x (Finset.mem_filter.mp i).1⟩
  obtain ⟨m,j,b,t,p⟩ := w.solve rangeXs u hi
  have sub : F ⊆ L ∪ G := by
    intro x i
    rcases lt_or_ge x e with a|a
    exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨i,a⟩),
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨i,a⟩)]
  let k := fun x => if x < e then x else m x
  have r (x) (i : x ∈ G) : ∀ zs n, TerminalType L x zs n → TerminalType L (m x) zs n := by
    rw [low_type w.right low w.toQ (hi _ i).1 (hi _ i).2.le,
      low_type w.right low w.toQ (b _ i).1 (b _ i).2.le]
    exact fun _ _ => id
  have a : PosCopy e F k := posCopy_mono_subset
    (pos_paste w.right low (fun _ i => (hi _ i).1)
      (fun _ i _ h => (low _ i).trans_le (b _ h).1) j r) sub
  have out (x) (i : x ∈ F) : k x < q := by
    unfold k
    split
    · exact lim _ i
    exact (b x (Finset.mem_filter.mpr ⟨i,le_of_not_gt (by assumption)⟩)).2
  refine ⟨k,a.1,?_,?_,?_⟩
  · intro x i z
    unfold k
    split
    · rfl
    exact t _ (Finset.mem_filter.mpr ⟨i,le_of_not_gt (by assumption)⟩) z
  · intro i x y a h s
    have he : e ≤ y := by
      obtain ⟨z,j,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      exact (w.push.inside _ (rangeXs _ j).1.le (rangeXs _ j).2).1
    rw [show k y = m y from if_neg he.not_gt]
    exact p _ _ _ a h (Finset.mem_filter.mpr ⟨s,he⟩)
  intro ys n t onF
  refine ⟨a.2.2 _ _ onF t.1,?_⟩
  intro y h
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? h)
  exact out _ (onF _ i)

end Interior

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Interior.solve
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Interior.refl

import LogicUnity.CrossRepo.ImageCoreCofinalLiftPlans

/-!
# Arbitrary joint reflection across matched intervals

Once all signs below the roof agree, a single inclusion of the
terminal tests at the two bases suffices to transport Refl. The
argument is uniform in the number and arrangement of the pins.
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

structure Frame (d c e q : Ω) (f g : Ω → Ω) : Prop where
  left : Stopped d
  right : Stopped e
  toC : Reach d c
  toQ : Reach e q
  trace : TraceLe d e
  push : OnPrefix d c e q f
  pull : OnPrefix e q d c g
  gf : ∀ x, d ≤ x → x < c → g (f x) = x
  fg : ∀ x, e ≤ x → x < q → f (g x) = x

namespace Frame
variable (w : Frame d c e q f g)
include w

theorem echo (p : Plan d c xs l H h) (inside : ∀ x ∈ H, d ≤ x ∧ x < c) :
    Echo e H (fallen d H h) := by
  by_cases t : Through H (fallen d H h)
  · exact w.trace _ _ fallen_sub t p.echo
  have pre (x) (i : x ∈ fallen d H h) := inside x (fallen_sub i)
  exact echo_of_no_through w.right w.toQ t
    (fun _ i => w.push.inside _ (pre _ i).1 (pre _ i).2)
    (fun _ i _ j lt => w.push.strict _ _ (pre _ i).1 lt (pre _ j).2)
    (fun _ _ sub => w.push.positive _ _ (fun _ i => pre _ (sub _ i)))

theorem plan (rangeXs : ∀ x ∈ xs, d ≤ x ∧ x < c)
    (u : Refl (BelowR Fact c) xs c l)
    (low : ∀ x ∈ L, x < e) (inside : ∀ x ∈ G, e ≤ x ∧ x < q) :
    ∃ m, PosCopy e G m ∧ (∀ x ∈ G, m x < q) ∧ (∀ y ∈ L, ∀ x ∈ G, y < m x) ∧
      (∀ x ∈ G, ∀ zs n, TerminalType L x zs n → TerminalType L (m x) zs n) ∧
      (∀ x ∈ G, (∀ z ∈ xs.map f, x < z) → m x = x) ∧
      ∀ i a b, (xs.map f)[i]? = some a → (xs.map f)[i+l]? = some b → b ∈ G → m b = a := by
  let H := G.image g
  have sub (y) (i : y ∈ G) : g y ∈ H := Finset.mem_image_of_mem _ i
  have lim (x) (i : x ∈ H) : d ≤ x ∧ x < c := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact w.pull.inside _ (inside _ j).1 (inside _ j).2
  obtain ⟨h,p⟩ := plan_of_refl w.left w.toC rangeXs u lim
  obtain ⟨k,t⟩ := w.echo p lim L low
  let m := moved d h f k ∘ g
  have eq (x) (i : x ∈ G) : f (g x) = x := w.fg _ (inside _ i).1 (inside _ i).2
  have out (x) (i : x ∈ G) : m x < q ∧ (∀ y ∈ L, y < m x) ∧
      (m x < e → Tests L e (m x)) :=
    p.range w.push t low w.toQ.1 (sub _ i)
  refine ⟨m,⟨?_,?_,?_⟩,fun _ i => (out _ i).1,
    fun _ i _ j => (out _ j).2.1 _ i,?_,?_,?_⟩
  · exact fun _ i _ j lt => p.strict w.push t (sub _ i) (sub _ j)
      (w.pull.strict _ _ (inside _ i).1 lt (inside _ j).2)
  · exact fun _ i lt => (lt.not_ge (inside _ i).1).elim
  · intro ys n onG v
    have a := w.pull.positive _ _ (fun _ i => inside _ (onG _ i)) v
    unfold m
    rw [←List.map_map]
    apply p.positive w.push t w.left w.toQ _ a
    intro y i
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp i
    exact sub _ (onG _ j)
  · intro x i zs n
    rw [low_type w.right low w.toQ (inside _ i).1 (inside _ i).2.le]
    rcases lt_or_ge (m x) e with a|a
    · exact (out _ i).2.2 a _ _
    rw [low_type w.right low w.toQ a (out _ i).1.le]
    exact id
  · intro x i lt
    have a : h (g x) = g x := by
      apply p.fixed _ (sub _ i)
      intro y j
      have k := w.push.inside _ (rangeXs _ j).1 (rangeXs _ j).2
      exact (w.pull.strict _ _ (inside _ i).1 (lt _ (List.mem_map_of_mem j)) k.2).trans_eq
        (w.gf _ (rangeXs _ j).1 (rangeXs _ j).2)
    exact (moved_high ((lim _ (sub _ i)).1.trans_eq a.symm)).trans ((congrArg f a).trans (eq _ i))
  intro n a b i j s
  simp only [List.getElem?_map,Option.map_eq_some_iff] at i j
  obtain ⟨x,ix,rfl⟩ := i
  obtain ⟨y,iy,rfl⟩ := j
  have ix' := rangeXs x (List.mem_of_getElem? ix)
  have iy' := rangeXs y (List.mem_of_getElem? iy)
  have e := w.gf y iy'.1 iy'.2
  have key : h (g (f y)) = x := by
    have t := sub _ s
    rw [e] at t ⊢
    exact p.pin _ _ _ ix iy t
  exact (moved_high (ix'.1.trans_eq key.symm)).trans (congrArg f key)

theorem refl (rangeXs : ∀ x ∈ xs, d ≤ x ∧ x < c)
    (u : Refl (BelowR Fact c) xs c l) :
    Refl (BelowR Fact q) (xs.map f) q l := by
  intro F lim
  let L := F.filter (· < e)
  let G := F.filter (e ≤ ·)
  have low (x) (i : x ∈ L) := (Finset.mem_filter.mp i).2
  have hi (x) (i : x ∈ G) : e ≤ x ∧ x < q :=
    ⟨(Finset.mem_filter.mp i).2,lim x (Finset.mem_filter.mp i).1⟩
  obtain ⟨m,j,b,v,r,t,p⟩ := w.plan rangeXs u low hi
  have sub : F ⊆ L ∪ G := by
    intro x i
    rcases lt_or_ge x e with a|a
    exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨i,a⟩),
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨i,a⟩)]
  let k := fun x => if x < e then x else m x
  have d : PosCopy e F k := posCopy_mono_subset
    (pos_paste w.right low (fun _ i => (hi _ i).1) v j r) sub
  have out (x) (i : x ∈ F) : k x < q := by
    unfold k
    split
    · exact lim _ i
    exact b x (Finset.mem_filter.mpr ⟨i,le_of_not_gt (by assumption)⟩)
  refine ⟨k,d.1,?_,?_,?_⟩
  · intro x i z
    unfold k
    split
    · rfl
    exact t _ (Finset.mem_filter.mpr ⟨i,le_of_not_gt (by assumption)⟩) z
  · intro i x y a h s
    have he : e ≤ y := by
      obtain ⟨z,j,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      exact (w.push.inside _ (rangeXs _ j).1 (rangeXs _ j).2).1
    rw [show k y = m y from if_neg he.not_gt]
    exact p _ _ _ a h (Finset.mem_filter.mpr ⟨s,he⟩)
  intro ys n t onF
  refine ⟨d.2.2 _ _ onF t.1,?_⟩
  intro y h
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? h)
  exact out _ (onF _ i)

end Frame

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Frame.plan
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Frame.refl


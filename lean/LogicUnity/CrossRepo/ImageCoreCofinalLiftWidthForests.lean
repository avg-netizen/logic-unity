import LogicUnity.CrossRepo.ImageCoreCofinalLiftWidthChains

/-!
# Ordered forests with full width on every edge

Minimize the vertices subject to the required widths. If a vertex
can reach a later non-descendant, compress all points before that
non-descendant. Contiguity ensures that every prescribed edge with
a moved head also has a moved or earlier target. Thus non-descendants
are outside reach while all descendants have the prescribed width.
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


variable {reg : Reg Ω} {P : Ω → Ω → Prop} {u : Ω → Ω}

structure PrefixCompression (reg : Reg Ω) (F G : Finset Ω) (b c : Ω)
    (n : ℕ) (g : Ω → Ω) : Prop where
  fix : ∀ x ∈ G, x < b → g x = x
  tail : ∀ x, c ≤ x → g x = x
  small : ∀ x ∈ G, x < c → g x < b
  strict : ∀ x ∈ G, ∀ y ∈ G, x < y → g x < g y
  tests : ∀ x ∈ G, ∀ d, Tests F d x → Tests F d (g x)
  width : ∀ x ∈ G, ∀ y ∈ G, y < c → Width reg n x y → Width reg n (g x) (g y)

theorem prefix_compression (reg : Reg Ω) (G : Finset Ω) (n : ℕ)
    (s : Reach b c) (lim : ∀ y, ¬ y ⋖ c) (low : ∀ x ∈ F, x < b) :
    ∃ g, PrefixCompression reg F G b c n g := by
  let W := (F ∪ runs reg G (n+1)).filter (· < c)
  have l : F ⊆ W := fun _ j => Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ j,(low _ j).trans_le s.1⟩
  have r (x) (i : x ∈ G) (t : x < c) : x ∈ W :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (subset_runs reg G (n+1) i),t⟩
  obtain ⟨f,h,m⟩ := s.2 W (fun _ j => (Finset.mem_filter.mp j).2)
  let g x := if x < c then f x else x
  have init (x) (e : x < c) : g x = f x := if_pos e
  have tail (x) (e : c ≤ x) : g x = x := if_neg e.not_gt
  have small (x) (i : x ∈ G) (e : x < c) : g x < b :=
    (init x e).trans_lt (m _ (r x i e))
  refine ⟨g,fun x i e => (init x (e.trans_le s.1)).trans
    (h.2.1 _ (r x i (e.trans_le s.1)) e),tail,small,?_,?_,?_⟩
  · intro x i y j e
    rcases lt_or_ge y c with t|t
    · rw [init x (e.trans t),init y t]
      exact h.1 _ (r _ i (e.trans t)) _ (r _ j t) e
    rw [tail y t]
    rcases lt_or_ge x c with k|k
    · exact (small _ i k).trans_le (s.1.trans t)
    rwa [tail x k]
  · intro x i d v
    rcases lt_or_ge x c with t|t
    · rw [init _ t];exact v.transfer h l low (r _ i t)
    rwa [tail _ t]
  intro x i y j e k
  rw [init _ (k.lt.trans e),init _ e]
  exact k.map h (r _ i (k.lt.trans e)) (fun z q => Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (runs_mem reg j q),run_below reg e lim z⟩)

theorem WidthStock.lower (t : WidthStock reg F G a b d n P f u) (k : Forest G P)
    (low : ∀ y ∈ F, y ≤ b) (i : x ∈ G) (j : y ∈ G) (e : x < y)
    (v : ¬ P x y) (before : ∀ z ∈ G, x < z → z < y → P x z) (s : Reach (f x) (f y)) :
    ∃ g w, WidthStock reg F G a b d n P g w ∧ g x < f x ∧
      ∀ z ∈ G, z < x → g z = f z := by
  let H := insert a (G.image f ∪ G.image u)
  have ia : a ∈ H := Finset.mem_insert_self _ _
  have jf (z) (r : z ∈ G) : f z ∈ H :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem f r))
  have ju (z) (r : z ∈ G) : u z ∈ H :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem u r))
  obtain ⟨g,p⟩ := prefix_compression reg H n s (t.out _ j).pin.no_prev
    (fun _ h => (low _ h).trans_lt (t.above.trans (t.roots _ i).lt))
  have fix := p.fix _ ia (t.roots _ i).lt
  have keep (z) (h : z ∈ G) (m : z < x) : g (f z) = f z := p.fix _ (jf _ h) (t.strict h i m)
  refine ⟨g ∘ f,g ∘ u,⟨t.above,?_,?_,?_,
    fun _ h _ l w => p.strict _ (ju _ h) _ (jf _ l) (t.sep _ h _ l w),?_,
    fun _ h => p.tests _ (jf _ h) _ (t.tests _ h)⟩,
    p.small _ (jf _ i) (t.strict i j e),keep⟩
  · intro z h
    change Width reg n a (g (f z))
    rcases lt_or_ge (f z) (f y) with l|l
    · exact fix ▸ p.width _ ia _ (jf _ h) l (t.roots _ h)
    rw [p.tail _ l];exact t.roots _ h
  · intro z h r o zr
    change Width reg n (g (f z)) (g (f r))
    rcases lt_or_ge r y with l|l
    · exact p.width _ (jf _ h) _ (jf _ o) (t.strict o j l) (t.edge _ h _ o zr)
    have lim : f y ≤ f r := l.eq_or_lt.elim (fun q => (congrArg f q).le)
      (fun q => (t.strict j o q).le)
    rw [p.tail _ lim]
    rcases lt_trichotomy z x with zx|zx|zx
    · rw [keep _ h zx];exact t.edge _ h _ o zr
    · have xr : P x r := zx ▸ zr
      exact (v (l.eq_or_lt.elim (fun m => m.symm ▸ xr)
        (fun m => k.contig _ i _ j _ o e m xr))).elim
    rcases lt_or_ge z y with zy|zy
    · have xz := before _ h zx zy
      have xr := k.trans _ i _ h _ o xz zr
      exact (v (l.eq_or_lt.elim (fun m => m.symm ▸ xr)
        (fun m => k.contig _ i _ j _ o e m xr))).elim
    have bound : f y ≤ f z := zy.eq_or_lt.elim (fun q => (congrArg f q).le)
      (fun q => (t.strict j h q).le)
    rw [p.tail _ bound]
    exact t.edge _ h _ o zr
  · intro z h
    change Width reg n (g (f z)) (g (u z))
    rcases lt_or_ge z y with l|l
    · exact p.width _ (jf _ h) _ (ju _ h) (t.sep _ h _ j l) (t.out _ h)
    have lim : f y ≤ f z := l.eq_or_lt.elim (fun q => (congrArg f q).le)
      (fun q => (t.strict j h q).le)
    rw [p.tail _ lim,p.tail _ (lim.trans (t.out _ h).lt.le)]
    exact t.out _ h
  intro z h
  change g (u z) < d
  rcases lt_or_ge (u z) (f y) with l|l
  · exact (p.small _ (ju _ h) l).trans (t.top i)
  rw [p.tail _ l]
  exact t.upper _ h


theorem WidthStock.exact_reach (t : WidthStock reg F G a b d n P f u) (k : Forest G P)
    (low : ∀ y ∈ F, y ≤ b)
    (least : LexLeast G (fun g => ∃ w, WidthStock reg F G a b d n P g w) f)
    (i : x ∈ G) (j : y ∈ G) (e : x < y) :
    Reach (f x) (f y) ↔ P x y := by
  refine ⟨?_,fun p => (t.edge _ i _ j p).pin.reach⟩
  intro s
  by_contra v
  let A := {z | z ∈ G ∧ x < z ∧ ¬ P x z}
  have m : y ∈ A := ⟨j,e,v⟩
  let z := wellFounded_lt.min A ⟨y,m⟩
  have hz : z ∈ A := wellFounded_lt.min_mem A _
  have zy : z ≤ y := wellFounded_lt.min_le m
  have first (r) (h : r ∈ G) (l : x < r) (q : r < z) : P x r :=
    of_not_not (fun n => wellFounded_lt.not_lt_min A ⟨h,l,n⟩ q)
  have u' : f z ≤ f y := zy.eq_or_lt.elim (fun q => (congrArg f q).le)
    (fun q => (t.strict hz.1 j q).le)
  obtain ⟨g,w,h,l,r⟩ := t.lower k low i hz.1 hz.2.1 hz.2.2 first
    (s.trim (t.strict i hz.1 hz.2.1).le u')
  exact l.not_ge (least.2 _ i g ⟨w,h⟩ r)

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem Forest.full_width (k : Forest G P) (n : ℕ) (low : ∀ y ∈ F, y ≤ b) (bd : b < D) :
    ∃ a f u, WidthStock reg F G a b D n P f u ∧
      ∀ x ∈ G, ∀ y ∈ G, x < y → (Reach (f x) (f y) ↔ P x y) := by
  obtain ⟨a,g,w,t⟩ := k.stock reg n (fun _ i => (low _ i).trans_lt bd) bd
  obtain ⟨f,r⟩ := exists_lex G (fun h => ∃ v, WidthStock reg F G a b D n P h v)
    ⟨g,w,t⟩
  obtain ⟨u,m⟩ := r.1
  exact ⟨a,f,u,m,fun _ i _ j e => m.exact_reach k low r i j e⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.prefix_compression
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.WidthStock.lower
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Forest.full_width

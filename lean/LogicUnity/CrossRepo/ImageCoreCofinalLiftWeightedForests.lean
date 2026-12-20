import LogicUnity.CrossRepo.ImageCoreCofinalLiftWidthForests

/-!
# Independent width bounds at the vertices of an ordered forest

At each vertex with weight w, retain widths through w and prohibit
larger widths globally. The root witness survives with width w+1.
Consequently the next w+1 points cannot be pivots for any of the
chosen heads. The entire forest retains its reach relation.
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


variable {reg : Reg Ω} {P : Ω → Ω → Prop} {u : Ω → Ω} {w : Ω → ℕ}

structure WeightedForest (reg : Reg Ω) (F G : Finset Ω) (a b d : Ω)
    (P : Ω → Ω → Prop) (w : Ω → ℕ) (f : Ω → Ω) : Prop where
  above : b < a
  root : ∀ x ∈ G, Width reg (w x + 1) a (f x)
  inside : ∀ x ∈ G, ∀ j ≤ w x + 1, Inside F b d (run reg (f x) j)
  cap : ∀ x ∈ G, Cap reg (w x) (f x)
  out : ∀ x ∈ G, ∃ u < d, Width reg (w x) (f x) u
  strict : ∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y
  reach : ∀ x ∈ G, ∀ y ∈ G, x < y → (Reach (f x) (f y) ↔ P x y)
  width : ∀ x ∈ G, ∀ y ∈ G, x < y → ∀ m ≤ w y + 1,
    (Width reg m (f x) (f y) ↔ P x y ∧ m ≤ w x)

theorem Width.shift_target (k : Width reg m a y) (ey : b = y ∨ Width reg n b y)
    (v : m ≤ n+1) (l : a < b) : Width reg m a b := by
  rcases ey with rfl|t
  · exact k
  cases m with
  | zero => exact k.tree (t.mono (Nat.zero_le _)) l
  | succ i => exact k.tree_step (t.mono (Nat.le_of_succ_le_succ v)) l

theorem WidthStock.weighted (t : WidthStock reg F G a b d n P f u)
    (low : ∀ x ∈ F, x ≤ b) (lim : ∀ x, ¬x ⋖ d)
    (hi : ∀ x ∈ G, w x + 1 ≤ n)
    (rel : ∀ x ∈ G, ∀ y ∈ G, x < y → (Reach (f x) (f y) ↔ P x y)) :
    ∃ g, WeightedForest reg F G a b d P w g := by
  let A := insert a (G.image f)
  choose g h using (fun x => cap_approx reg (f x) (w x) (G.image f) A)
  have ag (x) (i : x ∈ G) : a < g x :=
    (h x).above a (Finset.mem_insert_self _ _) (t.roots _ i).lt
  have gap (x) (i : x ∈ G) (y) (j : y ∈ G) (l : x < y) : f x < g y :=
    (h y).above _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f i)) (t.strict i j l)
  have mono (x) (i : x ∈ G) (y) (j : y ∈ G) (l : x < y) : g x < g y :=
    (h x).le.trans_lt (gap _ i _ j l)
  have out (x) (i : x ∈ G) : Width reg (w x) (g x) (u x) := by
    have p := (t.out _ i).mono (Nat.le_of_succ_le (hi _ i))
    rcases (h x).move with e|r
    · rw [e];exact p
    exact r.trans p
  have edge (x) (i : x ∈ G) (y) (j : y ∈ G) (l : x < y) (p : P x y) (m)
      (v : m ≤ w y + 1) (q : m ≤ w x) : Width reg m (g x) (g y) := by
    have k := ((h x).width _ (Finset.mem_image_of_mem f j) (t.strict i j l) _ q).mpr
      ((t.edge _ i _ j p).mono (v.trans (hi _ j)))
    exact k.shift_target (h y).move v (mono _ i _ j l)
  have reach (x) (i : x ∈ G) (y) (j : y ∈ G) (l : x < y) :
      Reach (g x) (g y) ↔ P x y := by
    refine ⟨?_,fun p => (edge _ i _ j l p 0 (Nat.zero_le _) (Nat.zero_le _)).pin.reach⟩
    intro v
    apply (rel _ i _ j l).mp
    apply ((h x).reach _ (Finset.mem_image_of_mem f j) (t.strict i j l)).mp
    rcases (h y).move with e|e
    · rwa [e] at v
    exact v.trans e.pin.reach
  refine ⟨g,t.above,fun _ i => ((t.roots _ i).mono (hi _ i)).shift_target
    (h _).move le_rfl (ag _ i),?_,fun _ _ => (h _).cap,
    fun _ i => ⟨_,t.upper _ i,out _ i⟩,mono,reach,?_⟩
  · intro x i z l
    have bg := t.above.trans (ag _ i)
    have gd := (h x).le.trans_lt (t.top i)
    have j : Tests F d (g x) := by
      rcases (h x).move with e|r
      · rw [e];exact t.tests _ i
      exact fun _ _ s => r.pin.terminal (fun _ k => (low _ k).trans_lt bg) (t.tests _ i _ _ s)
    have e := (out _ i).cover.trim (run_ge reg (g x) z)
      (((run_strict reg _).monotone l).trans (run_mono reg (out _ i).lt.le _))
    exact ⟨bg.trans_le (run_ge reg _ _),run_below reg gd lim _,fun _ _ s =>
      ⟨s.1,lift_fact e (j _ _ s).2⟩⟩
  intro x i y j l m v
  refine ⟨fun k => ⟨(reach _ i _ j l).mp k.pin.reach,?_⟩,
    fun p => edge _ i _ j l p.1 _ v p.2⟩
  exact le_of_not_gt (fun z => (h x).cap _ (k.mono z))

namespace WeightedForest

variable (t : WeightedForest reg F G a b d P w f)
include t

theorem active (j : x ∈ G) (z : Ω) : ¬z ⋖ f x := by
  obtain ⟨_,_,k⟩ := t.out _ j
  exact k.pin.no_prev z

theorem far (j : x ∈ G) (k : y ∈ G) (l : x < y) (n : ℕ) :
    run reg (f x) n < f y := run_below reg (t.strict _ j _ k l) (t.active k) _

theorem no_inner (j : y ∈ G) (v : a ≤ x) (l : 0 < m) (u : m ≤ w y + 1) :
    ¬ Pin x (run reg (f y) m) :=
  (t.root _ j).no_inner_pin v (run_strict reg _ l) ((run_strict reg _).monotone u)

end WeightedForest

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem Forest.weighted (k : Forest G P) (w : Ω → ℕ) (low : ∀ y ∈ F, y ≤ b) (bd : b < D) :
    ∃ a f, WeightedForest reg F G a b D P w f := by
  obtain ⟨a,f,u,t,r⟩ := k.full_width reg (G.sup w + 1) low bd
  have lim (x) (l : x ⋖ D) : False := by
    obtain ⟨_,e,j⟩ := leastPosCoreI_isLimit reg l.1
    exact l.2 e j
  exact ⟨a,t.weighted low lim (fun _ i => Nat.succ_le_succ (Finset.le_sup i)) r⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.WidthStock.weighted
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.WeightedForest.no_inner
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Forest.weighted


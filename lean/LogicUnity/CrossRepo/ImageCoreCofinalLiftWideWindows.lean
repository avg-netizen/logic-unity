import LogicUnity.CrossRepo.ImageCoreCofinalLiftSquareEnd

/-!
# Copying the full interval through the first infinite upper gap

Any all-width pair in a reached interval whose limit roof still
lies inside that interval remains all-width in every matching
window. Because components without contact and containing such
pairs occur cofinally below D, the entire initial interval above D
through its first infinite upper gap is available below D whenever
D has no contact.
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


def BeforeWideRoof (reg : Reg Ω) (d p : Ω) :=
  ∀ x y, d ≤ x → Wide reg x y → p ≤ crest reg y

variable {reg : Reg Ω}

theorem Window.wide (w : Window d p e q f g) (u : TraceLe d e) (v : TraceLe e d)
    (dx : d ≤ x) (k : Wide reg x y) (m : crest reg y ≤ p) :
    Wide reg (f x) (f y) ∧ crest reg (f y) ≤ q := by
  have dy := dx.trans k.pin.lt.le
  have small (n) := (run_lt_crest reg y n).trans_le m
  have bound (n) : run reg (f y) n < f (crest reg y) := by
    have l := run_le_of_map reg (r:=f y) (f:=f) (a:=y) (n:=n)
      (fun i _ => w.strict _ _ (dy.trans (run_ge reg _ _)) (run_cov reg _ _).1
        (small _).le) le_rfl
    exact l.trans_lt (w.strict _ _ (dy.trans (run_ge reg _ _)) (run_lt_crest reg _ _) m)
  have t : Fact [f x,f y,f (crest reg y)] 1 := by
    apply w.forward u v (zs:=[x,y,crest reg y]) _ (wide_iff.mp k)
    simp [dx,dy,m,dy.trans (lt_crest reg y).le,(lt_crest reg y).le.trans m,
      (k.pin.lt.trans (small 0)).le]
  have h := crest_le bound
  exact ⟨Wide.some reg t h,h.trans (w.out _ (dy.trans (lt_crest reg _).le) m).2⟩

theorem BeforeWideRoof.window (h : BeforeWideRoof reg d p) (u : ¬Contact d)
    (v : ¬Contact e) (s : Stopped d) (t : Stopped e)
    (dp : Reach d p) (eq : Reach e q) (l : e ≤ x) (r : Wide reg x y)
    (a : crest reg y ≤ q) :
    ∃ z ≤ q, ∃ f g, Window d p e z f g := by
  refine (compare s t dp eq).resolve_right ?_
  rintro ⟨z,j,f,g,w⟩
  obtain ⟨k,i⟩ := w.wide (traceLe_of_no_contact v) (traceLe_of_no_contact u) l r a
  have xp := (r.pin.lt.trans (lt_crest reg _)).le.trans a
  exact j.not_ge ((h _ _ (w.out _ l xp).1 k).trans i)

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

theorem wide_window (k : ¬Contact D) (h : BeforeWideRoof reg D p) (dp : D ≤ p)
    (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ r q f g, b < r ∧ q < D ∧ ¬Contact r ∧ Tests F D r ∧ Window D p r q f g := by
  obtain ⟨r,x,y,l,s,o,j,u,w,v,a⟩ := no_contact_wide reg low bd
  have reach : Reach D p := ⟨dp,Local.of_covers (leastPosCoreI_posCoreI reg)⟩
  obtain ⟨q,m,f,g,t⟩ := h.window k o ((least_blocks reg).stopped reg) s
    reach v u.le w le_rfl
  exact ⟨r,q,f,g,l,m.trans_lt a,o,j,t⟩

theorem signed_through_wide (k : ¬Contact D) (h : BeforeWideRoof reg D p) (dp : D ≤ p)
    (v : ∀ x ∈ G, D ≤ x ∧ x ≤ p) (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ f, f D < D ∧ Copy O G f ∧ ∀ x ∈ G, Inside F b D (f x) := by
  obtain ⟨r,q,f,g,l,m,o,j,w⟩ := wide_window reg k h dp low bd
  have e := (w.out _ le_rfl dp).2.trans_lt m
  refine ⟨f,e,w.copy reg (traceLe_of_no_contact k) (traceLe_of_no_contact o) v,?_⟩
  intro x i
  have t := w.out _ (v _ i).1 (v _ i).2
  refine ⟨l.trans_le t.1,t.2.trans_lt m,?_⟩
  intro xs n u
  rw [low_type w.right (fun _ i => (low _ i).trans_lt l) w.toQ t.1 t.2]
  exact j _ _ u


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.wide
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.BeforeWideRoof.window
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.wide_window
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.signed_through_wide

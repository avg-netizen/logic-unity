import LogicUnity.CrossRepo.ImageCoreCofinalLiftTransport

/-!
# A signed comparison theorem for whole reached intervals

If two stopped points have the same finite terminal tests for
nontrivial crossings, *every* order isomorphism between intervals
they reach preserves and reflects every native fact. No assumption
about the positive or signed diagrams of the intervals is needed.
In particular when neither base admits Contact, order alone suffices.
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


structure Window (d p e q : Ω) (f g : Ω → Ω) : Prop where
  left : Stopped d
  right : Stopped e
  toP : Reach d p
  toQ : Reach e q
  out : ∀ x, d ≤ x → x ≤ p → e ≤ f x ∧ f x ≤ q
  back : ∀ x, e ≤ x → x ≤ q → d ≤ g x ∧ g x ≤ p
  strict : ∀ x y, d ≤ x → x < y → y ≤ p → f x < f y
  strict' : ∀ x y, e ≤ x → x < y → y ≤ q → g x < g y
  gf : ∀ x, d ≤ x → x ≤ p → g (f x) = x
  fg : ∀ x, e ≤ x → x ≤ q → f (g x) = x

theorem Frame.rev (w : Frame d c e q f g) (t : TraceLe e d) : Frame e q d c g f :=
  ⟨w.right,w.left,w.toQ,w.toC,t,w.pull,w.push,w.fg,w.gf⟩

theorem top_exists (u : Fact zs l) : ∃ x, zs.getLast? = some x := by
  obtain ⟨x,j,_⟩ := u
  exact ⟨x,j⟩

namespace Window

variable (w : Window d p e q f g)
include w

theorem rev : Window e q d p g f :=
  ⟨w.right,w.left,w.toQ,w.toP,w.back,w.out,w.strict',w.strict,w.fg,w.gf⟩

theorem below (dx : d ≤ x) (xp : x ≤ p) (ey : e ≤ y) (yfx : y < f x) :
    d ≤ g y ∧ g y < x :=
  ⟨(w.back _ ey (yfx.le.trans (w.out _ dx xp).2)).1,
    (w.strict' _ _ ey yfx (w.out _ dx xp).2).trans_eq (w.gf _ dx xp)⟩

theorem start : f d = e := by
  refine le_antisymm ?_ (w.out _ le_rfl w.toP.1).1
  by_contra! t
  exact (w.below le_rfl w.toP.1 le_rfl t).2.not_ge (w.back _ le_rfl w.toQ.1).1

theorem finish : f p = q := by
  refine le_antisymm (w.out _ w.toP.1 le_rfl).2 ?_
  by_contra! t
  exact (w.back _ w.toQ.1 le_rfl).2.not_gt
    ((w.gf _ w.toP.1 le_rfl).symm.trans_lt (w.strict' _ _ (w.out _ w.toP.1 le_rfl).1 t le_rfl))

theorem endpoints (u : TraceLe d e) (v : TraceLe e d) (dx : d ≤ x) (xp : x ≤ p) :
    (∀ zs l, Fact zs l → (∀ y ∈ zs, d ≤ y) → zs.getLast? = some x → Fact (zs.map f) l) ∧
    (∀ zs l, Fact zs l → (∀ y ∈ zs, e ≤ y) → zs.getLast? = some (f x) → Fact (zs.map g) l) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have range := w.out x dx xp
    have toX : Reach d x := w.toP.trim dx xp
    have toY : Reach e (f x) := w.toQ.trim range.1 range.2
    have push : OnPrefix d x e (f x) f := by
      refine ⟨fun _ b t => ⟨(w.out _ b (t.le.trans xp)).1,w.strict _ _ b t xp⟩,
        fun _ _ b t h => w.strict _ _ b t (h.le.trans xp),?_⟩
      intro zs l pre k
      obtain ⟨y,j⟩ := top_exists k
      have h := pre _ (List.mem_of_getLast? j)
      exact (ih _ h.2 h.1 (h.2.le.trans xp)).1 _ _ k (fun _ i => (pre _ i).1) j
    have pull : OnPrefix e (f x) d x g := by
      refine ⟨fun _ => w.below dx xp,fun _ _ b t h =>
        w.strict' _ _ b t (h.le.trans range.2),?_⟩
      intro zs l pre k
      obtain ⟨y,j⟩ := top_exists k
      have h := pre _ (List.mem_of_getLast? j)
      have z := w.below dx xp h.1 h.2
      exact (ih _ z.2 z.1 (z.2.le.trans xp)).2 _ _ k (fun _ i => (pre _ i).1)
        (by rw [w.fg _ h.1 (h.2.le.trans range.2),j])
    have frame : Frame d x e (f x) f g := ⟨w.left,w.right,toX,toY,u,push,pull,
      fun _ b h => w.gf _ b (h.le.trans xp),fun _ b h => w.fg _ b (h.le.trans range.2)⟩
    exact ⟨fun _ _ => frame.carries rfl,fun _ _ => (frame.rev v).carries (w.gf _ dx xp)⟩

theorem forward (u : TraceLe d e) (v : TraceLe e d)
    (inside : ∀ x ∈ zs, d ≤ x ∧ x ≤ p) (h : Fact zs l) : Fact (zs.map f) l := by
  obtain ⟨x,j⟩ := top_exists h
  have t := inside _ (List.mem_of_getLast? j)
  exact (w.endpoints u v t.1 t.2).1 _ _ h (fun _ i => (inside _ i).1) j

theorem signed (u : TraceLe d e) (v : TraceLe e d) (inside : ∀ x ∈ zs, d ≤ x ∧ x ≤ p) :
    Fact zs l ↔ Fact (zs.map f) l := by
  refine ⟨w.forward u v inside,fun h => ?_⟩
  have sub (x) (i : x ∈ zs.map f) : e ≤ x ∧ x ≤ q := by
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp i
    exact w.out _ (inside _ j).1 (inside _ j).2
  have t := w.rev.forward v u sub h
  have eq : (zs.map f).map g = zs := by
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) (fun _ i => w.gf _ (inside _ i).1
      (inside _ i).2)).trans (List.map_id _)
  rwa [eq] at t

theorem no_contact (u : ¬Contact d) (v : ¬Contact e) (inside : ∀ x ∈ zs, d ≤ x ∧ x ≤ p) :
    Fact zs l ↔ Fact (zs.map f) l :=
  w.signed (traceLe_of_no_contact u) (traceLe_of_no_contact v) inside

theorem copy (reg : Reg Ω) (u : TraceLe d e) (v : TraceLe e d)
    (inside : ∀ x ∈ H, d ≤ x ∧ x ≤ p) : Copy (botI reg) H f :=
  ⟨fun _ i _ j t => w.strict _ _ (inside _ i).1 t (inside _ j).2,
    fun x _ t => ((botI_le reg x).not_gt t).elim,
    fun _ _ sub => w.signed u v (fun _ i => inside _ (sub _ i))⟩

end Window

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.no_contact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.copy


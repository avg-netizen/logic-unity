import LogicUnity.CrossRepo.ImageCoreCofinalLiftCutCriterion

/-!
# Comparing arbitrary cuts by their terminal profiles

Equal terminal profiles suffice for signed copies up to and
including the first roof outside reach.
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


namespace CutWindow
variable (w : CutWindow d p e q f g)
include w

theorem restrict_to (dx : d ≤ x) (xp : x ≤ p) : CutWindow d x e (f x) f g := by
  have t := w.out _ dx xp
  refine ⟨w.left,w.right,w.toP.trim dx xp,w.toQ.trim t.1 t.2,?_,?_,
    fun _ _ b l z => w.strict _ _ b l (z.trans xp),
    fun _ _ b l z => w.strict' _ _ b l (z.trans t.2),
    fun _ b z => w.gf _ b (z.trans xp),fun _ b z => w.fg _ b (z.trans t.2)⟩
  · intro y l v
    exact ⟨(w.out _ l (v.trans xp)).1,
      v.lt_or_eq.elim (fun h => (w.strict _ _ l h xp).le) (fun h => (congrArg f h).le)⟩
  intro y l v
  rcases v.lt_or_eq with k|rfl
  · exact ⟨(w.below dx xp l k).1,(w.below dx xp l k).2.le⟩
  rw [w.gf _ dx xp]; exact ⟨dx,le_rfl⟩

theorem same (reg : Reg Ω) (u : TraceLe d e) (v : TraceLe e d) : SamePins d p e f := by
  by_contra t
  obtain ⟨y,l,h,k,n⟩ := divergence t
  have a := w.restrict_to l.le h.le
  have ey := w.start.symm.trans_lt (w.strict _ _ le_rfl l h.le)
  have fy := (w.strict _ _ l.le h le_rfl).trans_eq w.finish
  exact n ⟨a.carries_pin reg u k l (w.toQ.2 _ ey.le fy),
    a.rev.carries_pin reg v (a.reverse_pins k) ey (w.toP.2 _ l.le h)⟩

theorem copy (reg : Reg Ω) (u : TraceLe d e) (v : TraceLe e d)
    (lim : ∀ x ∈ G, d ≤ x ∧ x ≤ p) : Copy (botI reg) G f :=
  w.copy_of_pins reg (w.same reg u v) lim

theorem room (reg : Reg Ω) (u : TraceLe d e) (v : TraceLe e d) (t : Pin d y)
    (a : y < p) (k : Fits G d y) : Pin e (f y) ∧ Fits G e (f y) := by
  have m := w.same reg u v
  refine ⟨(m _ t.lt a).mp t,k.map e f
    (fun _ l j => ⟨(w.out _ l (j.trans a).le).1,w.strict _ _ l j a.le⟩)
    (fun _ _ i j l => w.strict _ _ i j (l.trans a).le) ?_⟩
  exact fun _ _ h => w.forward_of_pins m (fun _ i => ⟨(h _ i).1,((h _ i).2.trans a).le⟩)

end CutWindow

theorem cut_window_of_initial (s : Cut d) (t : Cut e) (u : OpenReach d p) (v : OpenReach e q)
    (j : InitialSeg (α:=Set.Icc d p) (β:=Set.Icc e q) (· < ·) (· < ·)) :
    ∃ z ≤ q, ∃ f g, CutWindow d p e z f g := by
  classical
  let last : Set.Icc d p := ⟨p,u.1,le_rfl⟩
  let z := (j last).1
  let f (x : Ω) := if i : x ∈ Set.Icc d p then (j ⟨x,i⟩).1 else e
  have eq (x : Set.Icc d p) : f x = (j x).1 := dif_pos x.2
  have lt (x y) (i : d ≤ x) (l : x < y) (b : y ≤ p) : f x < f y := by
    let a : Set.Icc d p := ⟨x,i,l.le.trans b⟩
    let c : Set.Icc d p := ⟨y,i.trans l.le,b⟩
    exact (eq a).trans_lt ((show (j a).1 < (j c).1 from j.map_rel_iff.mpr l).trans_eq (eq c).symm)
  have out (x) (i : d ≤ x) (b : x ≤ p) : e ≤ f x ∧ f x ≤ z := by
    let a : Set.Icc d p := ⟨x,i,b⟩
    refine ⟨(j a).2.1.trans_eq (eq a).symm,?_⟩
    rcases b.lt_or_eq with l|rfl
    · exact ((lt _ _ i l le_rfl).trans_eq (eq last)).le
    exact (eq last).le
  have back (y : Ω) : ∃ x, e ≤ y → y ≤ z → d ≤ x ∧ x ≤ p ∧ f x = y := by
    by_cases b : e ≤ y ∧ y ≤ z
    · rcases b.2.lt_or_eq with l|rfl
      · let a : Set.Icc e q := ⟨y,b.1,l.le.trans (j last).2.2⟩
        obtain ⟨x,m⟩ := j.mem_range_of_rel (show a < j last from l)
        exact ⟨x,fun _ _ => ⟨x.2.1,x.2.2,(eq x).trans (congrArg Subtype.val m)⟩⟩
      exact ⟨p,fun _ _ => ⟨u.1,le_rfl,eq last⟩⟩
    exact ⟨d,fun i l => (b ⟨i,l⟩).elim⟩
  choose g bg using back
  have reflect (x y) (i : d ≤ x) (b : x ≤ p) (i' : d ≤ y) (b' : y ≤ p)
      (l : f x < f y) : x < y := by
    by_contra! r
    rcases r.lt_or_eq with k|rfl
    exacts [l.not_gt (lt _ _ i' k b),l.false]
  have e : OpenReach e z := v.trim (j last).2.1 (j last).2.2
  refine ⟨_,(j last).2.2,f,g,s,t,u,e,out,
    fun _ i b => ⟨(bg _ i b).1,(bg _ i b).2.1⟩,lt,?_,?_,fun _ i b => (bg _ i b).2.2⟩
  · intro x y i l b
    have a := bg x i (l.le.trans b)
    have c := bg y (i.trans l.le) b
    exact reflect _ _ a.1 a.2.1 c.1 c.2.1 (a.2.2.trans_lt (l.trans_eq c.2.2.symm))
  intro x i b
  have h := bg _ (out _ i b).1 (out _ i b).2
  rcases lt_trichotomy (g (f x)) x with l|l|l
  exacts [((lt _ _ h.1 l b).ne h.2.2).elim,l,((lt _ _ i l h.2.1).ne h.2.2.symm).elim]

theorem cut_compare (s : Cut d) (t : Cut e) (u : OpenReach d p) (v : OpenReach e q) :
    (∃ z ≤ q, ∃ f g, CutWindow d p e z f g) ∨
    (∃ x < p, ∃ g f, CutWindow e q d x g f) := by
  rcases InitialSeg.total (α:=Set.Icc d p) (β:=Set.Icc e q) (· < ·) (· < ·) with j|j
  · exact .inl (cut_window_of_initial s t u v j)
  obtain ⟨x,i,g,f,w⟩ := cut_window_of_initial t s v u j
  rcases i.lt_or_eq with l|rfl
  exacts [.inr ⟨x,l,g,f,w⟩,.inl ⟨q,le_rfl,f,g,w.rev⟩]


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.CutWindow.same
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.CutWindow.copy
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.CutWindow.room
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cut_compare

import LogicUnity.CrossRepo.ImageCoreCofinalLiftOpenCompletion

/-!
# Signed cut intervals through an unrestricted final roof

Two cut intervals with equal root pins transfer the entire
signed table, including the roof one step beyond reach.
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


structure CutWindow (d p e q : Ω) (f g : Ω → Ω) : Prop where
  left : Cut d
  right : Cut e
  toP : OpenReach d p
  toQ : OpenReach e q
  out : ∀ x, d ≤ x → x ≤ p → e ≤ f x ∧ f x ≤ q
  back : ∀ x, e ≤ x → x ≤ q → d ≤ g x ∧ g x ≤ p
  strict : ∀ x y, d ≤ x → x < y → y ≤ p → f x < f y
  strict' : ∀ x y, e ≤ x → x < y → y ≤ q → g x < g y
  gf : ∀ x, d ≤ x → x ≤ p → g (f x) = x
  fg : ∀ x, e ≤ x → x ≤ q → f (g x) = x

namespace CutWindow

variable (w : CutWindow d p e q f g)
include w

theorem rev : CutWindow e q d p g f :=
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

end CutWindow

namespace CutWindow
variable (w : CutWindow d p e q f g)
include w

theorem reverse_pins (h : SamePins d p e f) : SamePins e q d g := by
  intro y u v
  have l := w.rev.start.symm.trans_lt (w.strict' _ _ le_rfl u v.le)
  have r := (w.strict' _ _ u.le v le_rfl).trans_eq w.rev.finish
  rw [h _ l r,w.fg _ u.le v.le]

theorem cov (dy : d ≤ y) (v : y ⋖ x) (xp : x ≤ p) : f y ⋖ f x := by
  have dx := dy.trans v.1.le
  have ey := (w.out _ dy (v.1.le.trans xp)).1
  refine ⟨w.strict _ _ dy v.1 xp,?_⟩
  intro t a b
  exact v.2 ((w.gf _ dy (v.1.le.trans xp)).symm.trans_lt
    (w.strict' _ _ ey a (b.le.trans (w.out _ dx xp).2))) (w.below dx xp (ey.trans a.le) b).2

theorem at_roof (dx : d ≤ x) (xp : x ≤ p)
    (push : OnPrefix d x e (f x) f) (pull : OnPrefix e (f x) d x g)
    (pins : ∀ y, d < y → y < x → Pin d y → Pin e (f y))
    (v : Fact zs l) (low : ∀ y ∈ zs, d ≤ y) (last : zs.getLast? = some x) :
    Fact (zs.map f) l := by
  have bound (y) (i : y ∈ zs) := (all_le v last _ i).trans xp
  have mono (y) (i : y ∈ zs.toFinset) (z) (j : z ∈ zs.toFinset) (t : y < z) :=
    w.strict _ _ (low _ (List.mem_toFinset.mp i)) t (bound _ (List.mem_toFinset.mp j))
  have sh := (shape_map_iff_of_strictMonoOn mono (fun _ i => List.mem_toFinset.mpr i)).mp
    (fact_shape v)
  rcases lt_or_ge zs.length (l+2) with n|n
  · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr sh
  have i := List.getElem_mem (l:=zs) (n:=0) (by omega)
  rcases (low _ i).eq_or_lt with t|t
  · have s : Sparse (zs[0]'(by omega)) := t ▸ Cut.sparse w.left
    obtain ⟨len,h⟩ := sparse_row v n last s
    have tr := pivot_triple v n last
    rw [← t] at tr
    have dy := (triple_shape tr).1
    have top : (zs.map f).getLast? = some (f x) := by rw [List.getLast?_map,last];rfl
    apply (one_pin_iff sh (by simpa using len) top).mpr
    rw [List.getElem_map,List.getElem_map,← t,w.start]
    exact (pins _ dy h.1 ⟨_,tr⟩).at_succ (w.cov dy.le h xp)
  have u := t.trans_le (all_le v last _ i)
  have range := w.out x dx xp
  have frame : OpenInterior d x e (f x) f g := ⟨u,w.right,w.toQ.trim range.1 range.2,push,pull,
    fun _ b h => w.gf _ b (h.le.trans xp),fun _ b h => w.fg _ b (h.le.trans range.2)⟩
  refine frame.carries rfl v ?_ last
  intro y j
  obtain ⟨m,h,rfl⟩ := List.mem_iff_getElem.mp j
  exact t.trans_le (low_of_at (fact_shape v).1 h (Nat.zero_le _) le_rfl)

theorem ends_of_pins (u : SamePins d p e f) (dx : d ≤ x) (xp : x ≤ p) :
    (∀ zs l, Fact zs l → (∀ y ∈ zs, d ≤ y) → zs.getLast? = some x → Fact (zs.map f) l) ∧
    (∀ zs l, Fact zs l → (∀ y ∈ zs, e ≤ y) → zs.getLast? = some (f x) → Fact (zs.map g) l) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have range := w.out x dx xp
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
    refine ⟨fun _ _ => w.at_roof dx xp push pull
      (fun _ t v => (u _ t (v.trans_le xp)).mp),?_⟩
    intro zs l v low last
    apply w.rev.at_roof range.1 range.2 _ _ (fun _ t v =>
      (w.reverse_pins u _ t (v.trans_le range.2)).mp) v low last
    · rw [w.gf _ dx xp]; exact pull
    rw [w.gf _ dx xp]; exact push

theorem forward_of_pins (u : SamePins d p e f) (inside : ∀ x ∈ zs, d ≤ x ∧ x ≤ p)
    (h : Fact zs l) : Fact (zs.map f) l := by
  obtain ⟨x,j⟩ := top_exists h
  have t := inside _ (List.mem_of_getLast? j)
  exact (w.ends_of_pins u t.1 t.2).1 _ _ h (fun _ i => (inside _ i).1) j

theorem signed_of_pins (u : SamePins d p e f) (inside : ∀ x ∈ zs, d ≤ x ∧ x ≤ p) :
    Fact zs l ↔ Fact (zs.map f) l := by
  refine ⟨w.forward_of_pins u inside,fun h => ?_⟩
  have sub (x) (i : x ∈ zs.map f) : e ≤ x ∧ x ≤ q := by
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp i
    exact w.out _ (inside _ j).1 (inside _ j).2
  have t := w.rev.forward_of_pins (w.reverse_pins u) sub h
  have eq : (zs.map f).map g = zs := by
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) (fun _ i => w.gf _ (inside _ i).1
      (inside _ i).2)).trans (List.map_id _)
  rwa [eq] at t

theorem copy_of_pins (reg : Reg Ω) (u : SamePins d p e f)
    (inside : ∀ x ∈ H, d ≤ x ∧ x ≤ p) : Copy (botI reg) H f :=
  ⟨fun _ i _ j t => w.strict _ _ (inside _ i).1 t (inside _ j).2,
    fun x _ t => ((botI_le reg x).not_gt t).elim,
    fun _ _ sub => w.signed_of_pins u (fun _ i => inside _ (sub _ i))⟩

end CutWindow


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.CutWindow.signed_of_pins
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.CutWindow.copy_of_pins


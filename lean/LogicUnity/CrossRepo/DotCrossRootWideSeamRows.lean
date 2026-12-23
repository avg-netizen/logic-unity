import LogicUnity.CrossRepo.DotCrossRootUnstableOmegaCompiler
import LogicUnity.CrossRepo.RawFrozenSuffixCompletion
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSeam
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open scoped Ordinal

/-- Allow partial low headers and arbitrary widths. The first moved
image and the lower cut must both be inside the active suffix.
An active row cannot start at 2: moving only 2 would turn a native
node into a low-cut nonnative caller. -/
structure WideActive (r : Row×ℕ) : Prop where
  cut : 3 ≤ cutLo r
  image : 3 ≤ r.1.getD r.2 0
  head : r.1.headD 0 ≠ 2

inductive WideRow : Row×ℕ→Prop
  | active {r : Row×ℕ} : WideActive r→WideRow r
  | root {z : Row} : z.length=2→High z→WideRow ([0,1,2]++z,2)
  | node {z : Row} : z.length=3→High z→WideRow ([0,1,2]++z,3)

def WideBody (D : Pat) : Prop := ∀ r∈D,WideRow r

theorem wide_append {U V : Pat} (a : WideBody U) (b : WideBody V) : WideBody (U++V) :=
  fun r h=>(List.mem_append.mp h).elim (a r) (b r)

theorem high_getD_zero {r : Row} (h : High r) {n : ℕ} (fit : n<r.length) :
    3≤r.getD n 0 := by rw [List.getD_eq_getElem _ _ fit];exact h _ (List.getElem_mem _)

theorem active_of_old {i : ℕ} {r : Row×ℕ} (v : RowAt i r) (a : Active r) : WideActive r := by
  have fit := v.step_fits
  have cut := active_cut v a
  refine ⟨cut,?_,?_⟩
  rcases a with h|⟨z,l,f,hi,e⟩
  · exact high_getD_zero h (by omega)
  · rw [e,List.getD_append_right _ _ _ _ (by simpa using l)]
    exact high_getD_zero hi (by omega)
  rcases a with h|⟨z,l,f,hi,e⟩
  · have hd := high_getD_zero h (n:=0) (by have:=v.nontrivial;omega)
    rw [←head_getD] at hd
    omega
  · simp [e]

theorem wide_of_shell {i : ℕ} {r : Row×ℕ} (v : RowAt i r) (h : Shell r) : WideRow r := by
  cases h with
  | high h => exact .active (active_of_old v (.inl h))
  | root l h => exact .root l h
  | node l h => exact .node l h
  | mixed l f h => exact .active (active_of_old v (.inr ⟨_,l,f,h,rfl⟩))

theorem ordered_getD {s : Row} (inc : Increasing s) {a b : ℕ} (le : a≤b) (fit : b<s.length) :
    s.getD a 0≤s.getD b 0 := by
  rw [List.getD_eq_getElem _ _ (le.trans_lt fit),List.getD_eq_getElem _ _ fit]
  rcases le.eq_or_lt with e|e
  · subst b;exact le_rfl
  · exact (List.pairwise_iff_getElem.mp inc _ _ _ _ e).le

/-- Every value actually moved by a wide-active caller is high;
small coordinates not moved by it are unchanged. -/
theorem moved_high {i : ℕ} {r : Row×ℕ} (v : RowAt i r) (h : WideActive r)
    {x y : ℕ} (hx : r.1.headD 0≤x) (run : apEntry r.1 r.2 x=some y) : 3≤y := by
  have cs := cuts v
  unfold apEntry at run
  split at run
  · contradiction
  split at run
  · omega
  split at run
  next lt =>
    split at run
    next mem =>
      have q : r.1.idxOf x+r.2<r.1.length := by
        have fit := v.step_fits
        have p : r.1.idxOf x<r.1.length := List.idxOf_lt_length_iff.mpr mem
        let j := r.1.length-(r.2+2)
        have jj : j<r.1.length := by dsimp [j];omega
        have e : r.1.getD j 0=cutLo r := rfl
        have xeq : r.1.getD (r.1.idxOf x) 0=x := by rw [List.getD_eq_getElem _ _ p,List.getElem_idxOf p]
        by_contra! no
        have lo : j≤r.1.idxOf x := by dsimp [j] at *;omega
        have o := ordered_getD v.increasing lo p
        rw [e,xeq] at o
        exact (lt.not_ge o)
      have o := ordered_getD v.increasing (show r.2≤r.1.idxOf x+r.2 by omega) q
      exact (Option.some.inj run) ▸ h.image.trans o
    next no => contradiction
  next no =>
    have eq := Option.some.inj run
    have cut := h.cut
    have own : 3≤fromEnd r.1 2 := by rw [v.own];have := h.cut;omega
    unfold cutLo at cut
    exact eq ▸ (show 3≤fromEnd r.1 2+x-fromEnd r.1 (r.2+2) by omega)

theorem high_image {i : ℕ} {r : Row×ℕ} (v : RowAt i r) (h : WideActive r)
    {x y : ℕ} (hx : 3≤x) (run : apEntry r.1 r.2 x=some y) : 3≤y := by
  by_cases p : x<r.1.headD 0
  · unfold apEntry at run
    split at run
    · contradiction
    exact Option.some.inj run ▸ hx
  · exact moved_high v h (le_of_not_gt p) run

theorem not_two_image {i : ℕ} {r : Row×ℕ} (v : RowAt i r) (h : WideActive r)
    {x y : ℕ} (hx : x≠2) (run : apEntry r.1 r.2 x=some y) : y≠2 := by
  by_cases p : x<r.1.headD 0
  · unfold apEntry at run
    split at run
    · contradiction
    exact Option.some.inj run ▸ hx
  · have b := moved_high v h (le_of_not_gt p) run
    omega

theorem rel_at {X Y : Row} {R : ℕ→ℕ→Prop} (h : List.Forall₂ R X Y)
    {k : ℕ} (fit : k<X.length) : R (X.getD k 0) (Y.getD k 0) := by
  induction h generalizing k with
  | nil => simp at fit
  | cons r h ih =>
    cases k with
    | zero => exact r
    | succ k => exact ih (by simpa using fit)

theorem high_rel_image {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (ht : WideActive t)
    {X Y : Row} (h : List.Forall₂ (fun a b=>apEntry t.1 t.2 a=some b) X Y) (hi : High X) : High Y := by
  induction h with
  | nil => intro y m;contradiction
  | @cons x y X Y p h ih =>
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact high_image u ht (hi _ (by simp)) p
    · exact ih (fun a m=>hi a (List.mem_cons_of_mem _ m)) _ m

theorem active_remap {i j : ℕ} {t s r : Row×ℕ} (u : RowAt i t) (v : RowAt j s)
    (ht : WideActive t) (hs : WideActive s) (e : remap t s=some r) : WideActive r := by
  unfold remap at e
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp e
  have rel := ap_rel hz
  have len := rel.length_eq
  have fit := v.step_fits
  have cp := rel_at rel (k:=s.1.length-(s.2+2)) (by have := v.step_pos;omega)
  have ip := rel_at rel (k:=s.2) (by omega)
  have hp := rel_at rel (k:=0) (by have:=v.nontrivial;omega)
  refine ⟨?_,high_image u ht hs.image ip,?_⟩
  · change 3≤z.getD (z.length-(s.2+2)) 0
    rw [←len]
    exact high_image u ht hs.cut cp
  · rw [head_getD]
    exact not_two_image u ht (by simpa only [head_getD] using hs.head) hp

/-- When the caller starts high the complete three-entry low header
is untouched. Otherwise a wide-active caller starts at 0 or 1;
the native row's cut index 1 and first-image index both become high. -/
theorem native_remap {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (ht : WideActive t)
    {z : Row} {l : ℕ} (len : z.length=l) (hl : l=2∨l=3) (hi : High z)
    {r : Row×ℕ} (e : remap t ([0,1,2]++z,l)=some r) : WideRow r := by
  unfold remap at e
  obtain ⟨Y,p,rfl⟩ := Option.map_eq_some_iff.mp e
  have rel := ap_rel p
  have sz := rel.length_eq
  by_cases head : 3≤t.1.headD 0
  · have low (x : ℕ) (p : x<3) {y : ℕ} (r : apEntry t.1 t.2 x=some y) : y=x := by
      unfold apEntry at r
      split at r
      · contradiction
      rw [if_pos (p.trans_le head)] at r
      exact (Option.some.inj r).symm
    change List.Forall₂ _ (0::1::2::z) Y at rel
    cases rel with
    | @cons _ y _ ys p0 rel =>
      obtain rfl := low 0 (by decide) p0
      cases rel with
      | @cons _ y _ ys p1 rel =>
        obtain rfl := low 1 (by decide) p1
        cases rel with
        | @cons _ y _ ys p2 rel =>
          obtain rfl := low 2 (by decide) p2
          have a := high_rel_image u ht rel hi
          have q := rel.length_eq.symm.trans len
          rcases hl with rfl|rfl
          · exact .root q a
          · exact .node q a
  · have h0 : t.1.headD 0≤1 := by have := ht.head;omega
    have r1 := rel_at rel (k:=1) (by simp)
    have r0 := rel_at rel (k:=0) (by simp)
    have rI := rel_at rel (k:=l) (by simp [len];omega)
    have zpos : 0<z.length := by rw [len];omega
    apply WideRow.active
    refine ⟨?_,?_,?_⟩
    · change 3≤Y.getD (Y.length-(l+2)) 0
      rw [←sz,show ([0,1,2]++z:Row).length-(l+2)=1 by simp [len]]
      exact moved_high u ht h0 r1
    · rcases hl with rfl|rfl
      · exact moved_high u ht (by omega : t.1.headD 0≤2) rI
      · have high : 3≤([0,1,2]++z:Row).getD 3 0 := by
          rw [List.getD_append_right _ _ _ _ (by decide)]
          exact high_getD_zero hi (by simpa using zpos)
        exact high_image u ht high rI
    · rw [head_getD]
      exact not_two_image u ht (by decide : (0:ℕ)≠2) r0

theorem wide_remap {i j : ℕ} {t s r : Row×ℕ} (u : RowAt i t) (v : RowAt j s)
    (ht : WideActive t) (hs : WideRow s) (e : remap t s=some r) : WideRow r := by
  cases hs with
  | active h => exact .active (active_remap u v ht h e)
  | root l h => exact native_remap u ht l (.inl rfl) h e
  | node l h => exact native_remap u ht l (.inr rfl) h e

#print axioms active_of_old
#print axioms moved_high
#print axioms active_remap
#print axioms native_remap
#print axioms wide_remap
end LogicUnity.CrossRepo.DotCrossRootWideSeam

namespace LogicUnity.CrossRepo.DotCrossRootWideSeam
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open scoped Ordinal

theorem shift_high {a x d : ℕ} (h : 3≤x) : 3≤sh a d x := by unfold sh;split <;> omega

theorem shift_not_two {a d x : ℕ} (ha : 3≤a) (h : x≠2) : sh a d x≠2 := by
  unfold sh;split <;> omega

theorem high_shift_any {a d : ℕ} {s : Row} (h : High s) : High (s.map (sh a d)) := by
  intro x m
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  exact shift_high (h _ hy)

theorem wide_shift {i a d : ℕ} {r : Row×ℕ} (u : RowAt i r) (ha : 3≤a) (h : WideRow r) :
    WideRow (mapRow (sh a d) r) := by
  cases h with
  | active h =>
    apply WideRow.active
    refine ⟨?_,?_,?_⟩
    · change 3≤fromEnd (r.1.map (sh a d)) (r.2+2)
      rw [fromEnd_map _ _ (by omega) u.step_fits]
      exact shift_high h.cut
    · change 3≤(r.1.map (sh a d)).getD r.2 0
      rw [map_getD _ _ (by have:=u.step_fits;omega)]
      exact shift_high h.image
    · change (r.1.map (sh a d)).headD 0≠2
      rw [head_getD,map_getD _ _ (by have:=u.nontrivial;omega),←head_getD]
      exact shift_not_two ha h.head
  | root l h =>
    have hd : ([0,1,2]:Row).map (sh a d)=[0,1,2] := by simp [sh,show 0<a by omega,show 1<a by omega,show 2<a by omega]
    simp only [mapRow,List.map_append,hd]
    exact .root (by simpa using l) (high_shift_any h)
  | node l h =>
    have hd : ([0,1,2]:Row).map (sh a d)=[0,1,2] := by simp [sh,show 0<a by omega,show 1<a by omega,show 2<a by omega]
    simp only [mapRow,List.map_append,hd]
    exact .node (by simpa using l) (high_shift_any h)

theorem wide_isolated {D : Pat} (v : Valid (base++D)) (h : Isolated D) : WideBody D := by
  intro r m
  obtain ⟨k,kf,eq⟩ := List.getElem_of_mem m
  have i : base.length+k<(base++D).length := by simp [kf]
  have rr := v.rows _ i
  simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,eq] at rr
  exact wide_of_shell rr (h r m)

theorem wide_remap_list {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (h : WideActive t)
    {X Y : Pat} (rel : List.Forall₂ (fun r s=>remap t r=some s) X Y)
    (w : WideBody X) (valid : ∀ r∈X,∃ j,RowAt j r) : WideBody Y := by
  induction rel with
  | nil => intro r m;contradiction
  | @cons x y X Y p hrel ih =>
    intro r m
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨j,vr⟩ := valid x (by simp)
      exact wide_remap u vr h (w _ (by simp)) p
    · exact ih (fun r m=>w _ (List.mem_cons_of_mem _ m)) (fun r m=>valid _ (List.mem_cons_of_mem _ m)) r m

theorem copiedBody_wide {D C : Pat} {t : Row×ℕ} (v : Valid (base++D++[t]))
    (h : WideActive t) (w : WideBody D) (e : copiedBody D t=some C) : WideBody C := by
  have incl : ∀ r∈spanRows (base++D) t,r∈D := by
    unfold spanRows
    rw [List.drop_append,List.drop_of_length_le (by have := h.cut;change 2≤cutLo t-1;omega),List.nil_append]
    exact fun r hit=>List.mem_of_mem_drop (List.mem_of_mem_take hit)
  refine wide_remap_list (rowAt_last v) h (optMap_rel (remap t) e) (fun r m=>w r (incl r m)) ?_
  intro r m
  obtain ⟨k,kf,eq⟩ := List.getElem_of_mem (incl r m)
  have i : base.length+k<(base++D++[t]).length := by simp only [List.length_append,List.length_singleton];omega
  have rr := v.rows _ i
  have i' : base.length+k<(base++D).length := by simpa only [List.length_append,Nat.add_lt_add_iff_left] using kf
  rw [List.getElem_append_left i'] at rr
  simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,eq] at rr
  exact ⟨_,rr⟩

def growRow (a j : ℕ) : Row×ℕ := ([a,j,j+1],1)

theorem grow_at {a j : ℕ} (l : a<j) : RowAt j (growRow a j) := by
  refine ⟨?_,(show 3≤3 by decide),rfl,rfl,by simp [growRow,StepAllowed]⟩
  simp [growRow,Increasing,List.pairwise_cons]
  omega

theorem grow_active {a j : ℕ} (p : 3≤a) (l : a<j) : WideActive (growRow a j) := by
  constructor <;> simp [growRow,cutLo,fromEnd] <;> omega

/-- The E copy law was already physical and does not need isolation.
Closure of the larger row class under remap extends it unchanged. -/
theorem iterate_wide {U D : Pat} {a : ℕ} (u : Valid U) (v : Valid (base++D))
    (w : WideBody D) (ha : 3≤a) (fit : a<(base++D).length+1) (m : ℕ) :
    ∃ out : Option Pat,
      Eiter a m (base++D)=out.map (base++·) ∧
      Eiter (a+(U.length-2)) m (inflate U D)=out.map (inflate U) ∧
      ∀ Y,out=some Y→WideBody Y := by
  induction m generalizing D with
  | zero => exact ⟨some D,rfl,rfl,fun Y e=>Option.some.inj e ▸ w⟩
  | succ m ih =>
    let t := growRow a ((base++D).length+1)
    have e := extend_at_cut u v ha fit
    change Estep a (base++D)=(copiedBody D t).map (base++D++·) ∧
      Estep (a+(U.length-2)) (inflate U D)=(copiedBody D t).map (fun W=>inflate U (D++W)) at e
    simp only [Eiter,e.1,e.2]
    cases h : copiedBody D t with
    | none => exact ⟨none,rfl,rfl,by simp⟩
    | some W =>
      have vt := RawBLPWellFormed.valid_snoc v (grow_at fit)
      have caseCopy : copied (base++D++[t])=some (base++(D++W)) := by
        rw [copy_at_base vt (grow_active ha fit).cut,h,Option.map_some,List.append_assoc]
      have valid := copied_valid vt caseCopy
      have hw := copiedBody_wide vt (grow_active ha fit) w h
      have k : a<(base++(D++W)).length+1 := by simp only [List.length_append] at fit ⊢;omega
      simpa only [Option.map_some,Option.bind_some,List.append_assoc] using
        ih valid (wide_append w hw) k

#print axioms wide_shift
#print axioms wide_isolated
#print axioms copiedBody_wide
#print axioms iterate_wide
end LogicUnity.CrossRepo.DotCrossRootWideSeam

import LogicUnity.CrossRepo.DotRelativeFirstPair
import LogicUnity.CrossRepo.DotWilkenHeightRelativeRebase

namespace LogicUnity.CrossRepo.DotRelativeFirstPairUp
open Ordinal
open Classical
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel1_spec rel2_spec rel2_le_rel1 Cover Cof Up)
open DotRelativeFirstPair
open DotWilkenHeight
open RnCarlson2016Part1Sec2

/-- A stand-alone form of Carlson I §6's cofinal small-copy input. -/
def EmptyLocalCopies (ρ d : O) : Prop :=
  ∀ Y : Finset O, (∀ y∈Y,y<d) → IsRhoClosed ρ (↑Y:Set O) → Cof ρ (rel1 ρ) (rel2 ρ) ∅ Y d

private theorem image_eq (Y : Finset O) (f : O→O) :
    (↑(Y.image f):Set O)=f '' (↑Y:Set O) := by
  classical
  ext z
  exact Finset.mem_image

private theorem image_sub (Y : Finset O) (f : O→O) :
    f '' (↑Y:Set O) ⊆ (↑(Y.image f):Set O) :=
  (image_eq Y f).symm.subset

private theorem restrictRight {ρ : O} {X Y : Finset O}
    (cy : IsRhoClosed ρ (↑Y:Set O)) {g : O→O}
    (gC : Cover ρ (rel1 ρ) (rel2 ρ) X Y g) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y:Set O) g :=
  covering_of_subset_closed cy (fun _ m=>Finset.mem_union_right _ m) gC.1

private theorem imageClosed {ρ : O} (p : 0<ρ) {Y : Finset O} {g : O→O}
    (gC : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y:Set O) g) :
    IsRhoClosed ρ (↑(Y.image g):Set O) := by
  rw [image_eq]
  exact lemma_2_9_3 p gC

/-- Pull a cofinally represented finite right-hand diagram below the first
block width and then place it cofinally there. Fixed left-hand parameters
can be restored after the pure right-hand transport. -/
theorem internal_copies {ρ d S : O} (p : 0<ρ) (d0 : 0<d) (dS : d<S)
    (reach : rel1 ρ d S) (locals : EmptyLocalCopies ρ d)
    {X Y : Finset O} (cy : IsRhoClosed ρ (↑Y:Set O))
    (C : Cof ρ (rel1 ρ) (rel2 ρ) X Y S) (t : O) (td : t<d) :
    ∃ G : O→O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y:Set O) G ∧
      ∀ y∈Y, t<G y ∧ G y<d := by
  classical
  obtain ⟨g,gC,gB⟩ := C d dS
  let V := Y.image g
  have G := restrictRight cy gC
  have cv : IsRhoClosed ρ (↑V:Set O) := imageClosed p G
  have vB : ∀ v∈V,d≤v ∧ v<S := by
    intro v vm
    obtain ⟨y,ym,rfl⟩ := Finset.mem_image.1 vm
    exact ⟨(gB y ym).1.le,(gB y ym).2⟩
  have nilCl : IsRhoClosed ρ (↑((∅ : Finset O)∪V):Set O) := by simpa using cv
  obtain ⟨h,hC,_,hB,_⟩ := (rel1_spec.1 reach).2 ∅ V (by simp) vB nilCl
  let W := V.image h
  have H := restrictRight cv hC
  have cw : IsRhoClosed ρ (↑W:Set O) := imageClosed p H
  have wB : ∀ w∈W,w<d := by
    intro w wm
    obtain ⟨v,vm,rfl⟩ := Finset.mem_image.1 wm
    exact hB v vm
  obtain ⟨k,kC,kB⟩ := locals W wB cw t td
  have K := restrictRight cw kC
  have GH := lemma_2_9_1 G (image_sub Y g) H
  have incl : (h∘g) '' (↑Y:Set O) ⊆ (↑W:Set O) := by
    rintro _ ⟨y,ym,rfl⟩
    exact Finset.mem_image_of_mem h (Finset.mem_image_of_mem g ym)
  refine ⟨k∘(h∘g),lemma_2_9_1 GH incl K,?_⟩
  intro y ym
  exact kB _ (Finset.mem_image_of_mem h (Finset.mem_image_of_mem g ym))

private theorem floor_ge {ρ S z i : O} (p : 0<ρ) (D : ρ∣S) (h : S≤z) :
    S≤fOp ρ i z := by
  rw [←Ordinal.add_sub_cancel_of_le h,relative_fOp_shift_grid p D]
  exact le_self_add

private theorem cofinal_first {ρ S : O} (L : Order.IsSuccLimit S)
    {X Y : Finset O} {x y : O} (xM : x∈X) (yM : y∈Y) (xS : x<S)
    (C : Cof ρ (rel1 ρ) (rel2 ρ) X Y S) (r : rel1 ρ x y) : rel1 ρ x S := by
  apply relative_first_limit L xS
  intro c xc cS
  obtain ⟨g,gC,gB⟩ := C c cS
  have h := (gC.1.2.2 x (Finset.mem_union_left _ xM) y (Finset.mem_union_right _ yM)).1 r
  rw [gC.2 x xM] at h
  exact relative_first_between xc (gB y yM).1.le h

/-- A kernel-facing direct proof of the upward clause uses only the
cofinally many copies below the first block (Carlson I 6.1),
not the general ν-block recurrence 8.6(14). -/
theorem firstPair_up {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (B : SmallBlocks ρ d) (noneBelow : ∀ a b,b<d → ¬ProperPair ρ a b)
    (L : Order.IsSuccLimit (d*ω))
    (reach : rel1 ρ d (d*ω)) (front : rel1 ρ (d*ω) (d*(ω+1)))
    (locals : EmptyLocalCopies ρ d) :
    Up ρ (rel1 ρ) (rel2 ρ) (d*ω) (d*(ω+1)) := by
  classical
  let S := d*ω
  let T := d*(ω+1)
  have E : T=S+d := by simp [T,S,mul_add]
  have dS : d<S := by
    nth_rw 1 [←mul_one d]
    exact ((Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt).2 one_lt_omega0
  have sd : ρ∣S := D.trans (dvd_mul_right _ _)
  have sT : S<T := E.symm ▸ lt_add_of_pos_right _ d0
  intro X Y hx hy cx cy xy co u uT
  let localBound := u-S
  have ld : localBound<d := by
    by_cases uu : S≤u
    · apply (add_lt_add_iff_left S).1
      rwa [Ordinal.add_sub_cancel_of_le uu,←E]
    · rw [show localBound=0 from Ordinal.sub_eq_zero_iff_le.2 (le_of_lt (lt_of_not_ge uu))]
      exact d0
  obtain ⟨g,G,gB⟩ := internal_copies p d0 dS reach locals cy co localBound ld
  let f (z : O) := if z∈X then z else S+g z
  have fx (x : O) (m : x∈X) : f x=x := if_pos m
  have fy (y : O) (m : y∈Y) : f y=S+g y := if_neg (fun h=>(lt_irrefl y) (xy y h y m))
  have fs (y : O) (m : y∈Y) : S≤f y := by rw [fy y m]; exact le_self_add
  have ft (y : O) (m : y∈Y) : f y<T := by rw [fy y m,E]; exact (add_lt_add_iff_left S).2 (gB y m).2
  have fu (y : O) (m : y∈Y) : u<f y := by
    rw [fy y m]
    by_cases uu : S≤u
    · exact (Ordinal.add_sub_cancel_of_le uu).symm ▸ (add_lt_add_iff_left S).2 (gB y m).1
    · exact (lt_of_not_ge uu).trans_le le_self_add
  have cxy := lemma_2_2_4_union cx cy
  have CY : (↑(X∪Y):Set O)=(↑X:Set O)∪(↑Y:Set O) := by ext z; exact Finset.mem_union
  have bnd : ∀ z∈X∪Y,z<S := by
    intro z h
    exact (Finset.mem_union.mp h).elim (hx z) (hy z)
  have mono : StrictMonoOn f (↑(X∪Y):Set O) := by
    intro x xm y ym h
    rcases Finset.mem_union.mp xm with xm|xm <;> rcases Finset.mem_union.mp ym with ym|ym
    · rwa [fx x xm,fx y ym]
    · rw [fx x xm]; exact (hx x xm).trans_le (fs y ym)
    · exact False.elim ((xy y ym x xm).not_ge h.le)
    · rw [fy x xm,fy y ym]; exact (add_lt_add_iff_left S).2 (G.2.1.1 xm ym h)
  have geom : IsRhoEmb ρ (↑(X∪Y):Set O) f := by
    refine lemma_2_4_3_imp_1 p (CY.symm ▸ cxy) mono (lemma_2_4_2_imp_3 p (CY.symm ▸ cxy) ?_)
    intro σ ξ σD xi zm
    rcases Finset.mem_union.mp zm with zm|zm
    · have sm : σ∈X := (lemma_2_2_3 p).mp cx σ ξ σD xi zm
      rw [fx _ zm,fx _ sm]
      exact ⟨rfl,σD⟩
    · have sm : σ∈Y := (lemma_2_2_3 p).mp cy σ ξ σD xi zm
      obtain ⟨eq,div⟩ := lemma_2_4_1_imp_2 p cy G.2.1 σ ξ σD xi zm
      rw [fy _ zm,fy _ sm,eq,add_assoc]
      exact ⟨rfl,dvd_add sd div⟩
  have n2 := no_pair_below_firstTarget p d0 B noneBelow
  refine ⟨f,⟨⟨CY.symm ▸ cxy,geom,?_⟩,fx⟩,fun y ym=>⟨fu y ym,ft y ym⟩⟩
  intro x xm y ym
  refine ⟨?_,?_⟩
  · intro r
    rcases Finset.mem_union.mp xm with xm|xm <;> rcases Finset.mem_union.mp ym with ym|ym
    · rwa [fx x xm,fx y ym]
    · have rS := cofinal_first L xm ym (hx x xm) co r
      rw [fx x xm]
      exact relative_first_between ((hx x xm).le.trans (fs y ym)) (ft y ym).le
        (relative_first_trans p rS front)
    · exact False.elim ((xy y ym x xm).not_ge (rel1_le r))
    · rw [fy x xm,fy y ym]
      exact (B.inside ω _ _ (zero_le.trans_lt (gB x xm).1) (gB y ym).2.le).1.2
        ((G.2.2 x xm y ym).1 r)
  · intro r
    rcases (rel2_le r).lt_or_eq with lt|rfl
    · exact (n2 x y ((bnd y ym).trans sT) ⟨lt,r⟩).elim
    · exact rel2_refl _ _

/-- Carlson I 3.7(2) on the full covering-defined relative rows.
The cofinal images at the larger bound are pulled back over both the
original left parameters and a fresh finite threshold pin. -/
theorem second_interpolates_first {ρ a b c : O} (p : 0<ρ) (ab : a≤b)
    (bc : rel1 ρ b c) (ac : rel2 ρ a c) : rel2 ρ a b := by
  classical
  rcases (rel1_le bc).lt_or_eq with lt|rfl
  · obtain ⟨_,up,down⟩ := rel2_spec.1 ac
    refine rel2_spec.2 ⟨ab,?_,?_⟩
    · intro X Y hx hy cx cy xy co u ub
      obtain ⟨g,gC,gB⟩ := up X Y hx hy cx cy xy co b lt
      let V := Y.image g
      have G := restrictRight cy gC
      have cv : IsRhoClosed ρ (↑V:Set O) := imageClosed p G
      have vB : ∀ v∈V,b≤v ∧ v<c := by
        intro v vm
        obtain ⟨y,ym,rfl⟩ := Finset.mem_image.1 vm
        exact ⟨(gB y ym).1.le,(gB y ym).2⟩
      let U : Finset O := {u,fOp ρ 0 u}
      have cu : IsRhoClosed ρ (↑U:Set O) := by
        apply (lemma_2_2_3_f0 p).2
        intro z zm
        change z∈U at zm
        change fOp ρ 0 z∈U
        rcases (show z=u ∨ z=fOp ρ 0 u by simpa [U] using zm) with rfl|rfl
        · simp [U]
        · have D : ρ∣fOp ρ 0 u := ⟨u/ρ,fOp_zero ρ u⟩
          simp [U, (fOp_zero_eq_self_iff_dvd p).2 D]
      let Z := X∪U
      have zb : ∀ z∈Z,z<b := by
        intro z zm
        rcases Finset.mem_union.mp zm with xx|uu
        · exact (hx z xx).trans_le ab
        · rcases (show z=u ∨ z=fOp ρ 0 u by simpa [U] using uu) with rfl|rfl
          · exact ub
          · exact (fOp_zero_le ρ u).trans_lt ub
      have unionClosed {P Q : Finset O} (cp : IsRhoClosed ρ (↑P:Set O))
          (cq : IsRhoClosed ρ (↑Q:Set O)) : IsRhoClosed ρ (↑(P∪Q):Set O) := by
        rw [Finset.coe_union]
        exact lemma_2_2_4_union cp cq
      have cl := unionClosed (unionClosed cx cu) cv
      obtain ⟨h,hC,between,below,_⟩ := (rel1_spec.1 bc).2 Z V zb vB cl
      have incl : g '' (↑(X∪Y):Set O) ⊆ (↑(Z∪V):Set O) := by
        rintro _ ⟨x,m,rfl⟩
        rcases Finset.mem_union.mp m with m|m
        · rw [gC.2 _ m]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ m)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem g m)
      refine ⟨h∘g,⟨lemma_2_9_1 gC.1 incl hC.1,?_⟩,?_⟩
      · intro x xm
        change h (g x)=x
        rw [gC.2 _ xm,hC.2 x (Finset.mem_union_left _ xm)]
      · intro y ym
        have vm : g y∈V := Finset.mem_image_of_mem g ym
        exact ⟨between u (Finset.mem_union_right _ (by simp [U])) _ vm,below _ vm⟩
    · intro X Y hx hy cl
      obtain ⟨g,gC,xy',gB,side⟩ := down X Y hx
        (fun y m=>⟨(hy y m).1,(hy y m).2.trans lt⟩) cl
      exact ⟨g,gC,xy',gB,fun y m yb=>side y m (relative_first_trans p yb bc)⟩
  · exact ac

/-- A full component reach at the candidate first source upgrades least
target to the separate, global least-source claim. -/
theorem no_smaller_source {ρ d : O} (p : 0<ρ) (d0 : 0<d)
    (B : SmallBlocks ρ d) (noneBelow : ∀ a b,b<d → ¬ProperPair ρ a b)
    (M : RnKappaIndex.Min1 (rel1 ρ) d) (dS : rel1 ρ d (d*ω))
    (sameReach : ∀ b,d*ω≤b → rel1 ρ d b → rel1 ρ (d*ω) b)
    {a b : O} (pair : ProperPair ρ a b) : d*ω≤a := by
  by_contra! h
  have cut : d*ω<d*(ω+1) := by rw [mul_add_one]; exact lt_add_of_pos_right _ d0
  have fit : d*(ω+1)≤b := le_of_not_gt (fun e=>no_pair_below_firstTarget p d0 B noneBelow _ _ e pair)
  have S_b := cut.le.trans fit
  have aS := relative_first_between h.le S_b (rel2_le_rel1 pair.2)
  by_cases da : d≤a
  · have db := relative_first_trans p (relative_first_between da h.le dS) (rel2_le_rel1 pair.2)
    exact no_pair_below_firstTarget p d0 B noneBelow _ _ cut
      ⟨h,second_interpolates_first p h.le (sameReach _ S_b db) pair.2⟩
  · exact (RelativeMinShift.no_rel1_across_min1 (ρ:=ρ) (a:=d) (u:=a) M (lt_of_not_ge da) (rel1_le dS) aS)
/-- The actual first pair follows from the separate small-block, finite-rail,
cofinal-small-copy, and full component reach interfaces. Neither upward
nor downward relative row-two clauses are assumed as inputs. -/
theorem firstPair_exact_of_local_structure {ρ d : O} (p : 0<ρ) (d0 : 0<d)
    (D : ρ∣d) (M : RnKappaIndex.Min1 (rel1 ρ) d) (B : SmallBlocks ρ d)
    (noneBelow : ∀ a b,b<d → ¬ProperPair ρ a b)
    (L : Order.IsSuccLimit (d*ω))
    (rail : ∀ n : ℕ,0<n → rel1 ρ (d*(n:O)) (d*ω))
    (locals : EmptyLocalCopies ρ d)
    (sameReach : ∀ b,d*ω≤b → rel1 ρ d b → rel1 ρ (d*ω) b) :
    ProperPair ρ (d*ω) (d*(ω+1)) ∧
      ∀ a b, ProperPair ρ a b → d*ω≤a ∧ d*(ω+1)≤b := by
  have st : d*ω<d*(ω+1) := by rw [mul_add_one]; exact lt_add_of_pos_right _ d0
  have rootS : rel1 ρ d (d*ω) := by simpa using rail 1 (by decide)
  have front : rel1 ρ (d*ω) (d*(ω+1)) := by
    refine rel1_spec.2 ⟨st.le,?_⟩
    intro X Y hx hy cl
    obtain ⟨f,C,o,l,_⟩ := firstPair_down p d0 D M B noneBelow rail X Y hx hy cl
    exact ⟨f,C,o,l,fun _ _=>trivial⟩
  obtain ⟨pair,h⟩ := firstPair_of_block_laws p d0 D M B noneBelow rail
    (firstPair_up p d0 D B noneBelow L rootS front locals)
  exact ⟨pair,fun a b h' =>⟨no_smaller_source p d0 B noneBelow M rootS sameReach h',h a b h'⟩⟩

#print axioms firstPair_exact_of_local_structure
#print axioms second_interpolates_first
#print axioms no_smaller_source
#print axioms internal_copies
#print axioms firstPair_up
end LogicUnity.CrossRepo.DotRelativeFirstPairUp

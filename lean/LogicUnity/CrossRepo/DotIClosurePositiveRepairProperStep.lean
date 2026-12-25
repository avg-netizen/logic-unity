import LogicUnity.CrossRepo.DotIClosurePositiveRepairBirthRoot

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {p q r a b x y z d:Ω}
variable {l n i:ℕ} {W:List Ω} {F:Finset Ω}

/-- Inclusive pin-copy variant. The right pin itself may be
loaded into the challenge; its left image is retained exactly. -/
theorem pin_copy_inclusive (h:Fact W l) (v:i+l+1<W.length)
    (e:∀ x∈F,x≤W[i+l]'(by omega)) :
    ∃ f,PosCopy (W[0]'(by omega)) F f∧∀ x∈F,f x≤W[i]'(by omega) := by
  classical
  have m:=(fact_shape h).1
  have nz:W≠[]:=by intro k;simp [k] at v
  let c:=W.getLast nz
  have last:W.getLast?=some c:=List.getLast?_eq_some_getLast nz
  let b:=W[i+l]'(by omega)
  have t:b<c:=by
    unfold c b
    rw [List.getLast_eq_getElem nz]
    exact List.pairwise_iff_getElem.mp m _ _ _ _ (by omega)
  have d:∀ y∈insert b F,y<c:=by
    intro y k
    rcases Finset.mem_insert.mp k with rfl|s
    · exact t
    exact (e _ s).trans_lt t
  obtain ⟨f,u,r,o',w⟩:=(fact_unfold last h).1.2.1 _ d
  have z (j:ℕ) (s:j+1<W.length):W.dropLast[j]?=some (W[j]'(by omega)):=by
    rw [List.getElem?_dropLast,if_pos (by omega),List.getElem?_eq_getElem (by omega)]
  have fb:f b=W[i]'(by omega):=o' i _ _ (z i (by omega)) (z _ v) (Finset.mem_insert_self b F)
  have sub:F⊆insert b F:=Finset.subset_insert _ _
  refine ⟨f,⟨fun _ s _ k l=>u _ (sub s) _ (sub k) l,?_,
    fun as' r' g h'=>below_map d w as' r' h' (fun _ k=>sub (g _ k))⟩,?_⟩
  · intro y s p
    apply r y (sub s)
    intro a j
    obtain ⟨k,t,rfl⟩:=List.mem_iff_getElem.mp (List.mem_of_mem_dropLast j)
    rcases Nat.eq_zero_or_pos k with rfl|k
    · exact p
    exact p.trans (List.pairwise_iff_getElem.mp m 0 _ _ _ k)
  intro x hx
  rcases (e _ hx).eq_or_lt with eq|lt
  · exact (congrArg f eq).trans fb |>.le
  exact (u _ (sub hx) _ (Finset.mem_insert_self b F) lt).le.trans_eq fb

include reg in
/-- Every proper point of every nontrivial actual row is
reachable THROUGH ITS SUCCESSOR from the original head.
The older reach_member bound stopped at the proper point
itself. This is strict at the final reachable wall. -/
theorem fact_head_reach_step (T:Fact W l) (len:l+2≤W.length)
    (head:W.head?=some p) (Z:z∈W.dropLast) : Reach p (stepUp reg z) := by
  classical
  have r:=fact_head_reach T len head Z
  refine ⟨r.1.trans (cov_step reg z).1.le,?_⟩
  intro F FL
  have low:∀ x∈F,x≤z:=fun x hx=>le_of_not_gt (fun H=>(cov_step reg z).2 H (FL _ hx))
  obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp Z
  have j:i+1<W.length:=by simp only [List.length_dropLast] at hi;omega
  rw [List.getElem_dropLast] at eq
  have hp:W[0]'(by omega)=p:=by
    have H:=head
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at H
    exact H
  have lpos:0<l:=(fact_shape T).2.1
  by_cases il:i<l
  · have e:∀ x∈F,x<W[0+l]'(by omega):=by
      intro x hx
      have lt:W[i]'(by omega)<W[l]'(by omega):=List.pairwise_iff_getElem.mp (fact_shape T).1 i l _ _ il
      simpa only [Nat.zero_add] using (low _ hx).trans_lt (eq ▸ lt)
    obtain ⟨f,K,L⟩:=pin_copy (i:=0) T (by omega) e
    exact ⟨f,hp ▸ K,fun _ hx=>hp ▸ L _ hx⟩
  · have idx:i-l+l=i:=Nat.sub_add_cancel (le_of_not_gt il)
    have iz:i-l+l+1<W.length:=by omega
    have e:∀ x∈F,x≤W[i-l+l]'(by omega):=by
      intro x hx
      simp only [idx]
      exact (low _ hx).trans_eq eq.symm
    obtain ⟨f,K,L⟩:=pin_copy_inclusive (i:=i-l) T iz e
    have low':∀ x∈F,f x<z:=fun x hx=>(L _ hx).trans_lt
      (eq ▸ (List.pairwise_iff_getElem.mp (fact_shape T).1 (i-l) i _ _ (by omega)))
    obtain ⟨g,J,B⟩:=r.2 (F.image f) (by
      intro t ht;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ht
      exact low' _ hx)
    have sub (x) (hx:x∈F):f x∈F.image f:=Finset.mem_image_of_mem _ hx
    exact ⟨g∘f,posCopy_comp le_rfl (hp ▸ K) sub J,fun _ hx=>B _ (sub _ hx)⟩

include reg in
/-- No actual row headed in a noncore component can use the
greatest reachable point as a proper coordinate. -/
theorem proper_strictly_before_reach_max (N:¬PosCoreI p)
    (T:Fact W l) (len:l+2≤W.length) (head:W.head?=some p)
    (Z:z∈W.dropLast) (max: m⋖reachBound reg p) : z<m := by
  have R:=fact_head_reach_step reg T len head Z
  have H:=((global_reach_iff reg N).mp R).2
  have zB:z<reachBound reg p:=(cov_step reg z).1.trans H
  have zm:z≤m:=le_of_not_gt (fun H=>max.2 H zB)
  exact zm.lt_of_ne (fun e=>by subst z;exact max.2 (cov_step reg m).1 H)

/-- Unit loss at an arbitrary parameter is a REAL cut for rows
whose head is at least that parameter. The usual global cut law
requires a global-cut base; this version needs no such
hypothesis and explains exactly why old-core crossings remain. -/
theorem unit_loss_relative_cut (U:UnitLoss reg a q)
    (T:Fact W l) (len:l+2≤W.length) (hd:W.head?=some p)
    (ap:a≤p) (pq:p≤q) (Z:z∈W.dropLast) : z<q := by
  by_contra! qz
  have R:=fact_head_reach_step reg T len hd Z
  have K:Reach p (stepUp reg q):=R.trim (pq.trans (cov_step reg q).1.le) (stepUp_mono_native reg qz)
  exact U (K.2.mono ap pq le_rfl)

#print axioms pin_copy_inclusive
#print axioms fact_head_reach_step
#print axioms proper_strictly_before_reach_max
#print axioms unit_loss_relative_cut
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
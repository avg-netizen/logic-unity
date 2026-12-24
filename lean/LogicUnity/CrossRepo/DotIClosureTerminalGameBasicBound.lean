import LogicUnity.CrossRepo.DotIClosureTerminalGameBase

namespace LogicUnity.CrossRepo.DotIClosureTerminalGame
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice DotIClosureRelativeReach
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {p q r B z : Ω} {W zs : List Ω} {l i : ℕ} {F : Finset Ω}

/-- Basic alone, before any completion, forces each actual
paired pin to give the same local positive contraction. -/
theorem basic_pin_copy (h:Basic (BelowR Fact q) q zs l) (last:zs.getLast?=some q)
    (v:i+l+1<zs.length) (e:∀ x∈F,x<zs[i+l]'(by omega)) :
    ∃ f,PosCopy (zs[0]'(by omega)) F f ∧ ∀ x∈F,f x<zs[i]'(by omega) := by
  classical
  have m:=h.1.1
  have nz:zs≠[]:=by intro k;simp [k] at v
  let b:=zs[i+l]'(by omega)
  have t:b<q:=by
    have eq:zs.getLast nz=q:=Option.some.inj ((List.getLast?_eq_some_getLast nz).symm.trans last)
    rw [←eq,List.getLast_eq_getElem nz]
    exact List.pairwise_iff_getElem.mp m _ _ _ _ (by omega)
  have d:∀ y∈insert b F,y<q:=by
    intro y k
    rcases Finset.mem_insert.mp k with rfl|s
    exacts [t,(e _ s).trans t]
  obtain ⟨f,u,r,o',w⟩:=h.2.1 _ d
  have z (j:ℕ) (s:j+1<zs.length):zs.dropLast[j]?=some (zs[j]'(by omega)):=by
    rw [List.getElem?_dropLast,if_pos (by omega),List.getElem?_eq_getElem (by omega)]
  have fb:f b=zs[i]'(by omega):=o' i _ _ (z i (by omega)) (z _ v) (Finset.mem_insert_self b F)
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
  exact fun x s=>(u x (sub s) _ (Finset.mem_insert_self _ _) (e x s)).trans_eq fb

theorem basic_pin_local (h:Basic (BelowR Fact q) q zs l) (last:zs.getLast?=some q)
    (t:i+l+1<zs.length) :
    Local (zs[0]'(by omega)) (zs[i]'(by omega)) (zs[i+l]'(by omega)) :=
  fun _ e=>basic_pin_copy h last t e

theorem basic_reach_at (h:Basic (BelowR Fact q) q zs l) (last:zs.getLast?=some q)
    (v:l+1<zs.length) (t:i+1<zs.length) : Reach (zs[0]'(by omega)) (zs[i]'(by omega)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have w:=h.1.1
    refine ⟨low_of_at w (by omega) (Nat.zero_le _) le_rfl,?_⟩
    rcases le_or_gt i l with e|e
    · have g:=basic_pin_local (i:=0) h last (by omega)
      simp only [Nat.zero_add] at g
      exact g.mono le_rfl le_rfl (low_of_at w (by omega) e le_rfl)
    have k:=h.1.2.1
    have g:=basic_pin_local (i:=i-l) h last (by omega)
    simp only [Nat.sub_add_cancel e.le] at g
    exact (ih (i-l) (by omega) (by omega)).2.trans g

theorem basic_reach_member (h:Basic (BelowR Fact q) q zs l) (last:zs.getLast?=some q)
    (v:l+1<zs.length) (Z:z∈zs.dropLast) :
    Reach (zs[0]'(by omega)) z := by
  obtain ⟨i,t,rfl⟩:=List.mem_iff_getElem.mp Z
  rw [List.length_dropLast] at t
  rw [List.getElem_dropLast]
  exact basic_reach_at h last v (by omega)

theorem basic_bounded (N:¬PosCoreI p) (hd:W.head?=some p) (len:l+1≤W.length)
    (T:Basic (BelowR Fact q) q (W++[q]) l) :
    BoundedRow p (reachBound reg p) W l := by
  refine ⟨hd,len,?_⟩
  intro z hz
  have k: l+1<(W++[q]).length:=by simp;omega
  have R:=basic_reach_member T (by simp) k (z:=z) (by simpa using hz)
  have hh:(W++[q]).head?=some p:=by
    obtain ⟨L,e⟩:=List.head?_eq_some_iff.mp hd;rw [e];simp
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hh
  rw [hh] at R
  exact ((global_reach_iff reg N).mp R).2

/-- Every response outside the fixed reach boundary is immediately
Basic-false at every exterior roof. It contributes only zero-height
negative leaves, never a hidden native completion tree. -/
theorem outside_reply_basic_false (N:¬PosCoreI p) (H:BoundedRow p (reachBound reg p) W l)
    (s:Suitable (W++[q]) l) {x y:Ω} (By:reachBound reg p≤y) :
    ¬Basic (BelowR Fact q) q (extendPair W l x y++[q]) (l+1) := by
  intro T
  have K:=basic_bounded reg N (extended_head H s) (child_nontrivial (x:=x) (y:=y) s) T
  exact (K.2.2 y (by simp [extendPair,expand])).not_ge By

#print axioms basic_pin_copy
#print axioms basic_reach_at
#print axioms basic_bounded
#print axioms outside_reply_basic_false
end LogicUnity.CrossRepo.DotIClosureTerminalGame

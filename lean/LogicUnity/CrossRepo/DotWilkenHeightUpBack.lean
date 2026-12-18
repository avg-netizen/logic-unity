import LogicUnity.CrossRepo.DotWilkenHeightUpPrep
import LogicUnity.CrossRepo.DotWilkenHeightPureAgreement

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Alexander313.Carlson (coreBound SecondCondition)
open DotAnswerCoreWall (O A admissible_epsilon Up Cof Cover rel1 rel2 native_kappa_gt_one grid_mono)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence
open RnCarlson2016Part1Sec2
open RnSerialCalibration (rows2_rows1)

theorem native_up_projects {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJ rows α ξ)
    (bc : liftChart rows α (nuVal rows α ξ) b<coreBound)
    (H : BelowAgreement rows α (nuVal rows α ξ) b)
    (r : rows 2 (liftChart rows α (nuVal rows α ξ) a) (liftChart rows α (nuVal rows α ξ) b)) :
    Up α (rel1 α) (rel2 α) a b := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let lift := liftChart rows α v
  let p := pin v k
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have m := chart_strictMono (v:=v) hR aa ep
  have ve : lift 0=v := chart_zero rows hR
  have va : v<lift a := ve ▸ m pa
  have aa0 : 0<lift a := (zero_le (a:=v)).trans_lt va
  have r1 := rows2_rows1 hR r
  have rel := (chart_first_column hR aa ep ξμ pa ab bJ bc H).2 r1
  have ad := native_strict_chart_source hR aa ep ab r1 vd
  have aCut : lift a=v+k*(a/α) := by
    change (v+k*(a/α))+kappaVal rows (a%α)=_
    have z := (rem_eq_zero_iff_dvd ap).2 ad
    change a%α=0 at z
    rw [z,kappaVal_zero hR,add_zero]
  have NUp : Up 1 (rows 1) (rows 2) (lift a) (lift b) :=
    (DotWilkenHeightPure.second_pure_iff.1 ((RnCoreConverse313.clauses hR bc _).2.1 r)).2.1
  intro X Y xa ya cx cy xy co u ub
  obtain ⟨D,DX,Db⟩ := finite_local_completion hR aa ep (Ordinal.mod_lt a ap.ne') vd
    (X:=X.image lift) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨chart_base_le rows α v x,m (xa x hx)⟩) va
  let R := Y.image fun y=>kappaVal rows (y%α)
  obtain ⟨W,P⟩ := exists_rigid_palette hR aa (R:=R) (by
    intro z hz
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hz
    exact kappaVal_strictMono hR (Ordinal.mod_lt y ap.ne') aa) kp
  let tail (g : O→O) := rectangle ((Y.image (lift ∘ g)).image p) W
  have Db' (d : O) (hd : d∈D) : v≤d ∧ d<lift a := Db d hd
  let B : Set (Finset O) := {T | ∃ g : O→O, Cover α (rel1 α) (rel2 α) X Y g ∧
    (∀ y∈Y,g y<a) ∧ T=tail g ∧ (∀ x∈D,∀ t∈T,x<t)}
  have tailsSmall (g : O→O) (ga : ∀ y∈Y,g y<a) :
      ∀ t∈tail g,t<lift a := by
    rw [aCut]
    apply rectangle_lt_grid kp P.small
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have ze := (chart_coordinates hR (v:=v) (x:=g y) aa ep).1
    refine ⟨g y/α,?_,?_⟩
    · apply (Ordinal.lt_mul_iff_div_lt ap.ne').1
      exact (ga y hy).trans_eq ((rhoPin_eq_of_dvd ap ad).symm)
    · change v+k*slot v k (lift (g y))=v+k*(g y/α)
      rw [ze]
  have tailBase (g : O→O) (z : O) (hz : z∈tail g) : v≤z := by
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_rectangle.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact le_self_add.trans le_self_add
  have cofB (w : O) (wlt : w<lift a) : ∃ T∈B,∀ t∈T,w<t := by
    have dSup := (Finset.sup_lt_iff aa0).2 (fun d md=>(Db' d md).2)
    obtain ⟨s,sa,sd,sb⟩ := exists_divisible_chart_separator hR aa ep ab rel (max_lt wlt dSup)
    obtain ⟨g,G,gC⟩ := co s sa
    have htail (t : O) (ht : t∈tail g) : max w (D.sup id)<t := by
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_rectangle.mp ht
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      have ps : s≤rhoPin α (g y) := by
        obtain ⟨q,eq⟩ := sd
        exact eq ▸ (mul_le_mul_iff_right₀ ap).2 ((Ordinal.mul_le_iff_le_div ap.ne').1
          (eq ▸ (gC y hy).1.le))
      exact sb.trans_le ((m.monotone ps).trans
        ((lift_rhoPin hR aa ep (v:=v) (x:=g y)).le.trans le_self_add))
    exact ⟨tail g,⟨g,G,fun y hy=>(gC y hy).2,rfl,fun d hd t ht=>
      ((Finset.le_sup (f:=id) hd).trans (le_max_right _ _)).trans_lt (htail t ht)⟩,
      fun t ht=>(le_max_left _ _).trans_lt (htail t ht)⟩
  have nativePalette (T : Finset O) (hT : T∈B) :
      (D∪T).card≤D.card+Y.card*W.card ∧ (∀ t∈T,t<lift a) ∧
        (∀ d∈D,∀ t∈T,d<t) ∧ (∀ z∈D∪T, RnCarlson2016Part1Sec2.rem 1 z∈({0}:Finset O)) ∧
        IsRhoClosed 1 (↑(D∪T):Set O) := by
    obtain ⟨g,G,ga,rfl,sep⟩ := hT
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((rectangle_card _ _).trans (Nat.mul_le_mul_right _
      (Finset.card_image_le.trans Finset.card_image_le))) _),tailsSmall g ga,sep,?_,
      DotWilkenHeightPure.closed_one _⟩
    intro z hz
    simp [RnCarlson2016Part1Sec2.rem]
  obtain ⟨T,hTB,ct⟩ := cofinal_palette_fibre one_pos aa0 cofB nativePalette
  obtain ⟨g,G,ga,eqT,Dsep⟩ := hTB
  have tb := eqT ▸ tailsSmall g ga
  have sep : ∀ d∈D,∀ t∈T,d<t := Dsep
  obtain ⟨f,F,fb⟩ := NUp D T (fun d hd=>(Db' _ hd).2) tb
    (DotWilkenHeightPure.closed_one _) (DotWilkenHeightPure.closed_one _) sep ct (lift u) (m ub)
  let Y' := Y.image g
  let h := pullRelative rows α v f
  have GG : IsRhoClosed α (↑(X∪Y'):Set O) :=
    (cover_image_fix G).symm ▸ lemma_2_9_3 ap G.1
  have Yra (z : O) (hz : z∈Y') : z<a := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact ga y hy
  have tEq : T=rectangle (((Y').image lift).image p) W := by
    rw [eqT]
    change rectangle ((Y.image (lift ∘ g)).image p) W = rectangle (((Y.image g).image lift).image p) W
    simp only [Finset.image_image]
  have Ylv (z : O) (hz : z∈Y'.image lift) : v≤z := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact chart_base_le rows α v x
  have Yr (z : O) (hz : z∈Y'.image lift) : rem v k z ∈ R := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have re := (cover_pin_rem ap G (Finset.mem_union_right _ hy)).2
    rw [show rem v k (lift (g y))=kappaVal rows ((g y)%α) from (chart_coordinates hR aa ep).2,re]
    exact Finset.mem_image_of_mem _ hy
  have DC0 := rigid_union_rectangle hR aa ep vd P DX Ylv Yr
  have DC : LocallyRigid rows v k (D∪T) ((X∪Y').image lift) := by
    rw [tEq,Finset.image_union]
    exact DC0
  have zj (z : O) (hz : z∈D∪T) : z∈blockJ rows α ξ := by
    rcases Finset.mem_union.mp hz with hz|hz
    · exact ⟨(Db' z hz).1,((Db' z hz).2.trans (m ab)).le.trans bJ.2⟩
    · exact ⟨tailBase _ _ (eqT ▸ hz),((tb z hz).trans (m ab)).le.trans bJ.2⟩
  obtain ⟨fm,fp,fx⟩ := DotWilkenHeightPure.cover_one.1 F
  have fc : IsCovering rows (D∪T) f :=
    ⟨fm,fun x hx y hy=>(fp x hx y hy).1,fun x hx y hy=>(fp x hx y hy).2⟩
  have under (z : O) (hz : z∈D∪T) : f z<lift b := by
    rcases Finset.mem_union.mp hz with hz|hz
    · rw [fx z hz]
      exact (Db' z hz).2.trans (m ab)
    · exact (fb z hz).2
  have fv := fx v DX.base
  obtain ⟨hcov,hbnd⟩ := project_native_cover hR aa ep ξμ GG
    (fun z hz=> ((Finset.mem_union.mp hz).elim (xa z) (Yra z)).trans ab) H DC zj fc fv under
  have hfix (x : O) (hx : x∈X) : h x=x := by
    apply relative_project_fixed hR aa ep
    have inD := DX.contain (Finset.mem_image_of_mem lift (rhoPin_mem ap cx hx))
    exact fx _ inD
  refine ⟨h ∘ g,rel_cover_trans_fixed G ⟨hcov,hfix⟩,?_⟩
  intro y hy
  have yp : lift (rhoPin α (g y))∈T := by
    rw [tEq,show lift (rhoPin α (g y))=p (lift (g y)) from lift_rhoPin hR aa ep]
    exact mem_rectangle.mpr ⟨_,Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy)),0,P.zero_mem,add_zero _⟩
  have divP : k∣lift (rhoPin α (g y)) := chart_dvd hR ap vd (dvd_mul_right _ _)
  have fromBase := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ).2
    ⟨zj _ (Finset.mem_union_right _ yp), divP⟩
  have fromBase' := fc.2.2 _ DC.base _ (Finset.mem_union_right _ yp) fromBase
  rw [fv] at fromBase'
  have outDvd := dvd_of_rowTwo_dvd hR a1 aa ai vd fromBase'
  have outV : v≤f (lift (rhoPin α (g y))) :=
    (chart_base_le rows α v u).trans (fb _ yp).1.le
  have rpeq := relative_project_root hR aa ep (f:=f) (x:=rhoPin α (g y))
    (dvd_mul_right _ _) outV outDvd vd
  have py' : rhoPin α (g y) ∈ X∪Y' := rhoPin_mem ap GG
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
  have y' : g y∈X∪Y' := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
  have monotone := hcov.2.1.1.monotoneOn py' y'
    (le_self_add.trans_eq (rhoPin_split α (g y)))
  exact ⟨m.lt_iff_lt.mp ((fb _ yp).1.trans_le (rpeq.symm ▸ m.monotone monotone)),
    m.lt_iff_lt.mp ((hbnd _ y').trans_lt (under _ (DC.contain (Finset.mem_image_of_mem _ y'))))⟩

set_option pp.fullNames true in
#print axioms native_up_projects
end LogicUnity.CrossRepo.DotWilkenHeight

import LogicUnity.CrossRepo.ReflectionFirstMovingShape

/-! Step one has only limit pins; at successors the high and low
views coincide. Consequently the four-pin clip works in either mask. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SuccessorMasks

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open CriticalClip WaveBoundary
abbrev O := Ordinal.{0}

theorem image_limit {e c : O} {high : Bool} (f : Map Fact e c high)
    (a : Point e) (al : IsSuccLimit a.val) : IsSuccLimit (f.fn a).val := by
  letI : language.Structure (Point e) := structureOf (view Fact e high)
  letI : language.Structure (Point c) := structureOf (view Fact c high)
  have pos : 0<(f.fn a).val := by
    have p := (Clipping.map_lt f (⟨0,show (0:O)≤e from zero_le⟩ : Point e) a).mpr al.pos
    exact zero_le.trans_lt p
  apply isSuccLimit_iff_of_orderBot.mpr
  refine ⟨ne_of_gt pos,isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro z zc
  rw [succ_eq_add_one]
  have p : ¬ Holds FirstTwoHeadInteraction.hasPred (Empty.elim : Empty → Point e) a := by
    rw [FirstTwoHeadInteraction.hasPred_realize]
    rintro ⟨x,xa,max⟩
    have xl : x.val+1<a.val := by
      simpa only [succ_eq_add_one] using al.isSuccPrelimit.succ_lt xa
    exact (not_le_of_gt (lt_add_one x.val)) (max ⟨x.val+1,xl.le.trans a.prop⟩ xl)
  have q := (map_test f FirstTwoHeadInteraction.hasPred a).not.mpr p
  by_contra! hi
  have eq : z+1=(f.fn a).val := le_antisymm (add_one_le_iff.mpr zc) hi
  apply q
  rw [FirstTwoHeadInteraction.hasPred_realize]
  refine ⟨⟨z,zc.le.trans (f.fn a).prop⟩,zc,?_⟩
  intro y yl
  change y.val≤z
  exact lt_add_one_iff.mp ((show y.val<(f.fn a).val from yl).trans_le eq.ge)

theorem step_one_limit {xs : List O} {c : O}
    (last : xs.getLast?=some c) (f : Fact xs 1) : IsSuccLimit c := by
  obtain ⟨⟨inc,_,_⟩,sz,a,e,head,src,ec,g,pins⟩ := (fact_iff_candidate last).mp f
  change Map Fact e c false at g
  let k := xs.length-1-1
  have ki : k<xs.length := by dsimp [k]; omega
  have kp : 0<k := by dsimp [k]; omega
  have h0 : xs[0]?=some a := by rwa [←List.head?_eq_getElem?]
  have ea : xs[0]'(by omega)=a := (List.getElem?_eq_some_iff.mp h0).2
  have ee : xs[k]'ki=e := (List.getElem?_eq_some_iff.mp src).2
  have ae : a<e := by rw [←ea,←ee]; exact (List.pairwise_iff_getElem.mp inc) _ _ _ _ kp
  have ex : xs[1]'(by omega)=(g.fn ⟨a,ae.le⟩).val := by
    symm
    exact pins.row 0 _ _ h0 (List.getElem?_eq_getElem (by omega))
  have move : a<(g.fn ⟨a,ae.le⟩).val := by
    rw [←ex,←ea]
    exact (List.pairwise_iff_getElem.mp inc) 0 1 _ _ (by decide)
  have al := (critical_limit ae g pins.fixed move).1
  have all (i : ℕ) (il : i<xs.length) : IsSuccLimit (xs[i]'il) := by
    induction i with
    | zero => rw [ea]; exact al
    | succ i ih =>
      have il' : i<xs.length := by omega
      have ik : i≤k := by dsimp [k]; omega
      have ie : xs[i]'il'≤e := by
        rcases lt_or_eq_of_le ik with lt|eq
        · exact (lt_of_lt_of_eq ((List.pairwise_iff_getElem.mp inc) _ _ il' ki lt) ee).le
        · have eq' : (⟨i,il'⟩ : Fin xs.length)=⟨k,ki⟩ := Fin.ext eq
          change xs.get ⟨i,il'⟩≤e
          rw [eq']; exact ee.le
      have pin := pins.row i ⟨xs[i],ie⟩ (xs[i+1])
        (List.getElem?_eq_getElem il') (List.getElem?_eq_getElem il)
      exact pin ▸ image_limit g ⟨xs[i],ie⟩ (ih il')
  rw [List.getLast?_eq_getElem?] at last
  have cl := (List.getElem?_eq_some_iff.mp last).2
  exact cl ▸ all (xs.length-1) (by omega)

theorem successor_no_step_one {xs : List O} {z : O} (last : xs.getLast?=some (z+1)) :
    ¬ Fact xs 1 := by
  intro f
  have h := (step_one_limit last f).isSuccPrelimit.succ_lt (lt_add_one z)
  rw [succ_eq_add_one] at h
  exact (lt_irrefl _) h

theorem clean_successor (z : O) : view Fact (z+1) false=view Fact (z+1) true := by
  funext xs l
  apply propext
  refine ⟨?_,?_⟩
  · rintro ⟨f,lo|bad⟩
    · exact ⟨f,Or.inl lo⟩
    · simp at bad
  · rintro ⟨f,lo|⟨_,rfl⟩⟩
    · exact ⟨f,Or.inl lo⟩
    · by_cases lo : ∀ x∈xs, x.val<z+1
      · exact ⟨f,Or.inl lo⟩
      · push_neg at lo
        obtain ⟨x,hx,xx⟩ := lo
        have ex : x.val=z+1 := le_antisymm x.prop xx
        let ys := xs.map Subtype.val
        have mem : z+1∈ys := List.mem_map.mpr ⟨x,hx,ex⟩
        have cap : ∀ a∈ys, a≤z+1 := by
          intro a ha
          obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
          exact y.prop
        cases eq : ys.getLast? with
        | none =>
          have ff : Fact ys 1 := f
          simp [Fact,eq] at ff
        | some b =>
          obtain ⟨ys',yl⟩ := List.getLast?_eq_some_iff.mp eq
          have bcap := cap b (by rw [yl]; simp)
          have hb : z+1≤b := by
            rw [yl] at mem
            rcases List.mem_append.mp mem with before|last
            · have inc := (fact_shape f).1.1
              change ys.Pairwise (· < ·) at inc
              rw [yl] at inc
              exact ((List.pairwise_append.mp inc).2.2 _ before _ (by simp)).le
            · have eqq : z+1=b := by simpa using last
              exact eqq.le
          exact (successor_no_step_one (xs:=ys) (by rwa [le_antisymm bcap hb] at eq) f).elim

def topTest : Unary :=
  ((BoundedFormula.rel Symbol.lt ![.var (.inr 0),.var (.inr 1)]).not).all

theorem top_realize {c : O} {high : Bool} (x : Point c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) topTest Empty.elim x ↔
      x.val=c := by
  letI := structureOf (view Fact c high)
  unfold Holds topTest
  rw [BoundedFormula.realize_all]
  change (∀ y : Point c, ¬ x<y) ↔ _
  exact ⟨fun h => le_antisymm x.prop (le_of_not_gt (h ⟨c,show c≤c from le_rfl⟩)),
    fun h y => not_lt_of_ge (show y.val≤x.val from y.prop.trans_eq h.symm)⟩

theorem top_map {e c : O} {high : Bool} (f : Map Fact e c high) :
    (f.fn ⟨e,show e≤e from le_rfl⟩).val=c := by
  letI := structureOf (view Fact e high)
  letI := structureOf (view Fact c high)
  exact (top_realize _).mp ((map_test f topTest _).mpr ((top_realize _).mpr rfl))

/-- Switching both clean successor caps does not alter the function. -/
noncomputable def highSuccessor {a b : O} (f : Map Fact (a+1) (b+1) false) :
    Map Fact (a+1) (b+1) true :=
  CountableNativeCuts.retag (clean_successor a) (clean_successor b) f

theorem highSuccessor_fn {a b : O} (f : Map Fact (a+1) (b+1) false) :
    (highSuccessor f).fn=f.fn := by
  funext x
  exact CountableNativeCuts.retag_apply _ _ f x

theorem transported_fn {e e' c c' : O} (he : e=e') (hc : c=c')
    (f : Map Fact e c false) (x : Point e') :
    ((he ▸ hc ▸ f : Map Fact e' c' false).fn x).val=
      (f.fn ⟨x.val,x.prop.trans he.ge⟩).val := by
  subst e' c'
  rfl

theorem balanced_clip_either {e c a : O} {high : Bool} (ae : a<e)
    (f : Map Fact e c high)
    (fix : ∀ x : Point e, x.val<a → (f.fn x).val=x.val)
    (move : a<(f.fn ⟨a,ae.le⟩).val) :
    Fact [a,a+1,(f.fn ⟨a,ae.le⟩).val,(f.fn ⟨a,ae.le⟩).val+1] 2 := by
  cases high with
  | true =>
    obtain ⟨b,rfl,_,w⟩ := balanced_clip ae f fix move
    exact w
  | false =>
    let t : Point e := ⟨a+1,add_one_le_iff.mpr ae⟩
    let b := (f.fn ⟨a,ae.le⟩).val
    have bb : (f.fn t).val=b+1 := (successor_map f (show a+1=t.val from rfl)).symm
    by_cases room : a+1<e
    · let g := Clipping.restrictView_of_room f t (Or.inl room) true
      have lt : a<t.val := lt_add_one a
      obtain ⟨w,eq,_,row⟩ := balanced_clip lt g (fun x h => fix (Clipping.liftPoint t x) h) move
      change w=b at eq
      change Fact [a,a+1,b,b+1] 2
      rwa [eq] at row
    · have es : e=a+1 := le_antisymm (le_of_not_gt room) (add_one_le_iff.mpr ae)
      have cc : c=b+1 := by
        have t' : t=(⟨e,show e≤e from le_rfl⟩ : Point e) := Subtype.ext es.symm
        exact (top_map f).symm.trans ((congrArg (fun x => (f.fn x).val) t'.symm).trans bb)
      let g := highSuccessor (a:=a) (b:=b) (es ▸ cc ▸ f)
      have fg (z : Point (a+1)) : (g.fn z).val=(f.fn ⟨z.val,z.prop.trans es.ge⟩).val := by
        unfold g
        rw [highSuccessor_fn]
        exact transported_fn es cc f z
      have aA : a<a+1 := lt_add_one _
      have gm : a<(g.fn ⟨a,aA.le⟩).val := (fg _).symm ▸ move
      obtain ⟨w,eq,_,row⟩ := balanced_clip aA g (fun x h => (fg x).trans (fix _ h)) gm
      have wb : w=b := eq.trans (fg _)
      change Fact [a,a+1,b,b+1] 2
      rwa [wb] at row

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SuccessorMasks

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SuccessorMasks.step_one_limit
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SuccessorMasks.balanced_clip_either

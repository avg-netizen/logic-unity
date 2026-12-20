import LogicUnity.CrossRepo.ImageCoreCofinalLiftAlternation

/-!
# Separated signatures and terminal pairs

To put a second diagram after an exact copy, it suffices that no pair
of its points forms a triple with the core. A finite bound then rules
out every unwanted triple between the two parts. At a core without
the second mark this adds no condition to lifting diagrams over
arbitrary low parameters.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

/-- No pair internal to L has a triple ending at d. -/
def Clear (d : Ω) (L : Finset Ω) :=
  ∀ x ∈ L, ∀ y ∈ L, ¬ Fact [x,y,d] 1

theorem Clear.bound (s : Stopped d) (k : Clear d L) (v : p < d) (low : ∀ x ∈ L, x < d) :
    ∃ b < d, p ≤ b ∧ Screen L b ∧ ∀ R : Finset Ω,
      (∀ x ∈ R, b < x ∧ x < d) → Separate L R := by
  obtain ⟨q,e,m,j⟩ := s.screen v low
  let A (i : Ω × Ω) (z : Ω) := ¬ Fact [i.1,i.2,z] 1
  have no : ∀ i ∈ L ×ˢ L, ∃ b < d, ∀ y, b < y → y < d → A i y := by
    rintro ⟨x,y⟩ t
    obtain ⟨w,u⟩ := Finset.mem_product.mp t
    refine absent (xs:=[x,y]) (l:=1) v ?_
    intro t
    exact k _ w _ u (t.nonsuitable (by simp [Suitable]))
  obtain ⟨b,u,t,h⟩ := finite_tail _ e A no
  have scr : Screen L b := fun _ i => ⟨(j _ i).1.trans t,fun _ w =>
    (j _ i).2 _ (t.trans_lt w)⟩
  refine ⟨b,u,m.trans t,scr,?_⟩
  intro R hr x hx y hy z hz w
  rcases Finset.mem_union.mp hy with i|i
  · exact h _ (hr _ hz).1 (hr _ hz).2 (x,y) (Finset.mem_product.mpr ⟨hx,i⟩) w
  exact (scr _ hx).2 _ (hr _ i).1 (triple w)

theorem Clear.union (e : Screen L b) (k : Clear d L)
    (u : Clear d R) (v : ∀ x ∈ R, b < x) : Clear d (L ∪ R) := by
  intro x hx y hy t
  rcases Finset.mem_union.mp hx with i|i <;> rcases Finset.mem_union.mp hy with j|j
  · exact k _ i _ j t
  · exact (e x i).2 _ (v y j) (triple t)
  · exact ((e y j).1.trans_lt (v x i)).not_gt (triple_shape t).1
  exact u _ i _ j t

theorem copy_separate (ord : Before L R) (sep : Separate L R)
    (cl : Copy d L f) (cr : Copy d R g)
    (left : ∀ x ∈ L, h x = f x) (right : ∀ x ∈ R, h x = g x)
    (up : Before (L.image f) (R.image g)) (dis : Separate (L.image f) (R.image g)) :
    Copy d (L ∪ R) h := by
  have le (x) (i : x ∈ L) : h x ∈ L.image f := by rw [left _ i]; exact Finset.mem_image_of_mem _ i
  have ri (x) (i : x ∈ R) : h x ∈ R.image g := by rw [right _ i]; exact Finset.mem_image_of_mem _ i
  have mono : ∀ x ∈ L ∪ R, ∀ y ∈ L ∪ R, x < y → h x < h y := by
    intro x hx y hy t
    rcases Finset.mem_union.mp hx with i|i <;> rcases Finset.mem_union.mp hy with j|j
    · rw [left _ i,left _ j]; exact cl.1 _ i _ j t
    · exact up _ (le _ i) _ (ri _ j)
    · exact (t.not_ge (ord _ j _ i).le).elim
    rw [right _ i,right _ j]; exact cr.1 _ i _ j t
  refine ⟨mono,?_,?_⟩
  · intro x hx t
    rcases Finset.mem_union.mp hx with i|i
    · exact (left _ i).trans (cl.2.1 _ i t)
    exact (right _ i).trans (cr.2.1 _ i t)
  intro xs m sub
  by_cases u : ∀ x ∈ xs, x ∈ L
  · rw [List.map_congr_left (g:=f) (fun x i => left _ (u x i))]
    exact cl.2.2 _ _ u
  by_cases v : ∀ x ∈ xs, x ∈ R
  · rw [List.map_congr_left (g:=g) (fun x i => right _ (v x i))]
    exact cr.2.2 _ _ v
  push Not at u v
  obtain ⟨x,i,k⟩ := u
  obtain ⟨y,j,l⟩ := v
  have yl := (Finset.mem_union.mp (sub y j)).resolve_right l
  have xr := (Finset.mem_union.mp (sub x i)).resolve_left k
  rcases lt_or_ge xs.length (m+2) with w|w
  · rw [fact_iff_shape_of_len_lt w,fact_iff_shape_of_len_lt (by simpa using w)]
    exact shape_map_iff_of_strictMonoOn mono sub
  apply iff_of_false (sep.no_mixed ord sub ⟨y,j,yl⟩ ⟨x,i,xr⟩ w)
  refine dis.no_mixed up ?_ ⟨_,List.mem_map_of_mem j,le _ yl⟩
    ⟨_,List.mem_map_of_mem i,ri _ xr⟩ (by simpa using w)
  intro t ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  exact Finset.mem_union.mpr ((Finset.mem_union.mp (sub _ hz)).imp (le _) (ri _))

def Lift (d : Ω) (G : Finset Ω) :=
  ∀ F : Finset Ω, (∀ x ∈ F, x < d) → ∀ b < d,
    ∃ f, PosCopy d (F ∪ G) f ∧ Copy d G f ∧ ∀ x ∈ G, b < f x ∧ f x < d

def ClearLift (d : Ω) (G : Finset Ω) :=
  ∀ F : Finset Ω, (∀ x ∈ F, x < d) → ∀ b < d,
    ∃ f, PosCopy d (F ∪ G) f ∧ Copy d G f ∧ (∀ x ∈ G, b < f x ∧ f x < d) ∧
      Clear d (G.image f)

theorem ClearLift.lift (k : ClearLift d G) : Lift d G := by
  intro F low b bd
  obtain ⟨f,v,t,u,_⟩ := k F low b bd
  exact ⟨f,v,t,u⟩

theorem Lift.no_loss (v : b < d) (u : Lift d G) : ¬ HighLoss d F G := by
  intro t
  obtain ⟨f,k,l,e⟩ := u F t.1 b v
  apply (no_add_iff (posCopy_of_copy l)).mpr l (t.2.2 _ k ?_)
  intro x hx
  rcases Finset.mem_union.mp hx with i|i
  · exact (k.2.1 _ (Finset.mem_union_left _ i) (t.1 _ i)).trans_lt (t.1 _ i)
  exact (e _ i).2

theorem lift_of_no_loss (high : ∀ x ∈ G, d ≤ x) (u : ∀ F, ¬HighLoss d F G) : Lift d G := by
  intro F low b bd
  let A := insert b F
  have below (x) (i : x ∈ A) : x < d :=
    (Finset.mem_insert.mp i).elim (fun e => e.trans_lt bd) (low x)
  have ne : ¬ ∀ f, PosCopy d (A ∪ G) f → (∀ x ∈ A ∪ G, f x < d) → Adds G f :=
    fun w => u A ⟨below,high,w⟩
  push Not at ne
  obtain ⟨f,k,m,v⟩ := ne
  have sub : G ⊆ A ∪ G := Finset.subset_union_right
  have j : b ∈ A ∪ G := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  exact ⟨f,posCopy_mono_subset k (Finset.union_subset_union (Finset.subset_insert _ _)
    (Finset.Subset.refl _)),(no_add_iff (posCopy_mono_subset k sub)).mp v,
    fun x i => ⟨(k.2.1 _ j bd).symm.trans_lt (k.1 _ j _ (sub i) (bd.trans_le (high _ i))),
      m _ (sub i)⟩⟩

theorem ClearLift.join (s : Stopped d) (high : ∀ x ∈ L ∪ R, d ≤ x)
    (ord : Before L R) (sep : Separate L R)
    (gl : ClearLift d L) (gr : ClearLift d R) : ClearLift d (L ∪ R) := by
  intro F low b v
  obtain ⟨f,al,cl,bl,el⟩ := gl F low b v
  have lim (x) (i : x ∈ L.image f) : x < d := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact (bl _ j).2
  obtain ⟨t,td,bt,scr,dis⟩ := el.bound s v lim
  obtain ⟨g,ar,cr,br,er⟩ := gr F low t td
  let h (x) := if x ∈ R then g x else f x
  have left (x) (i : x ∈ L) : h x = f x := if_neg fun j => (ord x i x j).false
  have right (x) (i : x ∈ R) : h x = g x := if_pos i
  have up (y) (j : y ∈ R.image g) : t < y ∧ y < d := by
    obtain ⟨z,o,rfl⟩ := Finset.mem_image.mp j
    exact br _ o
  have cp := copy_separate ord sep cl cr left right
    (fun _ i _ j => (scr _ i).1.trans_lt (up _ j).1) (dis _ up)
  refine ⟨h,pos_join s low high (posCopy_of_copy cp)
    (pos_congr al ?_) (pos_congr ar ?_),cp,?_,?_⟩
  · intro x i
    rcases Finset.mem_union.mp i with j|j
    · exact if_neg fun q => (low _ j).not_ge (high x (Finset.mem_union_right _ q))
    exact left _ j
  · intro x i
    rcases Finset.mem_union.mp i with j|j
    · have u : x ∉ R := fun q => (low _ j).not_ge (high x (Finset.mem_union_right _ q))
      exact (if_neg u).trans ((al.2.1 _ (Finset.mem_union_left _ j) (low _ j)).trans
        (ar.2.1 _ (Finset.mem_union_left _ j) (low _ j)).symm)
    exact right _ j
  · intro x i
    rcases Finset.mem_union.mp i with j|j
    · rw [left x j]; exact bl x j
    rw [right x j]
    exact ⟨bt.trans_lt (br _ j).1,(br _ j).2⟩
  rw [Finset.image_union,Finset.image_congr left,Finset.image_congr right]
  exact el.union scr er (fun _ j => (up _ j).1)

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem Charts.clearLift (k : Charts G) (high : ∀ x ∈ G, D ≤ x) : ClearLift D G := by
  intro F low b v
  obtain ⟨f,t,j,m,e⟩ := k.good (leastPosCoreI_posCoreI reg) ((least_blocks reg).stopped reg)
    low high b v
  refine ⟨f,t,j,m,?_⟩
  intro x i _ _
  obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp i
  exact e _ h _ (fun _ q => (m _ q).2) _

theorem Fan.clearLift (k : Fan G p) (high : ∀ x ∈ G, D ≤ x) : ClearLift D G := by
  intro F low b v
  obtain ⟨f,t,j,m,e⟩ := k.realize reg low high v
  refine ⟨f,t,j,m,?_⟩
  intro x i y _ a
  obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨z,l,w⟩ := leastPosCoreI_isLimit reg (triple_shape a).2
  exact ((e _ h).triple_covBy a).2 l w

theorem Lift.contact (u : Lift D G) (high : ∀ x ∈ G, D ≤ x) (v : ¬ ClearLift D G) :
    Contact D := by
  unfold ClearLift at v
  push Not at v
  obtain ⟨F,l,b,m,w⟩ := v
  intro H lo
  let A := F ∪ H
  have low (t) (i : t ∈ A) := (Finset.mem_union.mp i).elim (l t) (lo t)
  obtain ⟨f,k,c,e⟩ := u A low b m
  have bad := w _ (posCopy_mono_subset k
    (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _))) c e
  unfold Clear at bad
  push Not at bad
  obtain ⟨x,i,y,j,t⟩ := bad
  obtain ⟨r,a,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨s,h,rfl⟩ := Finset.mem_image.mp j
  have sub : H ⊆ A ∪ G := Finset.subset_union_right.trans Finset.subset_union_left
  have subG : G ⊆ A ∪ G := Finset.subset_union_right
  have test (z) (iz : z ∈ G) (xs : List Ω) (n : ℕ)
      (v : TerminalType H D xs n) : TerminalType H (f z) xs n :=
    ⟨v.1,positive_type lo k sub (subG iz) _ _ v.1
      ((least_terminal reg (high _ iz) (fun _ i => lo _ (v.1 _ i))).mpr v.2)⟩
  exact ⟨_,_,t,fun _ i => (k.2.1 _ (sub i) (lo _ i)).symm.trans_lt
    (k.1 _ (sub i) _ (subG a) ((lo _ i).trans_le (high _ a))),
    fun _ _ z => ⟨test _ a _ _ z,test _ h _ _ z⟩⟩

theorem clearLift_iff_of_no_mark (w : ¬ Mark reg D 2) (high : ∀ x ∈ G, D ≤ x) :
    ClearLift D G ↔ Lift D G :=
  ⟨ClearLift.lift,fun k => of_not_not fun v =>
    w ((mark_two_iff_contact reg).mpr (k.contact reg high v))⟩

/-- An actual loss has a linked subdiagram whose signed copies
cannot avoid a terminal pair, even though no such requirement is
placed on its proper subdiagrams. -/
theorem obstruction (k : HighLoss D F G) :
    ∃ H ⊆ G, 4 ≤ H.card ∧ Linked H ∧ ¬Charts H ∧ (∀ p, ¬Fan H p) ∧
      ¬ClearLift D H ∧ (∀ T ⊂ H, ClearLift D T) ∧
      ((∃ A, HighLoss D A H) ∨ Mark reg D 2) := by
  classical
  let P (n : ℕ) := ∃ H ⊆ G, H.card = n ∧ ¬ ClearLift D H
  have e : ∃ n, P n := ⟨_,G,Finset.Subset.refl _,rfl,fun t =>
    t.lift.no_loss ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)) k⟩
  obtain ⟨H,u,w,t⟩ := Nat.find_spec e
  have high (x) (hx : x ∈ H) := k.2.1 x (u hx)
  have min (T : Finset Ω) (j : T ⊆ H) (b : T.card < H.card) : ClearLift D T := by
    by_contra v
    exact b.not_ge (w.trans_le (Nat.find_min' e ⟨T,j.trans u,rfl,v⟩))
  have nc : ¬ Charts H := fun a => t (a.clearLift reg high)
  refine ⟨H,u,by by_contra! q; exact nc (small_charts (by omega)),?_,nc,
    fun _ h => t (h.clearLift reg high),t,fun T s => min T s.1 (Finset.card_lt_card s),?_⟩
  · intro L R eq i j m
    subst H
    by_contra! no
    have dis : Disjoint L R := Finset.disjoint_left.mpr fun x a b => (m x a x b).false
    have c := Finset.card_union_of_disjoint dis
    have a := Finset.card_pos.mpr i
    have b := Finset.card_pos.mpr j
    exact t (ClearLift.join ((least_blocks reg).stopped reg) high m no
      (min L Finset.subset_union_left (by omega)) (min R Finset.subset_union_right (by omega)))
  by_cases lift : Lift D H
  · exact .inr ((mark_two_iff_contact reg).mpr (lift.contact reg high t))
  left
  by_contra! a
  exact lift (lift_of_no_loss high a)

theorem linked_loss (w : ¬ Mark reg D 2) (k : HighLoss D F G) :
    ∃ H ⊆ G, 4 ≤ H.card ∧ Linked H ∧ ¬Charts H ∧ (∀ p, ¬Fan H p) ∧
      (∃ A, HighLoss D A H) ∧ (∀ T ⊂ H, ∀ B, ¬HighLoss D B T) ∧
      (∀ n, ∃ x ∈ H, run reg D n < x) := by
  obtain ⟨H,u,m,e,c,f,_,j,q⟩ := obstruction reg k
  obtain ⟨A,g⟩ := q.resolve_right w
  refine ⟨H,u,m,e,c,f,⟨A,g⟩,fun _ i _ => (j _ i).lift.no_loss
    ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)),?_⟩
  intro n
  by_contra! no
  exact run_no_loss reg w no g

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Clear.bound
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ClearLift.join
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.clearLift_iff_of_no_mark
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.obstruction
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.linked_loss

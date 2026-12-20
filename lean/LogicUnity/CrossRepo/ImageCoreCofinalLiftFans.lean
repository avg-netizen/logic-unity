import LogicUnity.CrossRepo.ImageCoreCofinalLiftRuns

/-!
# Exact copies of diagrams with one head and disjoint marked pairs

A triple in such a diagram starts at its least point, and ends in
a pair consecutive in the finite diagram. Distinct pairs are disjoint.
The pairs need not be adjacent in the original ambient order.
The construction spaces them out in a single reached interval.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {zs : List Ω} {l n m : ℕ}
variable {F G : Finset Ω} {f : Ω → Ω}

structure Fan (G : Finset Ω) (p : Ω) : Prop where
  mem : p ∈ G
  base : ∀ x ∈ G, p ≤ x
  head : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → x = p
  adjacent : ∀ y ∈ G, ∀ z ∈ G, Fact [p,y,z] 1 → ∀ t ∈ G, y < t → z ≤ t
  disjoint : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [p,x,y] 1 → ¬ Fact [p,y,z] 1

theorem Fan.pred_unique (k : Fan G p) (i : x ∈ G) (j : y ∈ G) (t : z ∈ G)
    (a : Fact [p,x,z] 1) (b : Fact [p,y,z] 1) : x = y := by
  rcases lt_trichotomy x y with s|s|s
  · exact ((triple_shape b).2.not_ge (k.adjacent x i z t a y j s)).elim
  · exact s
  exact ((triple_shape a).2.not_ge (k.adjacent y j z t b x i s)).elim

/-- Within a fan the triple signs determine every row. -/
theorem Fan.short (k : Fan G p) (onG : ∀ x ∈ zs, x ∈ G)
    (a : Fact zs l) (n : l+2 ≤ zs.length) : zs.length = l+2 := by
  have ne : zs ≠ [] := by intro e; simp [e] at n
  have top := List.getLast?_eq_some_getLast ne
  have t := pivot_triple a n top
  have ht := onG _ (List.getLast_mem ne)
  have hj := onG _ (List.getElem_mem (l:=zs) (n:=l) (by omega))
  rw [k.head _ (onG _ (List.getElem_mem _)) _ hj _ ht t] at t
  by_contra e
  have pw := (fact_shape a).1
  have lower := k.adjacent _ hj _ ht t _ (onG _ (List.getElem_mem (n:=l+1) (by omega)))
    (List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega))
  rw [List.getLast_eq_getElem ne] at lower
  exact lower.not_gt (List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega))

/-- It suffices to transfer the triples and keep the image of every
point sparse. -/
theorem Fan.copy (k : Fan G p) (high : ∀ x ∈ G, d ≤ x)
    (mono : ∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y)
    (s : ∀ x ∈ G, Sparse (f x))
    (tr : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, x < y → y < z →
      (Fact [x,y,z] 1 ↔ Fact [f x,f y,f z] 1)) : Copy d G f := by
  refine ⟨mono,fun _ i lt => (lt.not_ge (high _ i)).elim,?_⟩
  intro zs l onG
  have sh := shape_map_iff_of_strictMonoOn (l:=l) mono onG
  rcases lt_or_ge zs.length (l+2) with t|t
  · exact (fact_iff_shape_of_len_lt t).trans
      (sh.trans (fact_iff_shape_of_len_lt (by simpa using t)).symm)
  have ne : zs ≠ [] := by intro e; simp [e] at t
  have top := List.getLast?_eq_some_getLast ne
  have top' : (zs.map f).getLast? = some (f (zs.getLast ne)) := by
    rw [List.getLast?_map,top]; rfl
  have tm : l+2 ≤ (zs.map f).length := by simpa using t
  have s0 : Sparse ((zs.map f)[0]'(by omega)) := by
    rw [List.getElem_map]; exact s _ (onG _ (List.getElem_mem _))
  have main (u : ShapedFacts.Shape zs l) (n : zs.length = l+2) :
      Fact zs l ↔ Fact (zs.map f) l := by
    have h0 : zs[0]'(by omega) < zs[l]'(by omega) :=
      List.pairwise_iff_getElem.mp u.1 _ _ _ _ u.2.1
    have hl : zs[l]'(by omega) < zs.getLast ne := by
      rw [List.getLast_eq_getElem ne]
      exact List.pairwise_iff_getElem.mp u.1 _ _ _ _ (by omega)
    rw [one_pin_iff u n top,one_pin_iff (sh.mp u) (by simpa using n) top',
      List.getElem_map,List.getElem_map]
    exact tr _ (onG _ (List.getElem_mem _)) _ (onG _ (List.getElem_mem _)) _
      (onG _ (List.getLast_mem ne)) h0 hl
  exact ⟨fun v => (main (fact_shape v) (k.short onG v t)).mp v,
    fun v => (main (sh.mpr (fact_shape v)) (by
      simpa using (sparse_row v tm top' s0).1)).mpr v⟩

omit [WellFoundedLT Ω] in
def place (G : Finset Ω) (x : Ω) := (G.filter (· < x)).card

omit [WellFoundedLT Ω] in
theorem place_strict (i : x ∈ G) (u : x < y) : place G x < place G y := by
  refine Finset.card_lt_card ⟨?_,?_⟩
  · intro z hz
    obtain ⟨w,e⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨w,e.trans u⟩
  intro h
  exact (lt_irrefl x) (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨i,u⟩))).2

omit [WellFoundedLT Ω] in
theorem place_le (G : Finset Ω) (x : Ω) : place G x ≤ G.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem Fan.slots (k : Fan G p) (s : Stopped r)
    (v : Reach r (run reg r (5 * G.card + 3))) :
    ∃ j : Ω → ℕ, j p = 0 ∧ (∀ x ∈ G, j x ≤ 5 * G.card + 3) ∧
      (∀ x ∈ G, ∀ y ∈ G, x < y → j x < j y) ∧
      ∀ x ∈ G, ∀ y ∈ G, x < y →
        ((Fact [p,x,y] 1 ∧ Mark reg r (j x) ∧ j y = j x+1) ∨ (¬ Fact [p,x,y] 1 ∧ j x+1 < j y)) := by
  classical
  have marks (x : Ω) := exists_mark reg s (5 * place G x)
    (v.trim (run_ge reg r _) ((run_strict reg r).monotone
      (by have := place_le G x; omega)))
  choose m lo hi mark using marks
  let C (x) := ∃ t ∈ G, Fact [p,t,x] 1
  let j (x) := if x = p then 0 else if h : C x then m h.choose + 1 else m x
  have jp : j p = 0 := by simp [j]
  have offset (x) (hx : x ∈ G) :
      j x ≤ 5 * place G x + 2 := by
    by_cases e : x = p
    · rw [e,jp]; omega
    unfold j
    rw [if_neg e]
    split
    · rename_i h
      have w := place_strict h.choose_spec.1 (triple_shape h.choose_spec.2).2
      have := hi h.choose
      omega
    exact hi x
  have edge (x) (hx : x ∈ G) (y) (hy : y ∈ G) (xy : x < y) :
      ((Fact [p,x,y] 1 ∧ Mark reg r (j x) ∧ j y = j x+1) ∨ (¬ Fact [p,x,y] 1 ∧ j x+1 < j y)) := by
    have yp := ((k.base _ hx).trans_lt xy).ne'
    by_cases c : C y
    · let t := c.choose
      have tm : t ∈ G := c.choose_spec.1
      have u : Fact [p,t,y] 1 := c.choose_spec.2
      have jy : j y = m t + 1 := by dsimp [j]; rw [if_neg yp,dif_pos c]
      rcases lt_trichotomy x t with xt|e|tx
      · right
        refine ⟨fun g => xt.ne (k.pred_unique hx tm hy g u),?_⟩
        have := offset x hx
        have := place_strict hx xt
        have := lo t
        omega
      · subst x
        have tp := (triple_shape u).1.ne'
        have nc : ¬ C t := fun ⟨q,hq,w⟩ => k.disjoint _ hq _ tm _ hy w u
        have jt : j t = m t := by dsimp [j]; rw [if_neg tp,dif_neg nc]
        exact .inl ⟨u,by rw [jt]; exact mark t,by rw [jt,jy]⟩
      exact (xy.not_ge (k.adjacent _ tm _ hy u _ hx tx)).elim
    right
    refine ⟨fun g => c ⟨x,hx,g⟩,?_⟩
    have jy : j y = m y := by dsimp [j]; rw [if_neg yp,dif_neg c]
    have := offset x hx
    have := place_strict hx xy
    have := lo y
    omega
  refine ⟨j,jp,fun x hx => ?_,?_,edge⟩
  · have := offset x hx
    have := place_le G x
    omega
  intro x hx y hy xy
  rcases edge x hx y hy xy with ⟨_,_,e⟩ | ⟨_,e⟩ <;> omega


theorem sparse_covBy (u : a ⋖ b) : Sparse b :=
  ⟨{a},by simp [u.1],fun t w h => (u.2 (h a (Finset.mem_singleton_self _)) w).elim⟩

theorem Fan.embed (k : Fan G p) (high : ∀ x ∈ G, d ≤ x) (s : Stopped r)
    (v : Reach r (run reg r (5 * G.card + 3))) :
    ∃ f, Copy d G f ∧ (∀ x ∈ G, r ≤ f x ∧ f x ≤ run reg r (5 * G.card + 3)) ∧
      ∀ x ∈ G, Sparse (f x) := by
  obtain ⟨j,jp,w,m,u⟩ := k.slots reg s v
  let f (x) := run reg r (j x)
  have e : f p = r := by rw [show f p = run reg r (j p) from rfl,jp]; rfl
  have sp (x) (_ : x ∈ G) : Sparse (f x) := by
    unfold f
    cases j x with
    | zero => exact sparse_of_stopped s
    | succ i => exact sparse_covBy (run_cov reg r i)
  have mono (x) (i : x ∈ G) (y) (h : y ∈ G) (t : x < y) : f x < f y :=
    run_strict reg r (m x i y h t)
  refine ⟨f,k.copy high mono sp ?_,fun x hx =>
    ⟨run_ge reg r _,(run_strict reg r).monotone (w _ hx)⟩,sp⟩
  intro x hx y hy z hz _ yz
  rcases (k.base x hx).lt_or_eq with px|rfl
  · have ix := m p k.mem x hx px
    obtain ⟨i,t⟩ := Nat.exists_eq_succ_of_ne_zero (show j x ≠ 0 by omega)
    have cov : run reg r i ⋖ f x := by unfold f; rw [t]; exact run_cov reg r _
    exact iff_of_false (fun a => px.ne (k.head _ hx _ hy _ hz a).symm)
      (no_triple_succ cov _ _)
  rw [e]
  rcases u y hy z hz yz with ⟨a,h,eq⟩|⟨a,l⟩
  · exact iff_of_true a (by unfold f; rw [eq]; exact h)
  apply iff_of_false a
  intro h
  exact ((sparse_of_stopped s).triple_covBy h).2 (run_cov reg r (j y)).1 (run_strict reg r l)

theorem Fan.realize (k : Fan G p) (low : ∀ x ∈ F, x < D)
    (high : ∀ x ∈ G, D ≤ x) (bd : b < D) :
    ∃ f, PosCopy D (F ∪ G) f ∧ Copy D G f ∧ (∀ x ∈ G, b < f x ∧ f x < D) ∧
      ∀ x ∈ G, Sparse (f x) := by
  classical
  obtain ⟨q,w,bq,scr⟩ := ((least_blocks reg).stopped reg).screen bd low
  obtain ⟨r,qr,s,v,t,u⟩ := long_root reg low w (5 * G.card + 3)
  obtain ⟨g,cg,m,sp⟩ := k.embed reg high s v
  have z (x) (j : x ∈ G) : q < g x ∧ g x < D :=
    ⟨qr.trans_le (m x j).1,(m x j).2.trans_lt t⟩
  have cp : Copy (botI reg) G g :=
    ⟨cg.1,fun x _ h => ((botI_le reg x).not_gt h).elim,cg.2.2⟩
  let f (x) := if x < D then x else g x
  have a := posCopy_splice_of_screen reg scr w high cp z
    (fun x hx => u _ (m x hx).1 (m x hx).2)
  have eq (x) (i : x ∈ G) : f x = g x := if_neg (high _ i).not_gt
  have k' : Copy D G f := (no_add_iff
    (posCopy_mono_subset a.1 (Finset.subset_union_right (s₁:=F) (s₂:=G)))).mp a.2.2
  refine ⟨f,a.1,k',fun x i => ?_,fun x i => ?_⟩
  · rw [eq _ i]
    exact ⟨bq.trans_lt (z _ i).1,(z _ i).2⟩
  rw [eq _ i]
  exact sp _ i

theorem Fan.signed (k : Fan G p) (high : ∀ x ∈ G, D ≤ x) (bd : b < D) :
    ∃ f, Copy (botI reg) G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  obtain ⟨f,_,v,u,_⟩ := k.realize reg (F:=∅) (by simp) high bd
  exact ⟨f,⟨v.1,fun x _ q => ((botI_le reg x).not_gt q).elim,v.2.2⟩,u⟩

theorem Fan.no_loss (k : Fan G p) : ¬ HighLoss D F G := by
  intro loss
  obtain ⟨f,u,v,t,_⟩ := k.realize reg loss.1 loss.2.1
    ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg))
  apply (no_add_iff (posCopy_of_copy v)).mpr v
  apply loss.2.2 _ u
  intro x hx
  rcases Finset.mem_union.mp hx with i|i
  · exact (u.2.1 _ (Finset.mem_union_left _ i) (loss.1 _ i)).trans_lt (loss.1 _ i)
  exact (t _ i).2

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Fan.copy
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Fan.embed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Fan.realize
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Fan.no_loss

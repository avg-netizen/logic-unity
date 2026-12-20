import LogicUnity.CrossRepo.ImageCoreCofinalLiftOffsets


namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

/-!
# All finite matrices of initial segments at one pivot

On a finite diagram with one pivot, each earlier point may fire at
any initial segment of the later points. Both empty rows and empty
columns are allowed. Assume all true nontrivial facts have one pin.
We produce cofinal signed copies below the least positive core
with every prescribed low positive test and no terminal pair.
-/

variable {reg : Reg Ω}

def Short (G : Finset Ω) :=
  ∀ zs l, (∀ x ∈ zs, x ∈ G) → Fact zs l → l+2 ≤ zs.length → zs.length = l+2

theorem Short.copy (k : Short G) (high : ∀ x ∈ G, d ≤ x)
    (mono : ∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y)
    (s : Short (G.image f))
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
  have sub (x) (i : x ∈ zs.map f) : x ∈ G.image f := by
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp i
    exact Finset.mem_image_of_mem f (onG _ j)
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
  exact ⟨fun v => (main (fact_shape v) (k _ _ onG v t)).mp v,
    fun v => (main (sh.mpr (fact_shape v)) (by simpa using s _ _ sub v tm)).mpr v⟩

theorem short_of_single_pivot
    (only : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → y = a)
    (small : ∀ x ∈ G, x < a → ∀ r, ¬r ⋖ x)
    (lim : ∀ z ∈ G, z ≤ run reg a n) : Short G := by
  intro zs l onG h u
  have ne : zs ≠ [] := by intro e; simp [e] at u
  have top := List.getLast?_eq_some_getLast ne
  have v := onG _ (List.getLast_mem ne)
  have w := onG _ (List.getElem_mem (n:=0) (by omega))
  have e := only _ w _ (onG _ (List.getElem_mem _)) _ v (pivot_triple h u top)
  refine finite_row_short h top u (n:=n) (reg:=reg) (by rw [e]; exact lim _ v) ?_ ?_
  · intro t
    exact small _ (onG _ (List.getElem_mem _))
      ((List.pairwise_iff_getElem.mp (fact_shape h).1 _ _ _ _ (by omega)).trans_eq e)
  intro _ y i l t
  exact l.ne (e.trans (only _ w _ (onG _ i) _ v t).symm)

structure Matrix (G : Finset Ω) (p : Ω) : Prop where
  pivot : p ∈ G
  short : Short G
  only : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → y = p
  init : ∀ x ∈ G, ∀ z ∈ G, Fact [x,p,z] 1 → ∀ y ∈ G, p < y → y < z → Fact [x,p,y] 1

open Classical in
noncomputable def sizeAt (G : Finset Ω) (p x : Ω) :=
  (G.filter fun z => Fact [x,p,z] 1).sup fun z => place G z + 1

theorem sizeAt_le (G : Finset Ω) (p x : Ω) : sizeAt G p x ≤ G.card+1 := by
  classical
  exact Finset.sup_le fun z _ => Nat.succ_le_succ (place_le G z)

theorem Matrix.at (t : Matrix G p) (i : x ∈ G) (j : z ∈ G) (l : p < z) :
    Fact [x,p,z] 1 ↔ place G z + 1 ≤ sizeAt G p x := by
  classical
  constructor
  · intro h
    exact Finset.le_sup (f:=fun y => place G y + 1) (Finset.mem_filter.mpr ⟨j,h⟩)
  intro e
  by_contra u
  have b : sizeAt G p x ≤ place G z := by
    apply Finset.sup_le
    intro y iy
    obtain ⟨k,m⟩ := Finset.mem_filter.mp iy
    rcases lt_trichotomy y z with r|r|r
    · exact place_strict k r
    · exact (u (r ▸ m)).elim
    exact (u (t.init _ i _ k m _ j l r)).elim
  exact Nat.not_succ_le_self _ (e.trans b)

theorem Band.guard {w : Ω → ℕ} (v : Band reg F G b d n w a g)
    (low : ∀ x ∈ F, x ≤ b) (bound : ∀ x ∈ G, w x ≤ n) :
    ∃ g', Band reg F G b d n w a g' ∧ ∃ r < a, (∀ x ∈ G, r < g' x) ∧
      Width reg n r a ∧ Cap reg n r := by
  obtain ⟨y,h⟩ := v.wide
  have ia : Inside F b d a := v.tail 0 (by omega)
  obtain ⟨r,e,j,k,c⟩ := h.marker (F:={b}) (by simpa using ia.1)
  have br := j b (Finset.mem_singleton_self _)
  obtain ⟨g',m,u⟩ := h.assign e w bound
  refine ⟨g',⟨v.wide,v.tail,m,fun _ i => (u _ i).2.1,fun _ i => (u _ i).2.2,?_⟩,
    r,e,fun _ i => (u _ i).1,k,c⟩
  intro x i
  obtain ⟨s,t,_⟩ := u _ i
  exact ⟨br.trans s,t.lt.trans ia.2.1,fun _ _ q =>
    t.pin.terminal (fun _ j => (low _ j).trans_lt (br.trans s)) (ia.2.2 _ _ q)⟩

theorem Matrix.realize (t : Matrix G p) (high : ∀ x ∈ G, d ≤ x)
    (v₀ : Band reg F G b d (G.card+1) (sizeAt G p) a g) (low : ∀ x ∈ F, x ≤ b)
    (lim : ∀ y, ¬ y ⋖ d) :
    ∃ f, Copy d G f ∧ (∀ x ∈ G, Inside F b d (f x)) ∧ Clear d (G.image f) := by
  obtain ⟨g,v,r,ra,guard,wd,capr⟩ := v₀.guard low (fun _ _ => sizeAt_le _ _ _)
  let f (x) := if x < p then g x else if x = p then a else run reg a (place G x + 2)
  have left (x) (l : x < p) : f x = g x := if_pos l
  have mid : f p = a := by simp [f]
  have right (x) (l : p < x) : f x = run reg a (place G x + 2) := by
    simp [f,l.not_gt,l.ne']
  have lft (x) (i : x ∈ G) (l : x < p) := (left _ l).trans_lt (v.width _ i).lt
  have rgt (x) (l : p < x) : a < f x := by
    rw [right _ l]
    exact (run_strict reg a) (show 0 < place G x + 2 by omega)
  have up (x) (l : p ≤ x) : a ≤ f x :=
    l.eq_or_lt.elim (fun e => (e.symm ▸ mid).ge) (fun j => (rgt _ j).le)
  have inner (x) (i : x ∈ G) : Inside F b d (f x) := by
    rcases lt_trichotomy x p with e|e|e
    · rw [left _ e]; exact v.test _ i
    · rw [e,mid]; exact v.tail 0 (by omega)
    rw [right _ e]; exact v.tail _ (by have := place_le G x; omega)
  have mono (x) (i : x ∈ G) (y) (j : y ∈ G) (l : x < y) : f x < f y := by
    rcases lt_or_ge y p with e|e
    · rw [left _ e,left _ (l.trans e)]
      exact v.strict _ i _ j l
    rcases lt_trichotomy x p with u|u|u
    · exact (lft _ i u).trans_le (up _ e)
    · rw [u,mid]; exact rgt _ (u.symm.trans_lt l)
    rw [right _ u,right _ (u.trans l)]
    exact run_strict reg _ (Nat.add_lt_add_right (place_strict i l) _)
  have small (x) (i : x ∈ G.image f) (l : x < a) : ∀ r, ¬ r ⋖ x := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    have e := lt_of_not_ge (fun u => l.not_ge (up _ u))
    rw [left _ e]; exact (v.width _ j).pin.no_prev
  have bound (x) (i : x ∈ G.image f) : x ≤ run reg a (G.card+1+1) := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    rcases lt_trichotomy y p with e|e|e
    · exact (lft _ j e).le.trans (run_ge reg _ _)
    · rw [e,mid]; exact run_ge reg _ _
    rw [right _ e]
    exact (run_strict reg _).monotone (by have := place_le G y; omega)
  obtain ⟨y,w⟩ := v.wide
  have cap (x) (i : x ∈ G.image f) (z) (j : z ∈ G.image f) (pin : Pin x z) :
      ∃ n, Cap reg n x := by
    have xa : x < a := by
      by_contra! e
      rcases e.eq_or_lt with l|l
      · rw [← l] at pin; exact w.no_short_pin (bound _ j) pin
      obtain ⟨r,e⟩ := run_limit reg l (pin.lt.le.trans (bound _ j))
      exact pin.no_prev _ e
    obtain ⟨q,k,rfl⟩ := Finset.mem_image.mp i
    have e := lt_of_not_ge (fun u => xa.not_ge (up _ u))
    rw [left _ e]
    exact ⟨_,v.cap _ k⟩
  have only (x) (i : x ∈ G.image f) (q) (j : q ∈ G.image f)
      (z) (k : z ∈ G.image f) (h : Fact [x,q,z] 1) : q = a := by
    obtain ⟨_,c⟩ := cap _ i _ j ⟨_,h⟩
    rcases lt_trichotomy z a with l|l|l
    · exact (c.no_limit (small _ k l) _ h).elim
    · rw [l] at h; exact (c.no_limit w.pin.no_prev _ h).elim
    rcases lt_trichotomy q a with u|u|u
    · exact (((run_below reg u w.pin.no_prev _).trans l).not_ge (c.bound h)).elim
    · exact u
    have rx : r < x := by
      obtain ⟨s,g',rfl⟩ := Finset.mem_image.mp i
      rcases lt_or_ge s p with e|e
      · rw [left _ e]; exact guard _ g'
      exact ra.trans_le (up _ e)
    exact (capr.no_pin (wd.interval u (bound _ j)) rx ⟨_,h⟩).elim
  have tr (x) (i : x ∈ G) (y) (j : y ∈ G) (z) (k : z ∈ G)
      (xy : x < y) (yz : y < z) : Fact [x,y,z] 1 ↔ Fact [f x,f y,f z] 1 := by
    have sub (x) (i : x ∈ G) := Finset.mem_image_of_mem f i
    by_cases yp : y = p
    · subst y
      rw [t.at i k yz,left _ xy,mid,right _ yz]
      refine ⟨fun e => (v.width _ i).interval ((run_strict reg a)
        (show 0 < place G z + 2 by omega)) ((run_strict reg a).monotone (by omega)),?_⟩
      intro h
      have l := (run_strict reg a).le_iff_le.mp ((v.cap _ i).bound h)
      omega
    have ne : f y ≠ a := by
      rcases lt_or_gt_of_ne yp with e|e
      exacts [(lft _ j e).ne,(rgt _ e).ne']
    exact iff_of_false (fun h => yp (t.only _ i _ j _ k h))
      (fun h => ne (only _ (sub _ i) _ (sub _ j) _ (sub _ k) h))
  refine ⟨f,t.short.copy high mono (short_of_single_pivot only small bound) tr,inner,?_⟩
  intro x i z j h
  obtain ⟨_,c⟩ := cap _ i _ j ⟨_,h⟩
  exact c.no_limit lim _ h

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem Matrix.clearLift (t : Matrix G p) (high : ∀ x ∈ G, D ≤ x) : ClearLift D G := by
  intro F low b u
  obtain ⟨r,e,m,s⟩ := ((least_blocks reg).stopped reg).screen u low
  have l (x) (i : x ∈ F) := (s _ i).1
  obtain ⟨_,_,k⟩ := exists_band reg l e (sizeAt G p) (G:=G) (fun _ _ => sizeAt_le _ _ _)
  obtain ⟨f,c,v,w⟩ := t.realize high k l (fun _ h =>
    posCoreI_not_covBy reg (leastPosCoreI_posCoreI reg) h)
  obtain ⟨g,p,q,h,j⟩ := clear_of_tests reg s e high c
    (fun _ i => ⟨(v _ i).1,(v _ i).2.1⟩) (fun _ i => (v _ i).2.2) w
  exact ⟨g,p,q,fun _ i => ⟨m.trans_lt (h _ i).1,(h _ i).2⟩,j⟩

theorem Matrix.signed (k : Matrix G p) (high : ∀ x ∈ G, D ≤ x) (bd : b < D) :
    ∃ f, Copy (botI reg) G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  obtain ⟨f,_,v,u⟩ := (k.clearLift reg high).lift ∅ (by simp) b bd
  exact ⟨f,⟨v.1,fun x _ q => ((botI_le reg x).not_gt q).elim,v.2.2⟩,u⟩

theorem Matrix.no_loss (k : Matrix G p) : ¬ HighLoss D F G := by
  intro t
  exact (k.clearLift reg t.2.1).lift.no_loss
    ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)) t

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.short_of_single_pivot
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Matrix.clearLift
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Matrix.signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Matrix.no_loss

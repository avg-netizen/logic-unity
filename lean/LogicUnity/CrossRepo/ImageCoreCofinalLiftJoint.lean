import LogicUnity.CrossRepo.ImageCoreCofinalLiftSeparated

/-!
# Exact copies with arbitrarily many heads sharing a final pair

A positive copy supplies distinct predecessors of a common pivot.
Take the least predecessor in each available interval. These heads
are sparse. No earlier roof can occur, since the possible roofs before
the final pair are themselves heads. A pin through an intermediate
point also gives reach through the successor of its target, allowing
the final roof to be shortened while retaining the low tests.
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

theorem Pin.least_above (k : Pin a b) (u : ∀ x ∈ F, x < a) :
    ∃ r ≤ a, Pin r b ∧ (∀ x ∈ F, x < r) ∧ Sparse r := by
  let S := {r | Pin r b ∧ ∀ x ∈ F, x < r}
  have h : a ∈ S := ⟨k,u⟩
  let r := wellFounded_lt.min S ⟨a,h⟩
  have v : r ∈ S := wellFounded_lt.min_mem S _
  refine ⟨r,wellFounded_lt.min_le h,v.1,v.2,F,v.2,?_⟩
  intro t tr w z e
  have l : t ∈ S := ⟨(show Pin t r from ⟨_,e⟩).trans v.1,w⟩
  exact tr.not_ge (wellFounded_lt.min_le l)

theorem Pin.reach_succ (k : Pin a b) (t : Pin b c) (w : c ⋖ d) : Reach a d := by
  have ac := (k.trans t).reach
  refine ⟨ac.1.trans w.1.le,?_⟩
  intro F s
  obtain ⟨g,u,_,v⟩ := t.test (F:=F) (fun _ i => le_of_not_gt (fun e => w.2 e (s _ i)))
  have lim (x) (i : x ∈ F.image g) : x < c := by
    obtain ⟨p,j,rfl⟩ := Finset.mem_image.mp i
    exact (v _ j).trans_lt t.lt
  obtain ⟨h,q,l⟩ := ac.2 _ lim
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem g i
  exact ⟨h ∘ g,posCopy_comp k.lt.le u sub q,fun _ i => l _ (sub _ i)⟩

theorem Pin.terminal (k : Pin a b) (u : ∀ x ∈ F, x < a) (v : TerminalType F b xs l) :
    TerminalType F a xs l := by
  let A := insert b F
  have below (x) (i : x ∈ A) : x ≤ b :=
    (Finset.mem_insert.mp i).elim Eq.le (fun s => (u _ s).le.trans k.lt.le)
  obtain ⟨f,h,e,_⟩ := k.test below
  have t := positive_type u h (Finset.subset_insert _ _) (Finset.mem_insert_self b F) xs l v.1 v.2
  exact ⟨v.1,by rwa [e] at t⟩

/-- A triple may be shortened to the next roof without losing
any positive terminal tests with a screen below its head. -/
theorem shorten_terminal (h : Fact [a,b,c] 1) (e : b ⋖ d) (s : Screen F p)
    (u : p < a) (v : TerminalType F b xs l) (w : TerminalType F c xs l) :
    TerminalType F d xs l := by
  by_cases eq : d = c
  · rwa [eq]
  have gap : ¬ b ⋖ c := by
    intro t
    rcases lt_or_gt_of_ne eq with j|j
    exacts [t.2 e.1 j,e.2 t.1 j]
  obtain ⟨r,_,m,z,_,j⟩ := incoming h gap {p} (by simpa)
  have pr := m p (Finset.mem_singleton_self _)
  have t := (show Pin r a from ⟨_,j⟩).reach_succ ⟨_,h⟩ e
  have k := (show Pin r a from ⟨_,j⟩).trans ⟨_,h⟩
  have low (x) (i : x ∈ xs) := (s _ (v.1 _ i)).1.trans_lt pr
  refine ⟨v.1,?_⟩
  cases xs with
  | nil =>
    have n := (fact_shape v.2).2
    simp at n
    omega
  | cons x zs =>
    have a' : Safe x r := safe_of_stop (low _ List.mem_cons_self).le
      ((s _ (v.1 _ List.mem_cons_self)).2 _ pr)
    exact (t.interval t.1 le_rfl a' rfl low).mpr
      ((t.interval k.lt.le e.1.le a' rfl low).mp v.2)

structure Joint (G : Finset Ω) (p q : Ω) : Prop where
  pivot : p ∈ G
  roof : q ∈ G
  lt : p < q
  endpt : ∀ x ∈ G, x ≤ p ∨ x = q
  active : ∀ x ∈ G, x < p → Fact [x,p,q] 1
  only : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → y = p

theorem Joint.row (k : Joint G p q) (v : ∀ x ∈ zs, x ∈ G)
    (shape : ShapedFacts.Shape zs l) (n : l+2 ≤ zs.length) :
    Fact zs l ↔ zs.length = l+2 ∧ zs[l]'(by omega) = p := by
  have ne : zs ≠ [] := by intro e; simp [e] at n
  have last := List.getLast?_eq_some_getLast ne
  have hi (t : Ω) (i : t ∈ zs) (u : p < t) : t = q :=
    (k.endpt _ (v _ i)).resolve_left u.not_ge
  have roof (m : zs[l]'(by omega) = p) : zs.getLast ne = q := by
    apply hi _ (List.getLast_mem ne)
    rw [List.getLast_eq_getElem ne,← m]
    exact List.pairwise_iff_getElem.mp shape.1 _ _ _ _ (by omega)
  constructor
  · intro h
    have u := pivot_triple h n last
    have e := k.only _ (v _ (List.getElem_mem _)) _ (v _ (List.getElem_mem _))
      _ (v _ (List.getLast_mem ne)) u
    refine ⟨?_,e⟩
    by_contra t
    have z := roof e
    rw [List.getLast_eq_getElem ne] at z
    have a : zs[l+1]'(by omega) = q := hi _ (List.getElem_mem _) (by
      rw [← e]; exact List.pairwise_iff_getElem.mp shape.1 _ _ _ _ (by omega))
    exact (List.pairwise_iff_getElem.mp shape.1 (l+1) (zs.length-1) (by omega) (by omega)
      (by omega)).ne (a.trans z.symm)
  rintro ⟨t,e⟩
  rw [one_pin_iff shape t last,e,roof e]
  apply k.active _ (v _ (List.getElem_mem _))
  rw [← e]
  exact List.pairwise_iff_getElem.mp shape.1 _ _ _ _ shape.2.1

theorem Joint.copy (k : Joint G p q) (u : Joint (G.image f) (f p) (f q))
    (v : ∀ x ∈ G, d ≤ x) (mono : ∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y) :
    Copy d G f := by
  refine ⟨mono,fun _ i w => (w.not_ge (v _ i)).elim,?_⟩
  intro zs l sub
  have eq := shape_map_iff_of_strictMonoOn (l:=l) mono sub
  rcases lt_or_ge zs.length (l+2) with n|n
  · rw [fact_iff_shape_of_len_lt n,fact_iff_shape_of_len_lt (by simpa using n)]
    exact eq
  by_cases sh : ShapedFacts.Shape zs l
  · have m (x) (i : x ∈ zs.map f) : x ∈ G.image f := by
      obtain ⟨t,j,rfl⟩ := List.mem_map.mp i
      exact Finset.mem_image_of_mem f (sub _ j)
    rw [k.row sub sh n,u.row m (eq.mp sh) (by simpa using n)]
    simp only [List.getElem_map,List.length_map]
    apply and_congr_right
    intro _
    refine ⟨congrArg f,fun e => ?_⟩
    rcases lt_trichotomy (zs[l]'(by omega)) p with a|a|a
    · exact ((mono _ (sub _ (List.getElem_mem _)) _ k.pivot a).ne e).elim
    · exact a
    exact ((mono _ k.pivot _ (sub _ (List.getElem_mem _)) a).ne e.symm).elim
  exact iff_of_false (fun a => sh (fact_shape a)) (fun a => sh (eq.mpr (fact_shape a)))

/-- After shortening the roof, sparse active heads prevent every
unwanted triple on this finite set. -/
theorem joint_of_sparse (ip : p ∈ G) (iq : q ∈ G) (cov : p ⋖ q)
    (up : ∀ x ∈ G, x ≤ p ∨ x = q)
    (act : ∀ x ∈ G, x < p → Pin x p ∧ Sparse x) : Joint G p q := by
  refine ⟨ip,iq,cov.1,up,fun x i l => (act x i l).1.at_succ cov,?_⟩
  intro x i y j z w h
  obtain ⟨a,b⟩ := triple_shape h
  have yp : y ≤ p := by
    rcases up _ w with e|e
    · exact b.le.trans e
    exact le_of_not_gt fun k => cov.2 k (b.trans_eq e)
  have t := (act _ i (a.trans_le yp)).2.triple_covBy h
  rcases up _ w with m|m
  · rcases m.lt_or_eq with l|e
    · exact ((act _ w l).1.no_prev _ t).elim
    have r : Pin x y := ⟨_,h⟩
    have v := (act _ j (b.trans_eq e)).1
    exact (r.no_adjacent_after v (e ▸ t)).elim
  exact yp.eq_of_not_lt (fun l => t.2 l (cov.1.trans_eq m.symm))

def Tests (F : Finset Ω) (d x : Ω) :=
  ∀ xs l, TerminalType F d xs l → TerminalType F x xs l

theorem Joint.place (k : Joint G p q) (h0 : ∃ x ∈ G, x < p)
    (high : ∀ x ∈ G, d ≤ x) (v : PosCopy d G f) (s : Screen F b)
    (u : ∀ x ∈ G, b < f x ∧ f x < d) (t : ∀ x ∈ G, Tests F d (f x)) :
    ∃ g, Copy d G g ∧ (∀ x ∈ G, b < g x ∧ g x < d) ∧
      (∀ x ∈ G, Tests F d (g x)) ∧ g p ⋖ g q ∧
      (∀ x ∈ G, x < p → Pin (g x) (g p) ∧ Sparse (g x)) := by
  classical
  have pq := v.1 _ k.pivot _ k.roof k.lt
  obtain ⟨z,cov,zq⟩ := first_successor pq
  have fact (x) (i : x ∈ G) (l : x < p) : Fact [f x,f p,f q] 1 :=
    v.2.2 [x,p,q] 1 (by simp [i,k.pivot,k.roof]) (k.active _ i l)
  obtain ⟨x0,i0,l0⟩ := h0
  have tz : Tests F d z := fun _ _ h => shorten_terminal (fact _ i0 l0) cov s (u _ i0).1
    (t _ k.pivot _ _ h) (t _ k.roof _ _ h)
  have points (x : Ω) : ∃ y, (x ∈ G → x < p → y ≤ f x ∧ b < y ∧ Pin y (f p) ∧
      Sparse y ∧ ∀ w ∈ G, w < x → f w < y) := by
    by_cases m : x ∈ G ∧ x < p
    · let A := insert b ((G.filter (· < x)).image f)
      have upper (w) (i : w ∈ A) : w < f x := by
        rcases Finset.mem_insert.mp i with e|e
        · exact e.trans_lt (u _ m.1).1
        obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp e
        exact v.1 _ (Finset.mem_filter.mp h).1 _ m.1 (Finset.mem_filter.mp h).2
      obtain ⟨r,le,h,l,w⟩ := (show Pin (f x) (f p) from ⟨_,fact _ m.1 m.2⟩).least_above upper
      exact ⟨r,fun _ _ => ⟨le,l _ (Finset.mem_insert_self _ _),h,w,fun _ i j =>
        l _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨i,j⟩)))⟩⟩
    exact ⟨x,fun i j => (m ⟨i,j⟩).elim⟩
  choose a ha using points
  let g (x) := if x < p then a x else if x = p then f p else z
  have gp : g p = f p := by simp [g]
  have gq : g q = z := by simp [g,k.lt.ne',k.lt.not_gt]
  have low (x) (i : x ∈ G) (l : x < p) := ha _ i l
  have cases' (x) (i : x ∈ G) : x < p ∨ x = p ∨ x = q :=
    (k.endpt _ i).elim (fun e => e.lt_or_eq.imp id Or.inl) (fun e => .inr (.inr e))
  have upper (x) (i : x ∈ G) : g x ≤ f x := by
    rcases cases' _ i with j|j|j
    · rw [show g x = a x from if_pos j]; exact (low _ i j).1
    · rw [j,gp]
    rw [j,gq]; exact zq
  have before (x) (i : x ∈ G) (l : x < q) : g x ≤ f p := by
    have xp := (k.endpt _ i).resolve_right l.ne
    rcases xp.lt_or_eq with j|j
    · exact (upper _ i).trans (v.1 _ i _ k.pivot j).le
    rw [j,gp]
  have mono (x) (i : x ∈ G) (y) (j : y ∈ G) (l : x < y) : g x < g y := by
    rcases cases' _ j with h|h|h
    · rw [show g y = a y from if_pos h]
      exact (upper _ i).trans_lt ((low _ j h).2.2.2.2 _ i l)
    · rw [h,gp]; exact (upper _ i).trans_lt (v.1 _ i _ k.pivot (l.trans_eq h))
    rw [h,gq]; exact (before _ i (l.trans_eq h)).trans_lt cov.1
  have pin (x) (i : x ∈ G) (l : x < p) : Pin (g x) (g p) ∧ Sparse (g x) := by
    rw [show g x = a x from if_pos l,gp]
    exact ⟨(low _ i l).2.2.1,(low _ i l).2.2.2.1⟩
  have cov' : g p ⋖ g q := by rw [gp,gq]; exact cov
  have joint : Joint (G.image g) (g p) (g q) := by
    refine joint_of_sparse (Finset.mem_image_of_mem _ k.pivot)
      (Finset.mem_image_of_mem _ k.roof) cov' ?_ ?_
    · intro y m
      obtain ⟨x,i,rfl⟩ := Finset.mem_image.mp m
      rcases cases' _ i with j|j|j
      · exact .inl (mono _ i _ k.pivot j).le
      · rw [j]; exact .inl le_rfl
      rw [j]; exact .inr rfl
    intro y m l
    obtain ⟨x,i,rfl⟩ := Finset.mem_image.mp m
    exact pin _ i (lt_of_not_ge fun h => h.eq_or_lt.elim
      (fun e => l.ne (congrArg g e.symm)) (fun e => l.not_gt (mono _ k.pivot _ i e)))
  refine ⟨g,k.copy joint high mono,?_,?_,cov',pin⟩
  · intro x i
    refine ⟨?_,(upper _ i).trans_lt (u _ i).2⟩
    rcases cases' _ i with j|j|j
    · rw [show g x = a x from if_pos j]; exact (low _ i j).2.1
    · rw [j,gp]; exact (u _ k.pivot).1
    rw [j,gq]; exact (u _ k.pivot).1.trans cov.1
  intro x i
  rcases cases' _ i with j|j|j
  · rw [show g x = a x from if_pos j]
    exact fun _ _ h => (low _ i j).2.2.1.terminal (fun _ w =>
      (s _ w).1.trans_lt (low _ i j).2.1) (t _ k.pivot _ _ h)
  · rw [j,gp]; exact t _ k.pivot
  rw [j,gq]; exact tz

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem clear_of_tests (s : Screen F b) (v : b < D) (high : ∀ x ∈ G, D ≤ x)
    (c : Copy D G f) (u : ∀ x ∈ G, b < f x ∧ f x < D)
    (t : ∀ x ∈ G, Tests F D (f x)) (e : Clear D (G.image f)) :
    ∃ h, PosCopy D (F ∪ G) h ∧ Copy D G h ∧
      (∀ x ∈ G, b < h x ∧ h x < D) ∧ Clear D (G.image h) := by
  have k : Copy (botI reg) G f :=
    ⟨c.1,fun x _ q => ((botI_le reg x).not_gt q).elim,c.2.2⟩
  let h (x) := if x < D then x else f x
  have a := posCopy_splice_of_screen reg s v high k u t
  have eq (x) (i : x ∈ G) : h x = f x := if_neg (high _ i).not_gt
  have j : Copy D G h := (no_add_iff
    (posCopy_mono_subset a.1 (Finset.subset_union_right (s₁:=F) (s₂:=G)))).mp a.2.2
  refine ⟨h,a.1,j,fun x i => ?_,?_⟩
  · rw [eq _ i]; exact u _ i
  rw [Finset.image_congr eq]; exact e

theorem screened_positive (low : ∀ x ∈ F, x < D) (high : ∀ x ∈ G, D ≤ x) (bd : b < D) :
    ∃ f, PosCopy D G f ∧ (∀ x ∈ G, b < f x ∧ f x < D) ∧
      ∀ x ∈ G, Tests F D (f x) := by
  obtain ⟨f,k,l,_,_⟩ := ended_over (leastPosCoreI_posCoreI reg) b bd low high
  have sub : G ⊆ F ∪ G := Finset.subset_union_right
  refine ⟨f,posCopy_mono_subset k sub,l,?_⟩
  intro x i xs m h
  exact ⟨h.1,positive_type low k Finset.subset_union_left (sub i) _ _ h.1
    ((least_terminal reg (high _ i) (fun _ j => low _ (h.1 _ j))).mpr h.2)⟩

theorem Joint.clearLift (k : Joint G p q) (high : ∀ x ∈ G, D ≤ x) : ClearLift D G := by
  by_cases ne : ∃ x ∈ G, x < p
  · intro F low b v
    obtain ⟨m,w,bm,scr⟩ := ((least_blocks reg).stopped reg).screen v low
    obtain ⟨f,pos,u,t⟩ := screened_positive reg low high w
    obtain ⟨g,c,j,z,e,pin⟩ := k.place ne high pos scr u t
    have clear : Clear D (G.image g) := by
      intro x i y o h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp i
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp o
      have ar : a < r := lt_of_not_ge fun b => b.eq_or_lt.elim
        (fun m => (triple_shape h).1.ne (congrArg g m.symm))
        (fun m => (triple_shape h).1.not_gt (c.1 _ hr _ ha m))
      have ap : a ≤ p := by
        rcases k.endpt _ hr with l|l
        · exact ar.le.trans l
        exact (k.endpt _ ha).resolve_right (ar.trans_eq l).ne
      rcases ap.lt_or_eq with l|l
      · obtain ⟨_,b',w'⟩ := leastPosCoreI_isLimit reg (triple_shape h).2
        exact ((pin _ ha l).2.triple_covBy h).2 b' w'
      have rq := (k.endpt _ hr).resolve_left (l.symm.trans_lt ar).not_ge
      rw [l,rq] at h
      obtain ⟨s,hs,y⟩ := ne
      exact (pin _ hs y).1.no_adjacent_after ⟨_,h⟩ e
    obtain ⟨h,a,r,o,d⟩ := clear_of_tests reg scr w high c j z clear
    exact ⟨h,a,r,fun _ i => ⟨bm.trans_lt (o _ i).1,(o _ i).2⟩,d⟩
  push Not at ne
  have sub : G ⊆ ({p,q} : Finset Ω) := by
    intro x i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact (k.endpt _ i).imp (fun j => j.antisymm (ne _ i)) id
  exact (small_charts ((Finset.card_le_card sub).trans
    (by simp [k.lt.ne]))).clearLift reg high

theorem Joint.signed (k : Joint G p q) (high : ∀ x ∈ G, D ≤ x) (bd : b < D) :
    ∃ f, Copy (botI reg) G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  obtain ⟨f,_,v,u⟩ := (k.clearLift reg high).lift ∅ (by simp) b bd
  exact ⟨f,⟨v.1,fun x _ q => ((botI_le reg x).not_gt q).elim,v.2.2⟩,u⟩

theorem Joint.no_loss (k : Joint G p q) : ¬ HighLoss D F G := by
  intro t
  exact (k.clearLift reg t.2.1).lift.no_loss
    ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)) t

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.reach_succ
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.shorten_terminal
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.joint_of_sparse
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Joint.clearLift
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Joint.signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Joint.no_loss

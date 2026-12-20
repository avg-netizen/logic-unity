import LogicUnity.CrossRepo.ImageCoreCofinalLiftBlocks

/-!
# Successive pivots at a stopped head

If the head a reaches b and no triple ending at b starts in [a,b),
there is a triple sending b to a at the very next roof. Along a
finite string of successors, two consecutive candidate pivots cannot
both fail. At the least positive core this produces arbitrarily long
finite strings inside single components below the core, in any
prescribed positive terminal class.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r : Ω} {zs : List Ω} {l n m : ℕ}
variable {F G : Finset Ω} {f : Ω → Ω}

theorem no_triple_succ (e : p ⋖ a) (b c : Ω) : ¬ Fact [a,b,c] 1 := by
  intro v
  have t := triple v
  obtain ⟨h,k,u⟩ := t.2 {p,a} (by simp [(triple_shape v).1,e.1.trans (triple_shape v).1])
  exact e.2 ((k.2.1 p (by simp) e.1).symm.trans_lt
    (k.1 p (by simp) a (by simp) e.1)) (u a (by simp))

theorem triple_at_next (s : Stopped a) (ab : a < b) (e : b ⋖ c)
    (t : Reach a b) (u : ∀ x, a ≤ x → ∀ y, ¬ Fact [x,y,b] 1) : Fact [a,b,c] 1 := by
  classical
  refine (triple_iff ab e.1).mpr ?_
  intro F _ hb
  have v (x) (i : x ∈ F) : x ≤ b := le_of_not_gt fun l => e.2 l (hb x i)
  have lt (x) (i : x ∈ F.erase b) : x < b :=
    (v _ (Finset.mem_erase.mp i).2).lt_of_ne (Finset.mem_erase.mp i).1
  obtain ⟨g,k,w⟩ := t.2 _ lt
  let f (x) := if x = b then a else g x
  have at_b : f b = a := if_pos rfl
  have below (x) (i : x ∈ F) (l : x < b) : f x < a := by
    rw [show f x = g x from if_neg l.ne]
    exact w _ (Finset.mem_erase.mpr ⟨l.ne,i⟩)
  have fix (x) (i : x ∈ F) (l : x < a) : f x = x :=
    (show f x = g x from if_neg (l.trans ab).ne).trans
      (k.2.1 _ (Finset.mem_erase.mpr ⟨(l.trans ab).ne,i⟩) l)
  have mono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y := by
    intro x hx y hy xy
    have xb := xy.trans_le (v _ hy)
    rcases (v _ hy).lt_or_eq with yb|rfl
    · simp only [f,if_neg xb.ne,if_neg yb.ne]
      exact k.1 _ (Finset.mem_erase.mpr ⟨xb.ne,hx⟩) _
        (Finset.mem_erase.mpr ⟨yb.ne,hy⟩) xy
    exact (below x hx xb).trans_eq at_b.symm
  refine ⟨f,⟨mono,fix,?_⟩,at_b,?_⟩
  · intro zs l mem h
    by_cases jb : b ∈ zs
    · rcases lt_or_ge zs.length (l+2) with n|n
      · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
          ((shape_map_iff_of_strictMonoOn mono mem).mp (fact_shape h))
      have ne : zs ≠ [] := by intro q; simp [q] at n
      have last : zs.getLast ne = b := by
        apply le_antisymm (v _ (mem _ (List.getLast_mem ne)))
        rw [← List.dropLast_append_getLast ne] at jb
        rcases List.mem_append.mp jb with i|i
        · have r := before_last (xs:=zs.dropLast) (d:=zs.getLast ne) (l:=l)
            (by rw [List.dropLast_append_getLast ne]; exact h) b i
          exact r.le
        exact (List.mem_singleton.mp i).le
      have last' : zs.getLast? = some b := by rw [List.getLast?_eq_some_getLast ne,last]
      have low : zs[0]'(by omega) < a := lt_of_not_ge fun ge =>
        u _ ge _ (pivot_triple h n last')
      have small := Stopped.below s h n ⟨_,List.getElem_mem _,low⟩
      have hd : zs.dropLast.head? = some (zs[0]'(by omega)) := by
        rw [List.head?_eq_getElem?,List.getElem?_dropLast,if_pos (by omega),
          List.getElem?_eq_getElem (by omega)]
      have eq : zs.dropLast.map f = zs.dropLast :=
        (List.map_congr_left (g:=id) (fun x j => fix _ (mem _
          (List.mem_of_mem_dropLast j)) (small _ j))).trans (List.map_id _)
      have h' : Fact (zs.dropLast ++ [b]) l := by
        rw [← last,List.dropLast_append_getLast ne]; exact h
      rw [← List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton,last,at_b]
      exact (t.interval ab.le le_rfl (safe_of_stop low.le (s _ low)) hd small).mp h'
    have away (x) (i : x ∈ zs) : x ≠ b := fun e => jb (e ▸ i)
    rw [List.map_congr_left (g:=g) (fun x i => if_neg (away x i))]
    exact k.2.2 _ _ (fun x i => Finset.mem_erase.mpr ⟨away _ i,mem _ i⟩) h
  intro x hx
  rcases (v _ hx).lt_or_eq with xb|rfl
  · exact (below _ hx xb).trans (ab.trans e.1)
  exact at_b.trans_lt (ab.trans e.1)

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

noncomputable def stepUp (reg : Reg Ω) (x : Ω) : Ω :=
  wellFounded_lt.min {y | x < y} (reg_nomax reg x)

theorem cov_step (x : Ω) : x ⋖ stepUp reg x :=
  ⟨wellFounded_lt.min_mem _ _,fun _ i => wellFounded_lt.not_lt_min _ i⟩

noncomputable def run (reg : Reg Ω) (a : Ω) (n : ℕ) := (stepUp reg)^[n] a

theorem run_cov (a : Ω) (n : ℕ) : run reg a n ⋖ run reg a (n+1) := by
  unfold run
  rw [Function.iterate_succ_apply']
  exact cov_step reg _

theorem run_strict (a : Ω) : StrictMono (run reg a) :=
  strictMono_nat_of_lt_succ fun n => (run_cov reg a n).1

theorem run_ge (a : Ω) (n : ℕ) : a ≤ run reg a n :=
  (run_strict reg a).monotone (Nat.zero_le n)

theorem run_limit {x : Ω} (ax : a < x) (v : x ≤ run reg a n) : ∃ y, y ⋖ x := by
  induction n with
  | zero => exact (ax.not_ge v).elim
  | succ n ih =>
    rcases v.lt_or_eq with lt|e
    · exact ih (le_of_not_gt (fun k => (run_cov reg a n).2 k lt))
    exact ⟨_,e.symm ▸ run_cov reg a n⟩

def Mark (reg : Reg Ω) (a : Ω) (n : ℕ) :=
  Fact [a,run reg a n,run reg a (n+1)] 1

theorem mark_pair (s : Stopped a) (n : ℕ) (k : Reach a (run reg a (n+2))) :
    Mark reg a (n+1) ∨ Mark reg a (n+2) := by
  by_cases v : Mark reg a (n+1)
  · exact .inl v
  refine .inr (triple_at_next s ((run_ge reg a (n+1)).trans_lt
    (run_cov reg a (n+1)).1) (run_cov reg a (n+2)) k ?_)
  intro x ax y h
  rcases ax.lt_or_eq with w|rfl
  · obtain ⟨p,q⟩ := run_limit reg w
      ((triple_shape h).1.trans (triple_shape h).2).le
    exact no_triple_succ q _ _ h
  have q := (sparse_of_stopped s).triple_covBy h
  have e : y = run reg a (n+1) := by
    rcases lt_trichotomy y (run reg a (n+1)) with u|u|u
    · exact (q.2 u (run_cov reg a (n+1)).1).elim
    · exact u
    exact ((run_cov reg a (n+1)).2 u q.1).elim
  rw [e] at h; exact v h

theorem exists_mark (s : Stopped a) (n : ℕ) (k : Reach a (run reg a (n+2))) :
    ∃ i, n+1 ≤ i ∧ i ≤ n+2 ∧ Mark reg a i := by
  rcases mark_pair reg s n k with u|u
  · exact ⟨_,le_rfl,by omega,u⟩
  exact ⟨_,by omega,le_rfl,u⟩

theorem run_le_of_map (h : ∀ i < n, f (run reg a i) < f (run reg a (i+1)))
    (s : r ≤ f a) : run reg r n ≤ f (run reg a n) := by
  induction n with
  | zero => exact s
  | succ n ih =>
    have w := (ih fun i v => h _ (Nat.lt_succ_of_lt v)).trans_lt (h n (by omega))
    exact le_of_not_gt fun k => (run_cov reg r n).2 w k

theorem mark_at_D (n : ℕ) :
    ∃ i, n+1 ≤ i ∧ i ≤ n+2 ∧ Mark reg D i :=
  exists_mark reg ((least_blocks reg).stopped reg) n
    ⟨run_ge reg D _,Local.of_covers (leastPosCoreI_posCoreI reg)⟩

/-- One reached interval suffices for a whole successor string.
The positive terminal requirements hold at every member of the interval. -/
theorem long_root (low : ∀ x ∈ F, x < D) (v : b < D) (n : ℕ) :
    ∃ r, b < r ∧ Stopped r ∧ Reach r (run reg r n) ∧ run reg r n < D ∧
      ∀ z, r ≤ z → z ≤ run reg r n → ∀ xs l,
        TerminalType F D xs l → TerminalType F z xs l := by
  classical
  obtain ⟨m,w,bm,scr⟩ := ((least_blocks reg).stopped reg).screen v low
  obtain ⟨t,td,mt,st⟩ := exists_stopped_between reg w
  obtain ⟨j,nj,_,mark⟩ := mark_at_D reg n
  let H := insert t (F ∪ (Finset.range (j+2)).image (run reg D))
  have sub : F ⊆ H := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have mem (i) (u : i ≤ j+1) : run reg D i ∈ H :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
  have hd : D ∈ H := mem 0 (by omega)
  obtain ⟨f,k,h⟩ := leastPosCoreI_posCoreI reg H
  have ht : t ∈ H := Finset.mem_insert_self _ _
  have up : t < f D := (k.2.1 _ ht td).symm.trans_lt (k.1 _ ht _ hd td)
  have a := k.2.2 [D,run reg D j,run reg D (j+1)] 1 (by
    simp [hd,mem j (by omega),mem (j+1) le_rfl]) mark
  have tr : Reach (f D) (f (run reg D j)) := triple a
  let r := reachRoot reg (f D)
  have rD : Reach r (f D) := reach_reachRoot reg _
  have rt : t ≤ r := le_of_not_gt fun e => st _ e (rD.trim e.le up.le)
  have rm := mt.trans_le rt
  have l : run reg r n ≤ f (run reg D j) := by
    refine ((run_strict reg r).monotone (show n ≤ j by omega)).trans
      (run_le_of_map reg ?_ rD.1)
    intro i e
    exact k.1 _ (mem i (by omega)) _ (mem (i+1) (by omega)) (run_cov reg D i).1
  have hr := (rD.trans tr).trim (run_ge reg r _) l
  refine ⟨r,bm.trans_lt rm,stopped_reachRoot reg _,hr,
    l.trans_lt (h _ (mem j (by omega))),?_⟩
  intro z rz zn xs l u
  rw [scr.interval rm (hr.trim rz zn),← scr.interval rm rD]
  exact ⟨u.1,positive_type low k sub hd _ _ u.1 u.2⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.triple_at_next
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.mark_pair
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.mark_at_D
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.long_root

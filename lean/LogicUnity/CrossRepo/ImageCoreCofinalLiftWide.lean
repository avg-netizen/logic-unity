import LogicUnity.CrossRepo.ImageCoreCofinalLiftTagged

/-!
# A triple with room above the pivot in every regular well-order

At a positive core b with no triple ending there entirely above D,
every earlier positive core pins b. At b's successor the only triples
above D ending there have pivot b and their heads are positive cores.
We can therefore copy through that successor using a smaller core a
that retains the positive-core predicate. If both cores have no high
triple ending there, this gives a triple sending b to a with two steps
of room up to the roof. Otherwise a triple already ends at a limit.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreLiftAndInvariance

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G H : Finset Ω} {f g h : Ω → Ω}

theorem core_of_reach (u : Reach a b) (k : PosCoreI b) : PosCoreI a := by
  intro F
  obtain ⟨f,t,w⟩ := k F
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  have lim (x) (i : x ∈ F.image f) : x < b := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact w _ j
  obtain ⟨g,v,z⟩ := u.2 _ lim
  exact ⟨g ∘ f,posCopy_comp u.1 t sub v,fun _ i => z _ (sub _ i)⟩

theorem row_of_adjacent (v : Fact zs l) (n : l+2 ≤ zs.length)
    (t : zs.getLast? = some c) (e : zs[l]'(by omega) ⋖ c) : zs.length = l+2 := by
  have ne : zs ≠ [] := by intro h; simp [h] at n
  rw [List.getLast?_eq_some_getLast ne,List.getLast_eq_getElem ne,Option.some.injEq] at t
  have pw := (fact_shape v).1
  by_contra k
  exact e.2 (List.pairwise_iff_getElem.mp pw l (l+1) (by omega) (by omega) (by omega))
    ((List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)).trans_eq t)

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

def Bare (c : Ω) := ∀ x, D ≤ x → ∀ y, ¬ Fact [x,y,c] 1

/-- Extending a positive map when the new high rows each have one pin.
Rows starting below D use the ordinary terminal invariance. -/
theorem pos_append (da : D ≤ a) (db : D ≤ b)
    (t : PosCopy a (F.filter (· < b)) f)
    (fix : ∀ x ∈ F, x < a → f x = x)
    (mono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (high : ∀ x ∈ F, b ≤ x → D ≤ f x)
    (extra : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, D ≤ x → b ≤ z → Fact [x,y,z] 1 →
      y ⋖ z ∧ Fact [f x,f y,f z] 1) : PosCopy a F f := by
  refine ⟨mono,fix,?_⟩
  intro zs l onF v
  rcases lt_or_ge zs.length (l+2) with n|n
  · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
      ((shape_map_iff_of_strictMonoOn mono onF).mp (fact_shape v))
  have ne : zs ≠ [] := by intro e; simp [e] at n
  have last := List.getLast?_eq_some_getLast ne
  have low := before_last (xs:=zs.dropLast) (d:=zs.getLast ne) (l:=l)
    (by rw [List.dropLast_append_getLast ne]; exact v)
  rcases lt_or_ge (zs.getLast ne) b with u|u
  · apply t.2.2 _ _ _ v
    intro x i
    refine Finset.mem_filter.mpr ⟨onF _ i,?_⟩
    rw [← List.dropLast_append_getLast ne] at i
    rcases List.mem_append.mp i with j|j
    exacts [(low _ j).trans u,(List.mem_singleton.mp j).trans_lt u]
  have top := high _ (onF _ (List.getLast_mem ne)) u
  rcases lt_or_ge (zs[0]'(by omega)) D with m|m
  · have small := Stopped.below ((least_blocks reg).stopped reg) v n
      ⟨_,List.getElem_mem _,m⟩
    have eq : zs.dropLast.map f = zs.dropLast :=
      (List.map_congr_left (g:=id) (fun x i => fix _ (onF _ (List.mem_of_mem_dropLast i))
        ((small _ i).trans_le da))).trans (List.map_id _)
    rw [← List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton]
    exact (least_terminal reg top small).mpr
      ((least_terminal reg (db.trans u) small).mp (by rwa [List.dropLast_append_getLast ne]))
  obtain ⟨e,k⟩ := extra _ (onF _ (List.getElem_mem _)) _ (onF _ (List.getElem_mem _)) _
    (onF _ (List.getLast_mem ne)) m u (pivot_triple v n last)
  have len := row_of_adjacent v n last e
  have eq : (zs.map f).getLast? = some (f (zs.getLast ne)) := by
    rw [List.getLast?_map,last]; rfl
  apply (one_pin_iff ((shape_map_iff_of_strictMonoOn mono onF).mp (fact_shape v))
    (by simpa using len) eq).mpr
  rw [List.getElem_map,List.getElem_map]
  exact k

theorem core_pin_of_bare (ka : PosCoreI a) (ab : a < b) (k : Bare reg b) : Pin a b := by
  have da := leastPosCoreI_le reg ka
  have next := cov_step reg b
  refine ⟨_,(triple_iff ab next.1).mpr ?_⟩
  intro F _ u
  let H := F.filter (· < b)
  obtain ⟨f,t,m⟩ := ka H
  let g (x) := if x < b then f x else a
  have le (x) (i : x ∈ F) : x ≤ b := le_of_not_gt fun v => next.2 v (u _ i)
  have hi (x) (i : x ∈ F) (v : b ≤ x) : x = b := (le _ i).antisymm v
  have lo (x) (i : x ∈ F) (v : x < b) : x ∈ H := Finset.mem_filter.mpr ⟨i,v⟩
  have low (x) (i : x ∈ F) (v : x < b) : g x < a := (if_pos v).trans_lt (m _ (lo _ i v))
  have mono (x) (i : x ∈ F) (y) (j : y ∈ F) (v : x < y) : g x < g y := by
    have xb := v.trans_le (le _ j)
    rcases (le _ j).lt_or_eq with yb|yb
    · simp only [g,if_pos xb,if_pos yb]
      exact t.1 _ (lo _ i xb) _ (lo _ j yb) v
    rw [yb,show g b = a from if_neg (lt_irrefl _)]
    exact low _ i xb
  have fix (x) (i : x ∈ F) (v : x < a) : g x = x :=
    (if_pos (v.trans ab)).trans (t.2.1 _ (lo _ i (v.trans ab)) v)
  have ge (x) (_ : x ∈ F) (v : b ≤ x) : D ≤ g x := da.trans_eq (if_neg v.not_gt).symm
  refine ⟨g,pos_append reg da (da.trans ab.le)
    (pos_congr t (fun _ i => if_pos (Finset.mem_filter.mp i).2)) fix mono ge ?_,
    if_neg (lt_irrefl _),?_⟩
  · intro x _ y _ z i h v a
    rw [hi _ i v] at a
    exact (k _ h _ a).elim
  intro x i
  rcases lt_or_ge x b with e|e
  · exact (low _ i e).trans (ab.trans next.1)
  exact (if_neg e.not_gt).trans_lt (ab.trans next.1)

theorem bare_succ (k : Bare reg b) (e : PosCoreI b) (t : b ⋖ c)
    (v : D ≤ x) (h : Fact [x,y,c] 1) : y = b ∧ PosCoreI x := by
  obtain ⟨xy,yc⟩ := triple_shape h
  have yb : y ≤ b := le_of_not_gt fun g => t.2 g yc
  have eq := yb.eq_of_not_lt fun g => k _ v _ ((fact_triple_tail_iff_of_posCoreI e xy g t.1.le).mp h)
  rw [eq] at h
  exact ⟨eq,core_of_reach (triple h) e⟩

open Classical in
noncomputable def coreTag (x : Ω) := decide (PosCoreI x)

theorem coreTag_of_eq (e : coreTag x = coreTag y) (k : PosCoreI y) : PosCoreI x := by
  classical
  exact (decide_eq_decide.mp e).mpr k

theorem wide_at_pair (ca : PosCoreI a) (tag : Tagged coreTag a) (ab : a < b)
    (cb : PosCoreI b) (small : (Set.Iio b).Countable)
    (v : Bare reg a) (w : Bare reg b) (j : a ⋖ p) (t : b ⋖ q) (e : q ⋖ r) :
    Fact [a,b,r] 1 := by
  have da := leastPosCoreI_le reg ca
  have db := da.trans ab.le
  have pb : p ≤ b := le_of_not_gt fun l => j.2 ab l
  refine (triple_iff ab (t.1.trans e.1)).mpr ?_
  intro F _ low
  let H := F.filter (· < b)
  have sub (x) (i : x ∈ F) (l : x < b) : x ∈ H := Finset.mem_filter.mpr ⟨i,l⟩
  have count : Small H := fun _ i => small.mono
    (fun _ h => h.trans (Finset.mem_filter.mp i).2)
  obtain ⟨f,k,m,u⟩ := tag H count
  let g (x) := if x < b then f x else if x = b then a else p
  have gb : g b = a := by simp [g]
  have gq : g q = p := by simp [g,t.1.ne',t.1.not_gt]
  have left (x) (h : x < b) : g x = f x := if_pos h
  have lim (x) (i : x ∈ F) : x ≤ q := le_of_not_gt fun l => e.2 l (low _ i)
  have high (x) (i : x ∈ F) (l : b ≤ x) : x = b ∨ x = q := by
    rcases l.eq_or_lt with z|z
    · exact .inl z.symm
    exact .inr ((lim _ i).eq_of_not_lt fun y => t.2 z y)
  have fix (x) (i : x ∈ F) (h : x < a) : g x = x :=
    (left _ (h.trans ab)).trans (k.2.1 _ (sub _ i (h.trans ab)) h)
  have ge (x) (i : x ∈ F) (l : b ≤ x) : a ≤ g x := by
    rcases high _ i l with h|h
    · rw [h,gb]
    rw [h,gq]; exact j.1.le
  have mono (x) (i : x ∈ F) (y) (o : y ∈ F) (xy : x < y) : g x < g y := by
    rcases lt_or_ge y b with yb|yb
    · rw [left _ (xy.trans yb),left _ yb]
      exact k.1 _ (sub _ i (xy.trans yb)) _ (sub _ o yb) xy
    rcases lt_or_ge x b with xb|xb
    · rw [left _ xb]; exact (m _ (sub _ i xb)).trans_le (ge _ o yb)
    have xq := xy.trans_le (lim _ o)
    have xb' := (high x i xb).resolve_right xq.ne
    have yq := (high y o yb).resolve_left (xb'.symm.trans_lt xy).ne'
    rw [xb',yq,gb,gq]
    exact j.1
  refine ⟨g,pos_append reg da db (pos_congr (posCopy_of_copy k)
    (fun _ i => left _ (Finset.mem_filter.mp i).2)) fix mono
      (fun _ i l => da.trans (ge _ i l)) ?_,gb,?_⟩
  · intro x i y _ z o dx bz h
    rcases high _ o bz with z'|z'
    · rw [z'] at h
      exact (w _ dx _ h).elim
    rw [z'] at h ⊢
    obtain ⟨yb,cx⟩ := bare_succ reg w cb t dx h
    rw [yb] at h ⊢
    have ix := sub _ i (triple_shape h).1
    rw [left _ (triple_shape h).1,gb,gq]
    exact ⟨t,(core_pin_of_bare reg (coreTag_of_eq (u _ ix) cx) (m _ ix) v).at_succ j⟩
  intro x i
  have pr := pb.trans_lt (t.1.trans e.1)
  rcases lt_or_ge x b with l|l
  · rw [left _ l]; exact (m _ (sub _ i l)).trans (j.1.trans pr)
  rcases high _ i l with z|z
  · rw [z,gb]; exact j.1.trans pr
  rw [z,gq]; exact pr

/-- For all countable positive core points, either one already
carries a triple ending there above D, or every ordered pair with
a tagged first core has a triple ending two steps above the second. -/
theorem wide_alternative :
    (∃ a b c, D ≤ a ∧ PosCoreI c ∧ (Set.Iio c).Countable ∧ Fact [a,b,c] 1 ∧
      ∀ z, c ≤ z → Fact [a,b,z] 1) ∨
    (∀ a b : Ω, PosCoreI a → Tagged coreTag a → a < b → PosCoreI b →
      (Set.Iio b).Countable → Fact [a,b,run reg b 2] 1) := by
  by_cases all : ∀ c : Ω, PosCoreI c → (Set.Iio c).Countable → Bare reg c
  · right
    intro a b ca tag ab cb u
    exact wide_at_pair reg ca tag ab cb u
      (all a ca (u.mono (fun _ h => h.trans ab))) (all b cb u)
      (cov_step reg a) (run_cov reg b 0) (run_cov reg b 1)
  left
  unfold Bare at all
  push Not at all
  obtain ⟨c,k,t,a,u,b,h⟩ := all
  exact ⟨a,b,c,u,k,t,h,fun z e => lift_fact (xs:=[a,b])
    ⟨e,Local.of_covers k⟩ h⟩

/-- No regular well-order can have only adjacent triple roofs above D. -/
theorem wide_high :
    ∃ a b c, D ≤ a ∧ (Set.Iio c).Countable ∧ Fact [a,b,c] 1 ∧ ¬ b ⋖ c := by
  rcases wide_alternative reg with ⟨a,b,c,v,k,t,h,_⟩|all
  · exact ⟨a,b,c,v,t,h,posCoreI_not_covBy reg k⟩
  obtain ⟨a,da,sa,ka,tag⟩ := exists_tagged_core reg coreTag (Iio_leastPosCoreI_countable reg)
  obtain ⟨b,ab,kb,sb⟩ := exists_core_above reg sa
  have cnt (x y : Ω) (s : (Set.Iio x).Countable) (e : x ⋖ y) : (Set.Iio y).Countable :=
    (s.union (Set.countable_singleton x)).mono fun z l =>
      (show z ≤ x from le_of_not_gt fun u => e.2 u l).lt_or_eq
  exact ⟨a,b,run reg b 2,da.le,cnt _ _ (cnt _ _ sb (run_cov reg b 0)) (run_cov reg b 1),
    all _ _ (posCoreI_of_coreI ka) tag ab (posCoreI_of_coreI kb) sb,
    fun e => e.2 (run_cov reg b 0).1 (run_cov reg b 1).1⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.core_pin_of_bare
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.bare_succ
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.wide_at_pair
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.wide_alternative
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.wide_high

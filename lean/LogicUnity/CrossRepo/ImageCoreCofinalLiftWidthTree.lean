import LogicUnity.CrossRepo.ImageCoreCofinalLiftSections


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
# A hierarchy of closed trees of finite-width pins

Width n from b to c lets us positively lift the entire interval through
the first n+1 successors of b to the corresponding interval at c. Thus
every width n+1 predecessor of c below b is a width n+1 predecessor
of b. In particular each width forms a tree, and the predecessors
at every fixed width are closed.
-/

variable {reg : Reg Ω}

structure Translate (reg : Reg Ω) (b c : Ω) (f : Ω → Ω) : Prop where
  lt : b < c
  fix : ∀ x < b, f x = x
  move : ∀ i, f (run reg b i) = run reg c i

theorem translate_exists (reg : Reg Ω) (u : b < c) : ∃ f, Translate reg b c f := by
  let idx := Function.invFun (run reg b)
  let f (x) := if x < b then x else run reg c (idx x)
  refine ⟨f,u,fun _ i => if_pos i,?_⟩
  intro i
  have j : idx (run reg b i) = i :=
    Function.leftInverse_invFun (run_strict reg b).injective _
  simp [f,(run_ge reg b i).not_gt,j]

theorem run_member (low : b ≤ x) (high : x ≤ run reg b n) :
    ∃ i ≤ n, run reg b i = x := by
  rcases low.eq_or_lt with e|e
  · exact ⟨0,by omega,e⟩
  obtain ⟨i,m,t⟩ := run_index e high
  exact ⟨i+1,Nat.succ_le_of_lt m,t⟩

theorem Translate.strict (t : Translate reg b c f) (l : x < y) (e : y ≤ run reg b n) :
    f x < f y := by
  rcases lt_or_ge y b with q|q
  · rw [t.fix _ q,t.fix _ (l.trans q)]; exact l
  obtain ⟨j,m,rfl⟩ := run_member q e
  rw [t.move]
  rcases lt_or_ge x b with r|r
  · rw [t.fix _ r]; exact (r.trans t.lt).trans_le (run_ge reg _ _)
  obtain ⟨i,_,rfl⟩ := run_member r (l.le.trans e)
  rw [t.move]
  exact run_strict reg c ((run_strict reg b).lt_iff_lt.mp l)

theorem Translate.upper (t : Translate reg b c f) (e : x ≤ run reg b n) :
    f x ≤ run reg c n := by
  rcases e.lt_or_eq with l|l
  · exact ((t.strict l le_rfl).trans_eq (t.move n)).le
  rw [l,t.move]

theorem Translate.rise (t : Translate reg b c f) (h : Pin b c) :
    Rise b c (run reg b 1) (run reg c 1) f :=
  ⟨h,run_cov reg b 0,run_cov reg c 0,t.fix,t.move 0,t.move 1⟩

theorem Width.pull (w : Width reg n b c) (t : Translate reg b c f)
    (low : ∀ x ∈ F, x < run reg c (n+1)) :
    ∃ g, PosCopy b F g ∧ (∀ x ∈ F, g x < run reg b (n+1)) ∧
      ∀ x < run reg b (n+1), f x ∈ F → g (f x) = x := by
  obtain ⟨g,s,k,m⟩ := w.test (F:=F)
    (fun _ i => le_of_not_gt fun l => (run_cov reg _ _).2 l (low _ i))
  refine ⟨g,s,fun _ i => (m _ i).trans_lt (run_cov reg _ _).1,?_⟩
  intro x u i
  rcases lt_or_ge x b with e|e
  · exact (s.2.1 _ i ((t.fix _ e).trans_lt e)).trans (t.fix _ e)
  obtain ⟨j,l,rfl⟩ := run_member e (le_of_not_gt fun r => (run_cov reg b n).2 r u)
  rw [t.move,k _ l]

theorem Width.section (w : Width reg n b c) (t : Translate reg b c f) :
    Section b (run reg b (n+1)) (run reg c (n+1)) f := by
  induction n with
  | zero =>
    have r := t.rise w.pin
    refine ⟨run_ge reg _ _,fun u l => t.strict u l,t.fix,t.move _,fun u h => r.preserves u h,
      fun _ l => w.pull t l,fun _ h _ => w.blank h le_rfl,?_⟩
    intro zs l h last s
    have len := s.1
    have pos := s.2
    exact lt_of_not_ge fun j => (run_cov reg b 0).2
      (j.trans_lt (List.pairwise_iff_getElem.mp (fact_shape h).1 l (l+1)
        (by omega) (by omega) (by omega))) (by
        have ne : zs ≠ [] := by intro e; simp [e] at last
        rw [List.getLast?_eq_some_getLast ne] at last
        rw [← Option.some.inj last,List.getLast_eq_getElem ne]
        exact List.pairwise_iff_getElem.mp (fact_shape h).1 _ _ _ _ (by omega))
  | succ n ih =>
    have prev := ih (w.mono (Nat.le_succ _))
    refine ⟨run_ge reg _ _,fun u l => t.strict u l,t.fix,t.move _,?_,
      fun _ l => w.pull t l,fun _ h _ => w.blank h le_rfl,?_⟩
    · intro zs l u h
      have small (x) (i : x ∈ zs.toFinset) : x ≤ run reg b (n+1) :=
        le_of_not_gt fun r => (run_cov reg b (n+1)).2 r (u _ (List.mem_toFinset.mp i))
      exact (prev.copy small).2.2 _ _ (fun _ j => List.mem_toFinset.mpr j) h
    intro zs l h last s
    have len := s.1
    have pos := s.2
    have lt : zs[0]'(by omega) < b := lt_of_not_ge fun l =>
      w.blank l le_rfl (pivot_triple h (by omega) last)
    exact finite_completion_low h s last le_rfl lt w.pin.no_prev

theorem Width.rise (w : Width reg n b c) (t : Translate reg b c f)
    (low : ∀ x ∈ F, x ≤ run reg b (n+1)) : PosCopy b F f :=
  (w.section t).copy low

theorem Width.tree_step (w : Width reg (n+1) a c) (k : Width reg n b c) (u : a < b) :
    Width reg (n+1) a b := by
  obtain ⟨f,t⟩ := translate_exists reg k.lt
  have e := run_cov reg b (n+1)
  refine ⟨_,e.1,(triple_iff u ((run_ge reg _ _).trans_lt e.1)).mpr ?_⟩
  intro F _ low
  have lim (x) (i : x ∈ F) := le_of_not_gt fun r => e.2 r (low _ i)
  have bound (x) (i : x ∈ F.image f) : x ≤ run reg c (n+1) := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact t.upper (lim _ j)
  obtain ⟨g,s,q,v⟩ := w.test bound
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  exact ⟨g ∘ f,posCopy_comp u.le (k.rise t lim) sub s,
    (congrArg g (show f b = c from t.move 0)).trans (q 0 (by omega)),
    fun _ i => ((v _ (sub _ i)).trans (run_mono reg u.le _)).trans_lt e.1⟩

theorem Width.tree (w : Width reg n a c) (k : Width reg n b c) (u : a < b) :
    Width reg n a b := by
  cases n with
  | zero => exact (pin_iff_width reg).mp (w.pin.tree k.pin u)
  | succ n => exact w.tree_step (k.mono (Nat.le_succ _)) u

theorem width_closed (u : a < b) (v : Accum a (fun r => Width reg n r b)) :
    Width reg n a b := by
  induction n with
  | zero =>
    apply (pin_iff_width reg).mp
    apply pin_closed u
    intro F low
    obtain ⟨r,l,m,t⟩ := v _ low
    exact ⟨r,l,m,t.pin⟩
  | succ n ih =>
    have w : Width reg n a b := by
      apply ih
      intro F low
      obtain ⟨r,l,m,t⟩ := v _ low
      exact ⟨r,l,m,t.mono (Nat.le_succ _)⟩
    have e := run_cov reg b (n+1)
    refine ⟨_,e.1,(triple_iff u ((run_ge reg _ _).trans_lt e.1)).mpr ?_⟩
    intro F _ low
    obtain ⟨r,l,m,t⟩ := v (F.filter (· < a)) (fun _ i => (Finset.mem_filter.mp i).2)
    obtain ⟨f,k,p,s⟩ := t.test (F:=F) (fun _ i => le_of_not_gt fun j => e.2 j (low _ i))
    obtain ⟨g,z⟩ := translate_exists reg l
    have bound (x) (i : x ∈ F.image f) : x ≤ run reg r (n+1) := by
      obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
      exact s _ j
    have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
    have q := posCopy_comp le_rfl k sub ((t.tree_step w l).mono (Nat.le_succ _) |>.rise z bound)
    exact ⟨g ∘ f,⟨q.1,fun _ i j => q.2.1 _ i (m _ (Finset.mem_filter.mpr ⟨i,j⟩)),q.2.2⟩,
      (congrArg g (show f b = r from p 0 (by omega))).trans (z.move 0),
      fun _ i => ((z.upper (s _ i)).trans (run_mono reg u.le _)).trans_lt e.1⟩

theorem Width.lower_iff (k : Width reg n b c) (u : a < b) :
    Width reg n a b ↔ Width reg n a c :=
  ⟨fun w => w.trans k,fun w => w.tree k u⟩

theorem Width.lower_step (k : Width reg n b c) (u : a < b)
    (w : Width reg (n+1) a c) : Width reg (n+1) a b ∧ Width reg n a c :=
  ⟨w.tree_step k u,w.mono (Nat.le_succ _)⟩

/-- Each positive lift has a retraction on the same finite test
through n. Thus both signs are unchanged on this smaller segment. -/
theorem Width.copy (w : Width reg n b c) (t : Translate reg b c f)
    (low : ∀ x ∈ F, x ≤ run reg b n) : Copy b F f := by
  have p := w.rise t (F:=F) (fun _ i => (low _ i).trans (run_cov reg _ _).1.le)
  have bound (x) (i : x ∈ F.image f) : x < run reg c (n+1) := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact (t.upper (low _ j)).trans_lt (run_cov reg _ _).1
  obtain ⟨g,k,_,u⟩ := w.pull t bound
  refine ⟨p.1,p.2.1,fun zs l sub => ⟨p.2.2 zs l sub,?_⟩⟩
  intro h
  have i (x) (j : x ∈ zs.map f) : x ∈ F.image f := by
    obtain ⟨y,e,rfl⟩ := List.mem_map.mp j
    exact Finset.mem_image_of_mem _ (sub _ e)
  have q := k.2.2 _ _ i h
  have e : (zs.map f).map g = zs := by
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) (fun x j =>
      u x ((low _ (sub x j)).trans_lt (run_cov reg _ _).1)
        (Finset.mem_image_of_mem _ (sub x j)))).trans (List.map_id _)
  rwa [e] at q

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.rise
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.tree_step
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.tree
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.width_closed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.copy

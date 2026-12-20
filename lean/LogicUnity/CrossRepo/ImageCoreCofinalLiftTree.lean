import LogicUnity.CrossRepo.ImageCoreCofinalLiftJoint

/-!
# Ancestors of a common pivot form a chain

Every fact ending at b lifts to any c reached by b. This holds even
for suitable facts, since all answers in the original completion are
already strictly below b. Thus b itself may be moved to c in any
positive diagram through b. If a pins c from below b, it also pins b.
In particular the pins into any point are linearly ordered by pinning.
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

theorem lift_fact (t : Reach b c) (k : Fact (xs ++ [b]) l) : Fact (xs ++ [c]) l := by
  let G : Set (List Ω × ℕ) := {w | ∃ z : List Ω, w.1 = z ++ [c] ∧ Fact (z ++ [b]) w.2}
  suffices r : G ≤ Φ (BelowR Fact c) c G from
    coinduct c G r (xs ++ [c],l) ⟨xs,rfl,k⟩
  rintro ⟨_,m⟩ ⟨z,rfl,g⟩
  obtain ⟨w,u⟩ := fact_unfold (c:=b) (by simp) g
  refine ⟨by simp,Local.basic w (before_last g) t.1 le_rfl t.2 (.of_le t.1),?_⟩
  intro s us j
  have n : z.length = 2*m := by simpa using s.1
  have sm : Suitable (z ++ [b]) m := ⟨by simp [n],s.2⟩
  obtain ⟨ys,y,v⟩ := u sm us (req_change n (by have := s.2; omega) (before_last g) j)
  rw [final_eq n] at v
  exact ⟨ys,answer_smaller n y (fun _ i => (before_last v _ i).trans_le t.1),
    _,final_eq n,v⟩

/-- Positive endpoint transport fixes the entire strict initial segment. -/
theorem raise_top (k : Reach b c) (u : ∀ x ∈ F, x ≤ b) :
    ∃ f, PosCopy b F f ∧ f b = c ∧ ∀ x ∈ F, f x ≤ c := by
  let f (x) := if x = b then c else x
  have fb : f b = c := if_pos rfl
  have fix (x) (i : x < b) : f x = x := if_neg i.ne
  have mono (x) (i : x ∈ F) (y) (j : y ∈ F) (l : x < y) : f x < f y := by
    rw [fix _ (l.trans_le (u _ j))]
    rcases (u _ j).lt_or_eq with m|m
    · rw [fix _ m]; exact l
    rw [m,fb]; exact (l.trans_eq m).trans_le k.1
  refine ⟨f,⟨mono,fun x _ e => fix _ e,?_⟩,fb,?_⟩
  · intro zs l v t
    have ne : zs ≠ [] := by
      intro e
      have := (fact_shape t).2.2
      simp [e] at this
    have w : Fact (zs.dropLast ++ [zs.getLast ne]) l := by
      rwa [List.dropLast_append_getLast ne]
    have z := u _ (v _ (List.getLast_mem ne))
    have e : zs.dropLast.map f = zs.dropLast :=
      (List.map_congr_left (g:=id) (fun x i => fix x ((before_last w x i).trans_le z))).trans
        (List.map_id _)
    rw [← List.dropLast_append_getLast ne,List.map_append,e,List.map_singleton]
    rcases z.lt_or_eq with m|m
    · rwa [fix _ m]
    rw [m,fb]
    exact lift_fact k (by rwa [m] at w)
  intro x i
  rcases (u _ i).lt_or_eq with m|m
  · rw [fix _ m]; exact m.le.trans k.1
  rw [m,fb]

theorem Pin.ancestor (p : Pin a c) (u : a < b) (t : Reach b c) : Pin a b := by
  rcases t.1.eq_or_lt with m|m
  · rwa [m]
  obtain ⟨z,j,_⟩ := first_successor m
  refine ⟨z,(triple_iff u j.1).mpr ?_⟩
  intro F _ low
  have lim (x) (i : x ∈ F) : x ≤ b := le_of_not_gt fun e => j.2 e (low _ i)
  obtain ⟨f,k,fb,l⟩ := raise_top t lim
  have bound (x) (i : x ∈ F.image f) : x ≤ c := by
    obtain ⟨y,v,rfl⟩ := Finset.mem_image.mp i
    exact l _ v
  obtain ⟨g,h,gc,r⟩ := p.test bound
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  exact ⟨g ∘ f,posCopy_comp u.le k sub h,by simp [fb,gc],
    fun _ i => (r _ (sub _ i)).trans_lt (u.trans j.1)⟩

theorem Pin.tree (h : Pin a c) (k : Pin b c) (u : a < b) : Pin a b :=
  h.ancestor u k.reach

theorem Pin.same_below (h : Pin b c) (u : a < b) : Pin a b ↔ Pin a c :=
  ⟨fun v => v.trans h,fun v => v.tree h u⟩

theorem Pin.interlace (h : Pin a c) (k : Pin b d)
    (ab : a < b) (bc : b ≤ c) (cd : c ≤ d) : Pin a b ∧ Pin a d := by
  have v := h.ancestor ab (k.reach.trim bc cd)
  exact ⟨v,v.trans k⟩

theorem Pin.first_unique (h : Pin a c) (k : Pin b c) (u : First a) (v : First b) : a = b :=
  le_antisymm (le_of_not_gt fun t => u _ (k.tree h t)) (le_of_not_gt fun t => v _ (h.tree k t))

theorem Pin.first_gap (v : First b) (ab : a < b) (k : Reach b c) : ¬Pin a c :=
  fun h => v _ (h.ancestor ab k)

/-- Any point with nontrivial reach has all earlier incident pins
determined by those that reach a single one of its pinned targets. -/
theorem Pin.chain_iff (h : Pin b c) (ab : a < b) :
    Pin a b ↔ ∃ d, Reach b d ∧ Pin a d :=
  ⟨fun e => ⟨_,h.reach,e.trans h⟩,fun ⟨_,k,e⟩ => e.ancestor ab k⟩

theorem Pin.sparse_iff (k : Pin b c) :
    Sparse c ↔ ∃ x < c, ∀ y, x < y → ¬Pin y c := by
  constructor
  · rintro ⟨L,lt,q⟩
    let A := insert b L
    have ne : A.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
    have ac : A.max' ne < c := (Finset.mem_insert.mp (A.max'_mem ne)).elim
      (fun u => u.trans_lt k.lt) (lt _)
    refine ⟨_,ac,fun y e h => ?_⟩
    obtain ⟨z,w⟩ := h
    exact q _ (triple_shape w).1 (fun x i =>
      (A.le_max' _ (Finset.mem_insert_of_mem i)).trans_lt e) z w
  rintro ⟨x,v,u⟩
  exact ⟨{x},by simpa,fun y _ w z h => u _ (w _ (Finset.mem_singleton_self _)) ⟨z,h⟩⟩

theorem Pin.cofinal_predecessor (h : Pin a c) (v : ¬Sparse c) (u : ∀ x ∈ F, x < c) :
    ∃ b < c, Pin a b ∧ Pin b c ∧ ∀ x ∈ F, x < b := by
  have w : ¬ (∀ b < c, (∀ x ∈ insert a F, x < b) → ∀ z, ¬Fact [b,c,z] 1) :=
    fun e => v ⟨insert a F,fun _ i => (Finset.mem_insert.mp i).elim
      (fun m => m.trans_lt h.lt) (u _),e⟩
  push Not at w
  obtain ⟨b,bc,t,z,f⟩ := w
  have p : Pin b c := ⟨z,f⟩
  exact ⟨b,bc,h.tree p (t _ (Finset.mem_insert_self _ _)),p,
    fun _ i => t _ (Finset.mem_insert_of_mem i)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.lift_fact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.raise_top
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.ancestor
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.tree
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.interlace
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.first_unique
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.cofinal_predecessor

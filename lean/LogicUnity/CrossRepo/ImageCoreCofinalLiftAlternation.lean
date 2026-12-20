import LogicUnity.CrossRepo.ImageCoreCofinalLiftTerminal

/-!
# The alternative to overlapping marks

For a stopped head d, a pin at a point c with any triple ending there
on [d,c] already forces the second mark at d. In the absence of that
mark, pins on the whole component can be read off from the absence of
a triple ending at the candidate pivot. This excludes consecutive marks
also at all heads pinned by d. At D the initial finite successor sequence
then alternates exactly, with signed copies of each finite subset in
every tail below D.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}

theorem contact_of_pin (s : Stopped d) (p : Pin d c) (u : d ≤ a)
    (v : Fact [a,b,c] 1) : Contact d := by
  intro F low
  obtain ⟨ab,bc⟩ := triple_shape v
  let G : Finset Ω := {a,b,c}
  have ha : a ∈ G := by simp [G]
  have hb : b ∈ G := by simp [G]
  have hc : c ∈ G := by simp [G]
  have hi (x) (i : x ∈ G) : d ≤ x ∧ x ≤ c := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with e|e|e <;> rw [e]
    exacts [⟨u,(ab.trans bc).le⟩,⟨u.trans ab.le,bc.le⟩,⟨p.lt.le,le_rfl⟩]
  obtain ⟨g,k,e,t,q⟩ := p.coherent low hc hi
  have j := k.2.2 [a,b,c] 1 (by simp [ha,hb,hc]) v
  simp only [List.map_cons,List.map_nil,e] at j
  refine ⟨g a,g b,j,fun _ i => t _ i _ ha,fun xs l w => ⟨?_,?_⟩⟩
  · exact q _ ha _ _ (by rw [low_type s low p.reach u (ab.trans bc).le]; exact w)
  exact q _ hb _ _ (by rw [low_type s low p.reach (u.trans ab.le) bc.le]; exact w)

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem mark_two_of_pin (s : Stopped d) (p : Pin d c) (u : d ≤ a)
    (v : Fact [a,b,c] 1) : Mark reg d 2 := by
  obtain ⟨ab,bc⟩ := triple_shape v
  have e : run reg d 1 ≤ b := le_of_not_gt fun x => (run_cov reg d 0).2 (u.trans_lt ab) x
  have j : run reg d 2 ≤ c := le_of_not_gt fun x => (run_cov reg d 1).2 (e.trans_lt bc) x
  exact mark_two_of_contact reg s (p.reach.trim (run_ge reg d _) j) (contact_of_pin s p u v)

theorem pin_iff_no_triple (s : Stopped d) (w : ¬ Mark reg d 2)
    (u : d < c) (t : Reach d c) :
    Pin d c ↔ ∀ a, d ≤ a → ∀ b, ¬ Fact [a,b,c] 1 := by
  exact ⟨fun p _ h _ v => w (mark_two_of_pin reg s p h v),
    fun k => ⟨_,triple_at_next s u (cov_step reg _) t k⟩⟩

/-- The two incoming steps are incompatible when the base has no second mark. -/
theorem no_pair_above (s : Stopped d) (w : ¬ Mark reg d 2)
    (h : a = d ∨ Pin d a) (v : Fact [a,b,c] 1) : ¬ Pin a c := by
  intro p
  rcases h with rfl|t
  · exact w (mark_two_of_pin reg s p le_rfl v)
  exact w (mark_two_of_pin reg s (t.trans p) t.lt.le v)

theorem alternating (s : Stopped d) (w : ¬ Mark reg d 2) (n : ℕ)
    (h : Reach d (run reg d (2*n+1))) :
    Mark reg d (2*n+1) ∧ ¬ Mark reg d (2*n+2) := by
  induction n with
  | zero => exact ⟨mark_one reg s h,w⟩
  | succ n ih =>
    have k := (ih (h.trim (run_ge reg d _) ((run_strict reg d).monotone (by omega)))).2
    have e : Mark reg d (2*(n+1)+1) := by
      rw [show 2*(n+1)+1 = 2*n+1+2 by omega] at *
      exact (mark_pair reg s (2*n+1) h).resolve_left k
    exact ⟨e,fun r => no_pair_above reg s w (Or.inl rfl) e ⟨_,r⟩⟩

theorem alternating_at_D (w : ¬ Mark reg D 2) (n : ℕ) :
    Mark reg D (2*n+1) ∧ ¬ Mark reg D (2*n+2) :=
  alternating reg ((least_blocks reg).stopped reg) w n
    ⟨run_ge reg D _,Local.of_covers (leastPosCoreI_posCoreI reg)⟩

theorem fan_of_single_head (s : Stopped d) (w : ¬ Mark reg d 2)
    (mem : p ∈ G) (least : ∀ x ∈ G, p ≤ x) (e : p = d ∨ Pin d p)
    (t : Sparse p)
    (head : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → x = p) :
    Fan G p := by
  refine ⟨mem,least,head,fun _ _ _ _ h _ _ u =>
    le_of_not_gt fun l => (t.triple_covBy h).2 u l,?_⟩
  exact fun _ _ _ _ _ _ h k => no_pair_above reg s w e h ⟨_,k⟩

theorem run_fan (s : Stopped d) (w : ¬ Mark reg d 2)
    (mem : d ∈ G) (v : ∀ x ∈ G, d ≤ x ∧ x ≤ run reg d n) : Fan G d := by
  refine fan_of_single_head reg s w mem (fun _ i => (v _ i).1) (.inl rfl)
    (sparse_of_stopped s) ?_
  intro x hx y _ z _ h
  rcases (v _ hx).1.eq_or_lt with e|l
  · exact e.symm
  obtain ⟨_,j⟩ := run_limit reg l (v _ hx).2
  exact (no_triple_succ j _ _ h).elim

theorem run_realize (w : ¬ Mark reg D 2)
    (lo : ∀ x ∈ F, x < D) (v : ∀ x ∈ G, D ≤ x ∧ x ≤ run reg D n) (e : b < D) :
    ∃ f, PosCopy D (F ∪ G) f ∧ Copy D G f ∧ (∀ x ∈ G, b < f x ∧ f x < D) ∧
      ∀ x ∈ G, Sparse (f x) := by
  let H := insert D G
  have t (x) (i : x ∈ H) : D ≤ x ∧ x ≤ run reg D n := by
    rcases Finset.mem_insert.mp i with k|k
    · rw [k]; exact ⟨le_rfl,run_ge reg _ _⟩
    exact v _ k
  have k := run_fan reg ((least_blocks reg).stopped reg) w (Finset.mem_insert_self D G) t
  obtain ⟨f,h,j,l,m⟩ := k.realize reg lo (fun _ i => (t _ i).1) e
  have sub : G ⊆ H := Finset.subset_insert _ _
  exact ⟨f,posCopy_mono_subset h (Finset.union_subset_union (Finset.Subset.refl F) sub),
    copy_mono_subset j sub,fun _ i => l _ (sub i),fun _ i => m _ (sub i)⟩

theorem run_signed (w : ¬ Mark reg D 2)
    (v : ∀ x ∈ G, D ≤ x ∧ x ≤ run reg D n) (e : b < D) :
    ∃ f, Copy (botI reg) G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  obtain ⟨f,_,k,l,_⟩ := run_realize reg w (F:=∅) (by simp) v e
  exact ⟨f,⟨k.1,fun x _ q => ((botI_le reg x).not_gt q).elim,k.2.2⟩,l⟩

theorem run_no_loss (w : ¬ Mark reg D 2) (v : ∀ x ∈ G, x ≤ run reg D n) :
    ¬ HighLoss D F G := by
  intro loss
  obtain ⟨f,u,k,t,_⟩ := run_realize reg w loss.1 (fun x i => ⟨loss.2.1 _ i,v x i⟩)
    ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg))
  apply (no_add_iff (posCopy_of_copy k)).mpr k
  apply loss.2.2 _ u
  intro x hx
  rcases Finset.mem_union.mp hx with i|i
  · exact (u.2.1 _ (Finset.mem_union_left _ i) (loss.1 _ i)).trans_lt (loss.1 _ i)
  exact (t _ i).2

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.mark_two_of_pin
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.pin_iff_no_triple
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.alternating_at_D
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.run_signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.run_no_loss

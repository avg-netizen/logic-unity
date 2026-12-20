import LogicUnity.CrossRepo.JointPinsCardinalAssembly
import LogicUnity.CrossRepo.ImageCoreSeeds

/-!
# Signed tests over the whole bounded lower interval

A family is thin here if a common family of at most κ points contains
almost every first-coordinate slice of every input. Such a family
may have more than κ inputs. The lower interval below seed one is
thin. The simultaneous signed test has the sharp threshold δ on thin
families, and we can adjoin the entire interval below any t < seed one
to any thin family of size less than δ.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "j" => up M
local notation "k" => kShift M
local notation "D" => Set.Iio (s 1)

variable {F G : Set (IterUlt M)}

def Thin (F : Set I) : Prop :=
  ∃ Y : Set I, #Y ≤ #Ω ∧ ∀ p ∈ F, {a | slice p a ∈ Y} ∈ M.U

theorem Thin.mono (h : Thin F) (e : G ⊆ F) : Thin G :=
  let ⟨Y,b,w⟩ := h
  ⟨Y,b,fun p m => w p (e m)⟩

theorem Thin.union (h : Thin F) (u : Thin G) : Thin (F ∪ G) := by
  obtain ⟨Y,b,v⟩ := h
  obtain ⟨Z,c,w⟩ := u
  haveI := infinite_base M
  refine ⟨Y ∪ Z,(mk_union_le _ _).trans (add_le_of_le (aleph0_le_mk Ω) b c),?_⟩
  rintro p (m|m)
  · exact Filter.mem_of_superset (v p m) fun _ t => Or.inl t
  exact Filter.mem_of_superset (w p m) fun _ t => Or.inr t

theorem thin_small (h : #F ≤ #Ω) : Thin F := by
  haveI := infinite_base M
  let e (p : F × Ω) := slice p.1.val p.2
  have b : #(F × Ω) ≤ #Ω := by
    rw [mk_prod,lift_id,lift_id]
    exact mul_le_of_le (aleph0_le_mk Ω) h le_rfl
  exact ⟨Set.range e,mk_range_le.trans b,fun p m =>
    Filter.mem_of_superset Filter.univ_mem fun a _ => ⟨(⟨p,m⟩,a),rfl⟩⟩

variable (M) in
theorem thin_lower : Thin (Set.Iio (s 1)) := by
  refine ⟨Set.range (konst M),mk_range_le,?_⟩
  intro p h
  have e : j (s 0) = s 1 := shift_seed _ _ succ_strict _
  have l : p < j (s 0) := lt_of_lt_of_eq h e.symm
  refine Filter.mem_of_superset (lt_up.mp l) ?_
  intro a ha
  obtain ⟨i,v⟩ := ImageCore.const_of_lt_seed (p:=slice p a) ha
  exact ⟨i,v.symm⟩

theorem Thin.section (h : Thin F) (b : #F < Order.cof D) :
    ∃ (Y : Ω → I) (c : Ω → Ω), F ⊆ Section (fun _ => Y) c := by
  classical
  obtain ⟨A,m,w⟩ := h
  obtain ⟨Y,e⟩ := enumerate m
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let f (p : F) (a : Ω) := if u : slice p.val a ∈ A then (e u).choose else d
  obtain ⟨c,u⟩ := unary_bound b f
  refine ⟨Y,c,?_⟩
  intro p hp
  refine Filter.mem_of_superset (M.U.inter_mem (w p hp) (unary_lt.mp (u ⟨p,hp⟩))) ?_
  rintro a ⟨v,l⟩
  refine ⟨f ⟨p,hp⟩ a,l,?_⟩
  have q : f ⟨p,hp⟩ a = (e v).choose := dif_pos v
  exact (congrArg Y q).trans (e v).choose_spec

theorem Thin.retraction (h : Thin F) (b : #F < Order.cof D) :
    ∃ g : I → I, Function.LeftInverse g k ∧ DiagramOn F g := by
  obtain ⟨Y,c,e⟩ := h.section b
  obtain ⟨g,t,u⟩ := section_retraction (fun _ => Y) c
  exact ⟨g,t,u.restrict e⟩

theorem Thin.application (h : Thin F) (b : #F < Order.cof D) :
    ∃ r : I → I, (∀ z, r (k z) = k (j z)) ∧ DiagramOn F r := by
  obtain ⟨g,t,u⟩ := h.retraction b
  exact application_of_retraction t u

theorem two_families (Y Z : Ω → I) (c d : Ω → Ω) :
    ∃ g : I → I, Function.LeftInverse g k ∧
      DiagramOn (Section (fun _ => Y) c ∪ Section (fun _ => Z) d) g := by
  classical
  haveI := infinite_base M
  have b : #(Set.range Y ∪ Set.range Z : Set I) ≤ #Ω :=
    (mk_union_le _ _).trans (add_le_of_le (aleph0_le_mk Ω) mk_range_le mk_range_le)
  obtain ⟨W,h⟩ := enumerate b
  choose e he using fun i => h (Or.inl (Set.mem_range_self (f:=Y) i))
  choose f hf using fun i => h (Or.inr (Set.mem_range_self (f:=Z) i))
  choose u hu using fun a => bounded_box M 1 (fun v => e (v 0)) (c a)
  choose v hv using fun a => bounded_box M 1 (fun w => f (w 0)) (d a)
  obtain ⟨g,t,l⟩ := section_retraction (fun _ => W) (fun a => max (u a) (v a))
  refine ⟨g,t,l.restrict ?_⟩
  rintro p (m|m)
  · refine Filter.mem_of_superset m ?_
    rintro a ⟨i,w,q⟩
    exact ⟨e i, (hu a (fun _ => i) (fun _ => w)).trans_le (le_max_left _ _), (he i).trans q⟩
  refine Filter.mem_of_superset m ?_
  rintro a ⟨i,w,q⟩
  exact ⟨f i, (hv a (fun _ => i) (fun _ => w)).trans_le (le_max_right _ _), (hf i).trans q⟩

theorem lower_section {t : I} (l : t < s 1) :
    ∃ c : Ω → Ω, Set.Iio t ⊆ Section (fun _ => konst M) c := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let c (a : Ω) := if e : slice t a < s 0 then (ImageCore.const_of_lt_seed e).choose else d
  have e : j (s 0) = s 1 := shift_seed _ _ succ_strict _
  have b : t < j (s 0) := l.trans_eq e.symm
  refine ⟨c,?_⟩
  intro p hp
  refine Filter.mem_of_superset (M.U.inter_mem (slice_lt (show p < t from hp)) (lt_up.mp b)) ?_
  rintro a ⟨u,v⟩
  simp only [Set.mem_setOf_eq] at u v
  obtain ⟨i,w⟩ := ImageCore.const_of_lt_seed (u.trans v)
  have z : slice t a = konst M (c a) := by
    rw [show c a = (ImageCore.const_of_lt_seed v).choose from dif_pos v]
    exact (ImageCore.const_of_lt_seed v).choose_spec
  rw [w,z] at u
  exact ⟨i,(konst_lt _ _).mp u,w.symm⟩

theorem Thin.with_lower (h : Thin F) (b : #F < Order.cof D) {t : I} (l : t < s 1) :
    ∃ r : I → I, (∀ z, r (k z) = k (j z)) ∧ DiagramOn (Set.Iio t ∪ F) r := by
  obtain ⟨Y,c,u⟩ := h.section b
  obtain ⟨d,w⟩ := lower_section l
  obtain ⟨g,v,p⟩ := two_families (konst M) Y d c
  exact application_of_retraction v (p.restrict (Set.union_subset_union w u))

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.thin_small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.thin_lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Thin.retraction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Thin.application
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.two_families
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.lower_section
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Thin.with_lower

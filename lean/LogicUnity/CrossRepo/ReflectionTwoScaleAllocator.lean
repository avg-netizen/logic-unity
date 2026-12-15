import LogicUnity.CrossRepo.ReflectionLeastFiniteCoords
import LogicUnity.CrossRepo.ReflectionLeastSignedSupport

/-! Natural-number placement of the ordered two-scale forest.
The allocator does not consult the semantic diagram or search ordinals. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleAllocator

open Ordinal Order LeastFiniteCoords LeastSelectors TwoScaleCore
open TransfiniteWaveInduction (rho cutoff)
abbrev O := Ordinal.{0}

inductive Flat where
  | free
  | pair (extra : ℕ)
  deriving Repr

inductive Block where
  | flat (a : Flat)
  | long (inside : List Flat)
  deriving Repr

structure Pack where
  pts : List Coord
  pairs : List (Coord × Coord)
  last : Coord
  deriving Repr

def empty (t : Coord) : Pack := ⟨[],[],t⟩

def concat (f g : Pack) : Pack := ⟨f.pts++g.pts,f.pairs++g.pairs,g.last⟩

def flatAtom (t : Coord) : Flat → Pack
  | .free => ⟨[nextFree t],[],nextFree t⟩
  | .pair n =>
    let a := nextSmall t
    let z := endSmall t
    ⟨a::(List.range (n+1)).map (fun i => { a with offset := i+1 }) ++ [z],[(a,z)],z⟩

def flatPack (t : Coord) : List Flat → Pack
  | [] => empty t
  | a::as =>
    let one := flatAtom t a
    concat one (flatPack one.last as)

def atom (t : Coord) : Block → Pack
  | .flat a => flatAtom t a
  | .long inside =>
    let a := nextLarge t
    let z := endLarge t
    let middle := flatPack a inside
    ⟨a::middle.pts++[z],(a,z)::middle.pairs,z⟩

def pack (t : Coord) : List Block → Pack
  | [] => empty t
  | a::as =>
    let one := atom t a
    concat one (pack one.last as)

def ordered (xs : List Coord) : Prop := xs.Pairwise (fun a b => ordinal a < ordinal b)

structure Valid (t : Coord) (x : Pack) : Prop where
  cursor : ordinal t ≤ ordinal x.last
  order : ordered x.pts
  walls : ∀ z∈x.pts, ordinal t < ordinal z ∧ ordinal z ≤ ordinal x.last
  marks : ∀ p∈x.pairs, p.1∈x.pts ∧ p.2∈x.pts ∧ Ends (ordinal p.1) (ordinal p.2)

theorem zero_valid (t : Coord) : Valid t (empty t) := by
  exact ⟨le_rfl,List.Pairwise.nil,by simp [empty],by simp [empty]⟩

theorem concat_valid {t : Coord} {a b : Pack} (ha : Valid t a) (hb : Valid a.last b) :
    Valid t (concat a b) := by
  refine ⟨ha.cursor.trans hb.cursor,?_,?_,?_⟩
  · exact List.pairwise_append.mpr ⟨ha.order,hb.order,
      fun x xm y ym => (ha.walls x xm).2.trans_lt (hb.walls y ym).1⟩
  · intro z h
    rcases List.mem_append.mp h with l|r
    · exact ⟨(ha.walls z l).1,(ha.walls z l).2.trans hb.cursor⟩
    · exact ⟨ha.cursor.trans_lt (hb.walls z r).1,(hb.walls z r).2⟩
  · intro p h
    rcases List.mem_append.mp h with l|r
    · obtain ⟨a,b,e⟩ := ha.marks p l
      exact ⟨List.mem_append_left _ a,List.mem_append_left _ b,e⟩
    · obtain ⟨a,b,e⟩ := hb.marks p r
      exact ⟨List.mem_append_right _ a,List.mem_append_right _ b,e⟩

theorem after_small (t : Coord) : ordinal t < ordinal (nextSmall t) := by
  rw [nextSmall_val]
  exact head_after _ _ WaveGeometry.rho_pos

theorem roof_small_eq (t : Coord) : ordinal (endSmall t)=ordinal (nextSmall t)+rho := by
  rw [endSmall_val,nextSmall_val,roof,head,show (2:O)=1+1 by norm_num,
    ←add_assoc,mul_add,mul_one]

theorem upper_major (x : Coord) : ordinal x < cutoff*((x.major:O)+1) := by
  rw [ordinal,add_assoc,mul_add,mul_one]
  exact (isNormal_add_right _).strictMono (residual_short _ _)

theorem flat_major (t : Coord) (a : Flat) :
    (flatAtom t a).last.major=t.major ∧ ∀ z∈(flatAtom t a).pts, z.major=t.major := by
  cases a with
  | free => simp [flatAtom,nextFree]
  | pair n =>
    refine ⟨rfl,?_⟩
    intro z hz
    simp only [flatAtom,List.mem_cons,List.mem_append,List.mem_map] at hz
    rcases hz with (rfl|⟨i,_,rfl⟩)|(rfl|h)
    · rfl
    · rfl
    · rfl
    · simp at h

theorem flat_valid (t : Coord) (a : Flat) : Valid t (flatAtom t a) := by
  cases a with
  | free =>
    have lt : ordinal t < ordinal (nextFree t) := by rw [nextFree_val]; exact lt_add_one _
    exact ⟨lt.le,by simp [ordered,flatAtom],by simp [flatAtom,lt],by simp [flatAtom]⟩
  | pair n =>
    let a := nextSmall t
    let z := endSmall t
    let mid := (List.range (n+1)).map (fun i => { a with offset := i+1 })
    have ha : ordinal t < ordinal a := after_small t
    have hz : ordinal z=ordinal a+rho := roof_small_eq t
    have az : ordinal a < ordinal z := hz.symm ▸ lt_add_of_pos_right _ WaveGeometry.rho_pos
    have val (i : ℕ) : ordinal { a with offset := i+1 }=ordinal a+(i+1:ℕ) := by
      simp [ordinal,a,nextSmall]
    have between (u : Coord) (h : u∈mid) : ordinal a < ordinal u ∧ ordinal u < ordinal z := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rw [val,hz]
      exact ⟨lt_add_of_pos_right _ (by exact_mod_cast (show 0 < i+1 by omega)),
        (isNormal_add_right _).strictMono (nat_short _)⟩
    refine ⟨(ha.trans az).le,?_,?_,?_⟩
    · change ordered ((a::mid)++[z])
      apply List.pairwise_append.mpr
      refine ⟨List.pairwise_cons.mpr ⟨fun u hu => (between u hu).1,?_⟩,by simp,?_⟩
      · apply List.pairwise_map.mpr
        have r : (List.range (n+1)).Pairwise (· < ·) := List.pairwise_lt_range
        exact r.imp (fun lt => by rw [val,val]; exact (isNormal_add_right _).strictMono (by exact_mod_cast Nat.succ_lt_succ lt))
      · intro u hu v hv
        rcases List.mem_singleton.mp hv with rfl
        rcases List.mem_cons.mp hu with rfl|m
        · exact az
        · exact (between _ m).2
    · intro u hu
      change u∈(a::mid)++[z] at hu
      rcases List.mem_append.mp hu with base|last
      · rcases List.mem_cons.mp base with rfl|m
        · exact ⟨ha,az.le⟩
        · exact ⟨ha.trans (between _ m).1,(between _ m).2.le⟩
      · have eq := List.mem_singleton.mp last
        subst u
        exact ⟨ha.trans az,le_rfl⟩
    · intro p hp
      have eq : p=(a,z) := List.mem_singleton.mp hp
      subst p
      change a∈(a::mid)++[z] ∧ z∈(a::mid)++[z] ∧ Ends (ordinal a) (ordinal z)
      exact ⟨by simp,by simp,by
        change Ends (ordinal (nextSmall t)) (ordinal (endSmall t))
        rw [nextSmall_val,endSmall_val]; exact small_end _⟩

theorem flatPack_valid (t : Coord) (plan : List Flat) : Valid t (flatPack t plan) := by
  induction plan generalizing t with
  | nil => exact zero_valid t
  | cons a as ih => exact concat_valid (flat_valid t a) (ih (flatAtom t a).last)

theorem flatPack_major (t : Coord) (plan : List Flat) :
    (flatPack t plan).last.major=t.major ∧ ∀ z∈(flatPack t plan).pts, z.major=t.major := by
  induction plan generalizing t with
  | nil => exact ⟨rfl,by simp [flatPack,empty]⟩
  | cons a as ih =>
    have one := flat_major t a
    have tail := ih (flatAtom t a).last
    refine ⟨tail.1.trans one.1,?_⟩
    intro z hz
    rcases List.mem_append.mp hz with left|right
    · exact one.2 z left
    · exact (tail.2 z right).trans one.1

theorem atom_valid (t : Coord) (b : Block) : Valid t (atom t b) := by
  cases b with
  | flat a => exact flat_valid t a
  | long plan =>
    let a := nextLarge t
    let z := endLarge t
    let inside := flatPack a plan
    have hv := flatPack_valid a plan
    have hm := flatPack_major a plan
    have ta : ordinal t < ordinal a := by
      change ordinal t < ordinal (nextLarge t)
      rw [nextLarge_val]
      exact head_after _ _ FirstLongWave.cutoff_pos
    have ze : ordinal z=cutoff*((a.major:O)+1) := by
      simp only [ordinal,z,a,endLarge,nextLarge,Nat.cast_succ,Nat.cast_zero,mul_zero,add_zero]
    have az : ordinal a < ordinal z := ze.symm ▸ upper_major a
    have between (u : Coord) (um : u∈inside.pts) :
        ordinal a < ordinal u ∧ ordinal u < ordinal z := by
      have top := upper_major u
      rw [hm.2 u um,←ze] at top
      exact ⟨(hv.walls u um).1,top⟩
    refine ⟨(ta.trans az).le,?_,?_,?_⟩
    · change ordered ((a::inside.pts)++[z])
      refine List.pairwise_append.mpr ⟨List.pairwise_cons.mpr
        ⟨fun u h => (between u h).1,hv.order⟩,by simp,?_⟩
      intro u hu v hv
      rcases List.mem_singleton.mp hv with rfl
      rcases List.mem_cons.mp hu with rfl|m
      · exact az
      · exact (between _ m).2
    · intro u hu
      change u∈(a::inside.pts)++[z] at hu
      rcases List.mem_append.mp hu with base|last
      · rcases List.mem_cons.mp base with rfl|m
        · exact ⟨ta,az.le⟩
        · exact ⟨ta.trans (between _ m).1,(between _ m).2.le⟩
      · have eq := List.mem_singleton.mp last
        subst u
        exact ⟨ta.trans az,le_rfl⟩
    · intro p pm
      change p∈(a,z)::inside.pairs at pm
      change p.1∈(a::inside.pts)++[z] ∧ p.2∈(a::inside.pts)++[z] ∧ _
      rcases List.mem_cons.mp pm with rfl|old
      · exact ⟨by simp,by simp,by
          change Ends (ordinal (nextLarge t)) (ordinal (endLarge t))
          rw [nextLarge_val,endLarge_val]; exact large_end _⟩
      · obtain ⟨u,v,h⟩ := hv.marks p old
        exact ⟨List.mem_append_left _ (List.mem_cons_of_mem _ u),
          List.mem_append_left _ (List.mem_cons_of_mem _ v),h⟩

theorem pack_valid (t : Coord) (plan : List Block) : Valid t (pack t plan) := by
  induction plan generalizing t with
  | nil => exact zero_valid t
  | cons a as ih => exact concat_valid (atom_valid t a) (ih (atom t a).last)

def Safe (B : Pack) : Prop :=
  ∀ u∈B.pts, 0<u.offset ∨ (∃ v, (u,v)∈B.pairs) ∨ ∃ v, (v,u)∈B.pairs

theorem concat_safe {a b : Pack} (ha : Safe a) (hb : Safe b) : Safe (concat a b) := by
  intro u um
  rcases List.mem_append.mp um with left|right
  · rcases ha u left with pos|⟨v,h⟩|⟨v,h⟩
    · exact Or.inl pos
    · exact Or.inr (Or.inl ⟨v,List.mem_append_left _ h⟩)
    · exact Or.inr (Or.inr ⟨v,List.mem_append_left _ h⟩)
  · rcases hb u right with pos|⟨v,h⟩|⟨v,h⟩
    · exact Or.inl pos
    · exact Or.inr (Or.inl ⟨v,List.mem_append_right _ h⟩)
    · exact Or.inr (Or.inr ⟨v,List.mem_append_right _ h⟩)

theorem flatAtom_safe (t : Coord) (a : Flat) : Safe (flatAtom t a) := by
  cases a with
  | free =>
    intro u um
    have eq : u=nextFree t := List.mem_singleton.mp um
    rw [eq]
    exact Or.inl (by simp [nextFree])
  | pair n =>
    intro u um
    change u∈((nextSmall t::(List.range (n+1)).map
      (fun i => { nextSmall t with offset := i+1 }))++[endSmall t]) at um
    rcases List.mem_append.mp um with base|last
    · rcases List.mem_cons.mp base with rfl|m
      · exact Or.inr (Or.inl ⟨endSmall t,by simp [flatAtom]⟩)
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
        exact Or.inl (by simp)
    · have eq := List.mem_singleton.mp last
      subst u
      exact Or.inr (Or.inr ⟨nextSmall t,by simp [flatAtom]⟩)

theorem flatPack_safe (t : Coord) (plan : List Flat) : Safe (flatPack t plan) := by
  induction plan generalizing t with
  | nil => simp [flatPack,empty,Safe]
  | cons a as ih => exact concat_safe (flatAtom_safe t a) (ih (flatAtom t a).last)

theorem atom_safe (t : Coord) (a : Block) : Safe (atom t a) := by
  cases a with
  | flat b => exact flatAtom_safe t b
  | long body =>
    intro u um
    let a := nextLarge t
    let z := endLarge t
    let mid := flatPack a body
    change u∈(a::mid.pts)++[z] at um
    change 0<u.offset ∨ (∃ v,(u,v)∈(a,z)::mid.pairs) ∨ ∃ v,(v,u)∈(a,z)::mid.pairs
    rcases List.mem_append.mp um with left|last
    · rcases List.mem_cons.mp left with rfl|im
      · exact Or.inr (Or.inl ⟨z,by simp⟩)
      · rcases flatPack_safe a body u im with pos|⟨v,h⟩|⟨v,h⟩
        · exact Or.inl pos
        · exact Or.inr (Or.inl ⟨v,List.mem_cons_of_mem _ h⟩)
        · exact Or.inr (Or.inr ⟨v,List.mem_cons_of_mem _ h⟩)
    · have eq := List.mem_singleton.mp last
      subst u
      exact Or.inr (Or.inr ⟨a,by simp⟩)

theorem pack_safe (t : Coord) (plan : List Block) : Safe (pack t plan) := by
  induction plan generalizing t with
  | nil => simp [pack,empty,Safe]
  | cons a as ih => exact concat_safe (atom_safe t a) (ih (atom t a).last)

theorem positive_offset (x : Coord) (pos : 0<x.offset) : ¬ rho∣ordinal x := by
  rw [ordinal,theta_eq,mul_assoc,←mul_add]
  exact LeastSignedSupport.finite_passive_not_multiple _ pos

def req (B : Pack) : Set (Fin B.pts.length × Fin B.pts.length) :=
  fun p => (B.pts.get p.1,B.pts.get p.2)∈B.pairs

noncomputable def actualChart {t : Coord} {B : Pack} (valid : Valid t B) :
    LeastSignedSupport.Chart B.pts.length where
  points := fun i => ordinal (B.pts.get i)
  inc i j lt := List.pairwise_iff_getElem.mp valid.order i.val j.val i.prop j.prop lt
  cap _ := (ordinal_bound _).le

theorem chart_kept {t : Coord} {B : Pack} (valid : Valid t B) :
    ∀ a c, (a,c)∈req B → Ends ((actualChart valid).points a) ((actualChart valid).points c) := by
  intro a c marked
  exact (valid.marks _ marked).2.2

theorem chart_safe {t : Coord} {B : Pack} (valid : Valid t B) (safe : Safe B) :
    ∀ i, (∃ c, (i,c)∈req B) ∨ (∃ a, (a,i)∈req B) ∨
      (actualChart valid).points i=0 ∨ ¬ rho∣(actualChart valid).points i := by
  intro i
  let u := B.pts.get i
  have um : u∈B.pts := List.get_mem ..
  rcases safe u um with off|⟨v,h⟩|⟨v,h⟩
  · exact Or.inr (Or.inr (Or.inr (positive_offset u off)))
  · have vm := (valid.marks _ h).2.1
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp vm
    exact Or.inl ⟨j,by change (u,B.pts.get j)∈B.pairs; rw [eq]; exact h⟩
  · have vm := (valid.marks _ h).1
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp vm
    exact Or.inr (Or.inl ⟨j,by change (B.pts.get j,u)∈B.pairs; rw [eq]; exact h⟩)

/-- Every decoded row, positive or negative, is correct for the
output of the executable allocator started after a preceding pin. -/
theorem pack_signed (t : Coord) (plan : List Block)
    (xs : List (Fin (pack t plan).pts.length)) (l : ℕ) :
    Fact (xs.map (fun i => ordinal ((pack t plan).pts.get i))) l ↔
      LeastSignedSupport.Forced (req (pack t plan)) xs l := by
  let valid := pack_valid t plan
  let C := actualChart valid
  exact ⟨LeastSignedSupport.no_extra_truth C (chart_kept valid) (chart_safe valid (pack_safe t plan)),
    LeastSignedSupport.forced_is_true C (chart_kept valid)⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleAllocator

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleAllocator.flatPack_valid

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleAllocator.pack_valid

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleAllocator.pack_signed

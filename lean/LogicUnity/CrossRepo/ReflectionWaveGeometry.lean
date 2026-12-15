import LogicUnity.CrossRepo.ReflectionWaveBoundary
import Mathlib.SetTheory.Ordinal.Principal

/-! Arithmetic for the exact two-scale layout. These theorems concern
the endpoint formula; identifying the formula with the full diagram
is the transfinite paper proof. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveGeometry

open Ordinal Order

abbrev O := Ordinal.{0}
noncomputable def ρ : O := ω^(ω:O)

theorem rho_pos : 0<ρ := opow_pos _ omega0_pos

theorem rho_limit : IsSuccLimit ρ := isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0

theorem two_mul_rho : 2*ρ=ρ := by
  have h : (2:O) < ω^ω^ (1:O) := by
    rw [opow_one]
    exact (natCast_lt_omega0 2).trans_le (Ordinal.right_le_opow ω one_lt_omega0)
  simpa [ρ] using mul_omega0_opow_opow (by exact_mod_cast (show (0:ℕ)<2 from by decide) : (0:O)<2) h

private theorem two_pos : (0:O)<2 := by exact_mod_cast (show (0:ℕ)<2 from by decide)

noncomputable def slot (i : O) : O := 2*i
noncomputable def offset (i : O) : O := (ρ*2)*i

theorem slot_mono : StrictMono slot := (isNormal_mul_right two_pos).strictMono

theorem offset_mono : StrictMono offset :=
  (isNormal_mul_right (mul_pos rho_pos two_pos)).strictMono

theorem slot_succ (i : O) : slot (i+1)=slot i+2 := by simp [slot,mul_add]

theorem offset_succ (i : O) : offset (i+1)=offset i+ρ*2 := by simp [offset,mul_add]

structure Span where
  head : O
  roof : O

def Before (a b : Span) : Prop := a.roof<b.head
def Inside (a b : Span) : Prop := b.head<a.head ∧ a.roof<b.roof

noncomputable def small (i j : O) : Span :=
  ⟨offset i+(slot j+1),offset i+slot (j+1)⟩

noncomputable def large (i : O) : Span :=
  ⟨offset i+ρ,offset (i+1)⟩

theorem small_disjoint {i j k : O} (jk : j<k) : Before (small i j) (small i k) := by
  change offset i+slot (j+1) < offset i+(slot k+1)
  apply (isNormal_add_right _).strictMono
  exact (slot_mono.monotone (add_one_le_iff.mpr jk)).trans_lt (lt_add_one _)

theorem rho_mul_two_limit : IsSuccLimit (ρ*2) := isSuccLimit_mul_left rho_limit two_pos

theorem small_roof_lt_offset {i j : O} (h : j<ρ*2) : (small i j).roof<offset (i+1) := by
  have hj : j+1<ρ*2 := by
    rw [←succ_eq_add_one]
    exact rho_mul_two_limit.isSuccPrelimit.succ_lt h
  have eq : slot (ρ*2)=ρ*2 := by rw [slot,←mul_assoc,two_mul_rho]
  have q := slot_mono hj
  rw [eq] at q
  rw [offset_succ]
  exact (isNormal_add_right _).strictMono q

theorem small_vs_large {i j : O} (h : j<ρ*2) :
    Before (small i j) (large i) ∨ Inside (small i j) (large i) := by
  by_cases jρ : j<ρ
  · left
    have hj : j+1<ρ := by
      rw [←succ_eq_add_one]
      exact rho_limit.isSuccPrelimit.succ_lt jρ
    have q := slot_mono hj
    rw [show slot ρ=ρ from two_mul_rho] at q
    exact (isNormal_add_right _).strictMono q
  · right
    have br : ρ≤j := le_of_not_gt jρ
    have o := slot_mono.monotone br
    rw [show slot ρ=ρ from two_mul_rho] at o
    exact ⟨(isNormal_add_right _).strictMono (o.trans_lt (lt_add_one _)),
      small_roof_lt_offset h⟩

inductive Wave where
  | ordinary (i : O) (j : Set.Iio (ρ*2))
  | long (i : O)

def Wave.index : Wave → O
  | .ordinary i _ | .long i => i

noncomputable def Wave.span : Wave → Span
  | .ordinary i j => small i j.val
  | .long i => large i

theorem head_gt_offset (w : Wave) : offset w.index < w.span.head := by
  cases w with
  | ordinary i j =>
    exact lt_add_of_pos_right _ ((zero_le : 0≤slot j.val).trans_lt (lt_add_one _))
  | long i => exact lt_add_of_pos_right _ rho_pos

theorem roof_le_offset (w : Wave) : w.span.roof ≤ offset (w.index+1) := by
  cases w with
  | ordinary i j => exact (small_roof_lt_offset j.prop).le
  | long => exact le_rfl

theorem separate_blocks {a b : Wave} (h : a.index<b.index) : Before a.span b.span :=
  ((roof_le_offset a).trans (offset_mono.monotone (add_one_le_iff.mpr h))).trans_lt
    (head_gt_offset b)

/-- Any two proposed intervals are identical, strictly separated,
or strictly nested. No partial overlap or shared single endpoint
can be produced by the arithmetic even at transfinite indices. -/
theorem laminar (a b : Wave) : a.span=b.span ∨ Before a.span b.span ∨
    Before b.span a.span ∨ Inside a.span b.span ∨ Inside b.span a.span := by
  rcases lt_trichotomy a.index b.index with h|h|h
  · exact Or.inr (Or.inl (separate_blocks h))
  · cases a with
    | ordinary i j =>
      cases b with
      | ordinary k m =>
        have eq : i=k := h
        subst k
        rcases lt_trichotomy j.val m.val with h|h|h
        · exact Or.inr (Or.inl (small_disjoint h))
        · exact Or.inl (congrArg (small i) h)
        · exact Or.inr (Or.inr (Or.inl (small_disjoint h)))
      | long k =>
        have eq : i=k := h
        subst k
        rcases small_vs_large (i:=i) j.prop with h|h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    | long i =>
      cases b with
      | ordinary k m =>
        have eq : i=k := h
        subst k
        rcases small_vs_large (i:=i) m.prop with h|h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      | long k =>
        have eq : i=k := h
        exact Or.inl (congrArg large eq)
  · exact Or.inr (Or.inr (Or.inl (separate_blocks h)))

/-- The strictly nested pattern is genuinely present in the new
layout; it cannot occur in a family consisting only of ordinary
waves. -/
theorem nested_example : Inside (small 0 ρ) (large 0) := by
  have h : ρ<ρ*2 := by
    rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
    exact lt_add_of_pos_right _ rho_pos
  refine ⟨?_,small_roof_lt_offset h⟩
  change offset 0+ρ < offset 0+(slot ρ+1)
  rw [show slot ρ=ρ from two_mul_rho]
  exact (isNormal_add_right _).strictMono (lt_add_one _)


theorem good (w : Wave) : w.span.head < w.span.roof := by
  cases w with
  | ordinary i j =>
    change offset i+(slot j.val+1) < offset i+slot (j.val+1)
    rw [slot_succ]
    exact (isNormal_add_right _).strictMono ((isNormal_add_right _).strictMono one_lt_two)
  | long i =>
    change offset i+ρ<offset (i+1)
    rw [offset_succ]
    apply (isNormal_add_right _).strictMono
    rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
    exact lt_add_of_pos_right _ rho_pos

private theorem before_not_inside {a b : Wave} (h : Before a.span b.span) :
    ¬ Inside a.span b.span := by
  intro h'
  exact (lt_irrefl _) ((good a).trans (h.trans h'.1))

private theorem before_not_contains {a b : Wave} (h : Before b.span a.span) :
    ¬ Inside a.span b.span := by
  intro h'
  exact (lt_irrefl _) ((good a).trans (h'.2.trans h))

/-- Containment can only put an ordinary interval inside the long
interval of its own block. This checks the depth-two invariant
used by the finite least-chart argument across all block indices. -/
theorem inside_kinds {a b : Wave} (h : Inside a.span b.span) :
    ∃ i j, a=.ordinary i j ∧ b=.long i := by
  have keys : a.index=b.index := by
    rcases lt_trichotomy a.index b.index with lt|eq|gt
    · exact (before_not_inside (separate_blocks lt) h).elim
    · exact eq
    · exact (before_not_contains (separate_blocks gt) h).elim
  cases a with
  | ordinary i j =>
    cases b with
    | ordinary k m =>
      have eq : i=k := keys
      subst k
      rcases lt_trichotomy j.val m.val with lt|eq|gt
      · exact (before_not_inside (a:=.ordinary i j) (b:=.ordinary i m) (small_disjoint lt) h).elim
      · have same : j=m := Subtype.ext eq
        subst m
        exact ((lt_irrefl _) h.1).elim
      · exact (before_not_contains (a:=.ordinary i j) (b:=.ordinary i m) (small_disjoint gt) h).elim
    | long k =>
      have eq : i=k := keys
      subst k
      exact ⟨i,j,rfl,rfl⟩
  | long i =>
    cases b with
    | ordinary k m =>
      have eq : i=k := keys
      subst k
      rcases small_vs_large (i:=i) m.prop with b|nest
      · exact (before_not_contains (a:=.long i) (b:=.ordinary i m) b h).elim
      · exact ((lt_irrefl _) (h.1.trans nest.1)).elim
    | long k =>
      have eq : i=k := keys
      subst k
      exact ((lt_irrefl _) h.1).elim

theorem no_three_nested {a b c : Wave} (h : Inside a.span b.span) (k : Inside b.span c.span) : False := by
  obtain ⟨i,j,_,hb⟩ := inside_kinds h
  obtain ⟨i',j',hb',_⟩ := inside_kinds k
  rw [hb] at hb'
  contradiction

/-- Restore the physical ordinal coordinates by multiplying each
compressed endpoint by ρ on the left. -/
noncomputable def physical (a : Span) : Span := ⟨ρ*a.head,ρ*a.roof⟩

theorem physical_preserves_inside {a b : Span} (h : Inside a b) :
    Inside (physical a) (physical b) :=
  ⟨(isNormal_mul_right rho_pos).strictMono h.1,(isNormal_mul_right rho_pos).strictMono h.2⟩

theorem physical_reflects_inside {a b : Span} (h : Inside (physical a) (physical b)) :
    Inside a b :=
  ⟨(isNormal_mul_right rho_pos).strictMono.lt_iff_lt.mp h.1,
    (isNormal_mul_right rho_pos).strictMono.lt_iff_lt.mp h.2⟩


noncomputable def θ : O := ρ*ρ

theorem theta_opow : θ=ω^((ω:O)+ω) := by
  simp only [θ,ρ,opow_add]

theorem physical_offset (i : O) : ρ*offset i=θ*slot i := by
  simp only [offset,θ,slot,mul_assoc]

theorem physical_small (i j : O) :
    physical (small i j) =
      ⟨θ*slot i+(ρ*slot j+ρ), θ*slot i+ρ*slot (j+1)⟩ := by
  simp only [physical,small,mul_add,mul_one,physical_offset]

theorem physical_large (i : O) :
    physical (large i) = ⟨θ*slot i+θ, θ*slot (i+1)⟩ := by
  simp only [physical,large,mul_add,physical_offset,θ]

theorem cutoff_formula : ρ * offset ρ = ω^(((ω:O)+ω)+ω) := by
  rw [physical_offset,show slot ρ=ρ from two_mul_rho,theta_opow]
  exact (opow_add ω ((ω:O)+ω) ω).symm

/-- Discrete endpoint grid: a further multiple is at least one
whole ρ interval later. This is the greedy endpoint lower bound. -/
theorem next_multiple {i j : O} (h : ρ*i<ρ*j) : ρ*i+ρ≤ρ*j := by
  have k := (isNormal_mul_right rho_pos).strictMono.lt_iff_lt.mp h
  have b := (isNormal_mul_right rho_pos).strictMono.monotone (add_one_le_iff.mpr k)
  simpa only [mul_add,mul_one] using b

/-- A passive finite successor offset cannot accidentally become
the endpoint of an unrequired wave. -/
theorem passive_not_multiple (i j : O) {n : ℕ} (hn : 0<n) :
    ρ*i+(n:O) ≠ ρ*j := by
  intro h
  have np : (0:O)<(n:O) := by exact_mod_cast hn
  have k : ρ*i<ρ*j := h ▸ lt_add_of_pos_right _ np
  have small : (n:O)<ρ :=
    (natCast_lt_omega0 n).trans_le (Ordinal.right_le_opow ω one_lt_omega0)
  have lt := (isNormal_add_right (ρ*i)).strictMono small
  rw [h] at lt
  exact (not_lt_of_ge (next_multiple k)) lt

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveGeometry

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveGeometry.laminar
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveGeometry.nested_example

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveGeometry.no_three_nested
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveGeometry.physical_reflects_inside

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveGeometry.cutoff_formula

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveGeometry.next_multiple
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveGeometry.passive_not_multiple

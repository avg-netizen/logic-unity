import LogicUnity.CrossRepo.JointPinsShift

namespace LogicUnity.CrossRepo.DotBetweenSeedApplication

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.JointPins (up succ_strict)

universe u
variable {Ω : Type u} [LinearOrder Ω]

/-- Diagonal normality simultaneously bounds all values of a function on
the finite box of arguments strictly below the sampled point. -/
theorem bounded_box_mem (M : NormalMeasure Ω) (n : ℕ) (f : (Fin n → Ω) → Ω) :
    {y : Ω | ∀ xs : Fin n → Ω, (∀ i, xs i < y) → f xs < y} ∈ M.U := by
  induction n with
  | zero =>
    refine Filter.mem_of_superset (M.tail (f Fin.elim0)) (fun y hy xs _ => ?_)
    have E : xs=Fin.elim0 := funext (fun i=>i.elim0)
    simpa only [E] using (Set.mem_Ioi.mp hy)
  | succ n ih =>
    let H (a : Ω) := {y : Ω | ∀ xs : Fin n → Ω, (∀ i, xs i < y) →
      f (Fin.cons a xs) < y}
    have all : ∀ a, H a ∈ M.U := fun a=>ih (fun xs=>f (Fin.cons a xs))
    refine Filter.mem_of_superset (M.diag H all) (fun y hy xs low=>?_ )
    have B := hy (xs 0) (low 0) (Fin.tail xs) (fun i=>low i.succ)
    simpa only [Fin.cons_self_tail] using B

theorem bounded_box (M : NormalMeasure Ω) (n : ℕ) (f : (Fin n → Ω) → Ω) (a : Ω) :
    ∃ b : Ω, ∀ xs : Fin n → Ω, (∀ i, xs i < a) → f xs < b := by
  obtain ⟨b,ba,H⟩ := M.U.nonempty_of_mem (M.U.inter_mem (M.tail a) (bounded_box_mem M n f))
  exact ⟨b,fun xs low=>H xs (fun i=>(low i).trans ba)⟩

/-- Apply a ground unary function at the indicated seed coordinate. -/
def unaryAt (M : NormalMeasure Ω) (j : ℕ) (f : Ω → Ω) : IterUlt M :=
  IterUlt.mk ⟨j+1,fun xs=>f (xs (Fin.last j))⟩

theorem unaryAt_lt_nextSeed (M : NormalMeasure Ω) (j : ℕ) (f : Ω→Ω) :
    unaryAt M j f < seed (M := M) (j+1) := arity_le_lt_seed M _

theorem shift_unaryAt (M : NormalMeasure Ω) (φ : ℕ→ℕ) (φs : StrictMono φ)
    (j : ℕ) (f : Ω→Ω) :
    shift M φ φs (unaryAt M j f)=unaryAt M (φ j) f := by
  apply Quotient.sound
  change PreUlt.equiv M (PreUlt.shift φ φs ⟨j+1,fun xs=>f (xs (Fin.last j))⟩)
    ⟨φ j+1,fun xs=>f (xs (Fin.last (φ j)))⟩
  have hle : φ j+1≤φ (j+1) := Nat.succ_le_of_lt (φs (Nat.lt_succ_self j))
  rw [PreUlt.equiv_iff_at M _ _ le_rfl hle]
  exact prodMem_mono M (fun _ _=>rfl) (prodMem_univ M (φ (j+1)))

/-- Unary ground-function values at seed j are strictly cofinal below
the next seed, even when the dominated point uses all earlier slots. -/
theorem unaryAt_cofinal_below_nextSeed (M : NormalMeasure Ω) (j : ℕ) {x : IterUlt M}
    (b : x<seed (M:=M) (j+1)) :
    ∃ f : Ω→Ω, x<unaryAt M j f ∧ unaryAt M j f<seed (M:=M) (j+1) := by
  classical
  obtain ⟨F,rfl⟩ := exists_arity_le_of_lt_seed M b
  choose f Fbound using
    (fun a : Ω => bounded_box M j (fun xs => F (Fin.snoc (α:=fun _=>Ω) xs a)) a)
  refine ⟨f,?_ ,unaryAt_lt_nextSeed M j f⟩
  change PreUlt.lt M ⟨j+1,F⟩ ⟨j+1,fun xs=>f (xs (Fin.last j))⟩
  rw [PreUlt.lt_iff_at M (⟨j+1,F⟩ : PreUlt Ω)
    (⟨j+1,fun xs=>f (xs (Fin.last j))⟩ : PreUlt Ω) (N:=j+1) le_rfl le_rfl]
  change prodMem M (j+1) {xs | F xs < f (xs (Fin.last j))}
  refine prodMem_mono M ?_ (prodMem_strictMono M (j+1))
  intro xs inc
  have H := Fbound (xs (Fin.last j)) (Fin.init xs) (fun i=>inc (Fin.castSucc_lt_last i))
  rw [Fin.snoc_init_self] at H
  exact H

/-- Fix slot zero and omit slot one. -/
def skipSecond : ℕ→ℕ
  | 0 => 0
  | n+1 => n+2

theorem skipSecond_strict : StrictMono skipSecond := by
  intro i j h
  cases i <;> cases j <;> simp [skipSecond] at h ⊢ <;> assumption

def kShift (M : NormalMeasure Ω) : IterUlt M → IterUlt M :=
  shift M skipSecond skipSecond_strict

theorem k_seed0 (M : NormalMeasure Ω) : kShift M (seed (M:=M) 0)=seed (M:=M) 0 :=
  shift_seed M skipSecond skipSecond_strict 0

theorem k_seed_succ (M : NormalMeasure Ω) (j : ℕ) :
    kShift M (seed (M:=M) (j+1))=seed (M:=M) (j+2) :=
  shift_seed M skipSecond skipSecond_strict (j+1)

theorem k_unary0 (M : NormalMeasure Ω) (f : Ω→Ω) :
    kShift M (unaryAt M 0 f)=unaryAt M 0 f :=
  shift_unaryAt M skipSecond skipSecond_strict _ _

theorem k_up_first_square [WellFoundedLT Ω] (M : NormalMeasure Ω) (x : IterUlt M) :
    kShift M (up M x)=up M (up M x) := by
  rw [kShift,up,←shift_comp,←shift_comp]
  rfl

/-- Two equation instances suffice to rule out a proposed value at seed
one. The unary witness may depend on that proposed value. The obstruction
does not need any assumption about preservation of facts. -/
theorem between_seed_adaptive_witness [WellFoundedLT Ω] (M : NormalMeasure Ω)
    {r : IterUlt M → IterUlt M}
    (h1 : r (kShift M (seed (M:=M) 1)) = kShift M (up M (seed (M:=M) 1)))
    (hMono : ∀ x y, x<y → r x<r y) :
    ∃ f : Ω→Ω,
      unaryAt M 0 f<seed (M:=M) 1 ∧
      r (kShift M (unaryAt M 0 f)) ≠ kShift M (up M (unaryAt M 0 f)) := by
  have hUp : up M (seed (M:=M) 1)=seed (M:=M) 2 := shift_seed M _ _ _
  rw [hUp,k_seed_succ M 0,k_seed_succ M 1] at h1
  have rb : r (seed (M:=M) 1)<seed (M:=M) 3 :=
    (hMono _ _ (seed_strictMono M (show 1<2 by decide))).trans_eq h1
  obtain ⟨f,hf,_⟩ := unaryAt_cofinal_below_nextSeed M 2 rb
  have le := unaryAt_lt_nextSeed M 0 f
  refine ⟨f,le,?_⟩
  intro eq
  have up0 : up M (unaryAt M 0 f)=unaryAt M 1 f := shift_unaryAt M _ _ _ _
  have k1 : kShift M (unaryAt M 1 f)=unaryAt M 2 f := shift_unaryAt M _ _ _ _
  rw [k_unary0,up0,k1] at eq
  exact (hMono _ _ le).not_ge (hf.le.trans_eq eq.symm)

theorem between_seed_no_second_application [WellFoundedLT Ω] (M : NormalMeasure Ω)
    (r : IterUlt M → IterUlt M) (mono : StrictMono r) :
    ¬ (∀ x, r (kShift M x)=kShift M (up M x)) := by
  intro equations
  obtain ⟨f,_,bad⟩ := between_seed_adaptive_witness M
    (equations (seed (M:=M) 1)) (fun _ _ h=>mono h)
  exact bad (equations (unaryAt M 0 f))

#print axioms bounded_box_mem
#print axioms unaryAt_cofinal_below_nextSeed
#print axioms k_up_first_square
#print axioms between_seed_adaptive_witness
#print axioms between_seed_no_second_application
end LogicUnity.CrossRepo.DotBetweenSeedApplication

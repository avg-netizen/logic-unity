import LogicUnity.CrossRepo.RoadCrossRootOrigin

/-!
# Closing smaller operations below a comparison threshold
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}

def Higher (i : ℕ) (a b : O) (j : ℕ) (x y : O) : Prop :=
  i<j ∨ i=j ∧ (a<x ∨ a=x ∧ b<y)

structure Barrier (F : O → O) (a b z : O) : Prop where
  eps : (ω:O)^z=z
  fixed : ∀ x y, x<z → y<z → x≤a → (a=x → y≤b) → sectionAfter F x y z=z

theorem diag_section (g : Jumps T F) (p : a<z) (q : b<z) (d : Diag a F z=z) :
    sectionAfter F a b z=z :=
  ((sectionAfter_cmp_of_diag g.normal g.eps (b:=b) (c:=z) p d).2.2 q).2.1 rfl

theorem Barrier.large (g : Jumps T F) (h : z ∈ Set.range (largeOn F)) (a b : O) :
    Barrier F a b z := by
  have e : (ω:O)^z=z := by obtain ⟨j,rfl⟩ := h;exact g.large.eps j
  exact ⟨e,fun _ _ l r _ _=>diag_section g l r
    (((large_mem g.normal g.eps).mp h).2 _ l)⟩

theorem Barrier.diag (g : Jumps T F) (h : Diag a F z=z) (l : 0<z) (b : O) :
    Barrier F a b z := by
  have m : z ∈ Set.range (level a F z) := ⟨0,h⟩
  have eps := g.eps.atLevel g.normal a z 0
  change level a F z 0=z at h
  rw [h] at eps
  refine ⟨eps,?_⟩
  intro x y p q r _
  rcases r.eq_or_lt with rfl|k
  · exact diag_section g p q h
  have t := (sec_fix a g.normal (g.eps.pos 0) l m).2 _ k
  rw [sec_zero_coef] at t
  exact diag_section g p q t

theorem Barrier.sectionPoint (g : Jumps T F) (l : 0<b) (h : sectionAfter F a b z=z) :
    Barrier F a b z := by
  have m : z ∈ Set.range (level a F b) :=
    ((section_tail g.normal g.eps a b z).mp ⟨z,h⟩).2
  have eps := section_eps g a b z
  rw [h] at eps
  refine ⟨eps,?_⟩
  intro x y p q r w
  rcases r.eq_or_lt with rfl|k
  · rcases (w rfl).eq_or_lt with rfl|d
    · exact h
    exact sectionAfter_eq_self_of_sec_fix g.normal g.eps p
      (sec_fix _ g.normal (g.eps.pos 0) d m).1
  have t := (sec_fix a g.normal (g.eps.pos 0) l m).2 _ k
  rw [sec_zero_coef] at t
  exact diag_section g p q t

theorem Barrier.lower (p : Barrier (stage F i) a b z) (g : Jumps T F) (l : i≤j)
    (d : ¬Higher i a b j a' b') (u : a'<z) (v : b'<z) (w : x<z) :
    sectionAfter (stage F j) a' b' x<z := by
  obtain rfl := l.eq_or_lt.resolve_right (fun h=>d (.inl h))
  have t := support g i
  apply ((section_normal t.normal t.eps _ _).strictMono w).trans_eq
  exact p.fixed _ _ u v (le_of_not_gt (fun h=>d (.inr ⟨rfl,.inl h⟩)))
    (fun e=>le_of_not_gt fun h=>d (.inr ⟨rfl,.inr ⟨e,h⟩⟩))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.diag_section
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Barrier.large
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Barrier.diag
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Barrier.sectionPoint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Barrier.lower

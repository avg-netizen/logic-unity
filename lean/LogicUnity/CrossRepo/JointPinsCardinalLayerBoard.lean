import LogicUnity.CrossRepo.JointPinsCardinalLayerTarget

/-!
# The old parameters and the missing seed

The full signed diagram on this set is captured by finite lists of
old parameters and a choice of positions occupied by the missing seed.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Traces.Layer

variable {X F : Set (IterUlt M)} {n : ℕ} {z : IterUlt M} {f : IterUlt M → IterUlt M}

def On (n : ℕ) (F : Set I) : Prop :=
  ∃ f, DiagramOn F f ∧ ∀ p, f (kShift M p) = Direct.advance M n p

def board (X : Set I) := insert (s 1) (kShift M '' X)

theorem on_two : On 2 F ↔ Signed F := by
  constructor
  · rintro ⟨f,d,w⟩
    exact ⟨f,d,fun p => (w p).trans (Direct.two M p)⟩
  rintro ⟨f,d,w⟩
  exact ⟨f,d,fun p => (w p).trans (Direct.two M p).symm⟩

theorem On.mono (v : On n X) (h : F ⊆ X) : On n F := by
  obtain ⟨r,d,t⟩ := v
  exact ⟨r,d.restrict h,t⟩

theorem between (d : DiagramOn (board X) f) (h : ∀ p, f (kShift M p) = Direct.advance M n p)
    (a : s 0 ∈ X) (b : s 1 ∈ X) : s n < f (s 1) ∧ f (s 1) < s (n+1) := by
  have l := seed_strictMono M (by decide : 0 < 1)
  have g : f (kShift M (s 0)) = s n :=
    (h _).trans ((shift_seed _ _ _ 0).trans (congrArg seed (Nat.zero_add n)))
  have t : f (kShift M (s 1)) = s (n+1) :=
    (h _).trans ((shift_seed _ _ _ 1).trans (congrArg seed (Nat.add_comm 1 n)))
  refine ⟨g.symm.trans_lt ((d.order (.inr ⟨_,a,rfl⟩) (.inl rfl)).mp ?_),
    ((d.order (.inl rfl) (.inr ⟨_,b,rfl⟩)).mp ?_).trans_eq t⟩
  · exact lt_of_eq_of_lt ((skip_mover M).fix _ l) l
  exact (skip_mover M).moves

theorem mapped (h : ∀ p, f (kShift M p) = Direct.advance M n p) (e : f (s 1) = z)
    (L : List ℕ) (x : ℕ → I) :
    f ∘ plug L (s 1) (kShift M ∘ x) = plug L z (Direct.advance M n ∘ x) := by
  funext i
  by_cases t : i ∈ L <;> simp only [Function.comp_apply,plug,t,if_true,if_false,h,e]

theorem carries (d : DiagramOn (board X) f) (h : ∀ p, f (kShift M p) = Direct.advance M n p)
    (P : Probe) (x y : ℕ → I) (u : ∀ i, x i ∈ X) (v : ∀ i, y i ∈ X) :
    truth P (s 1) (kShift M ∘ x) (kShift M ∘ y) ↔
      truth P (f (s 1)) (Direct.advance M n ∘ x) (Direct.advance M n ∘ y) := by
  have m (L : List ℕ) (z : ℕ → I) (w : ∀ i, z i ∈ X) (i : ℕ) :
      plug L (s 1) (kShift M ∘ z) i ∈ board X := by
    by_cases t : i ∈ L
    · rw [Width.moving t]
      exact .inl rfl
    exact .inr ⟨_,w i,(if_neg t).symm⟩
  rcases P with ⟨φ,L⟩|⟨r,L,K⟩
  · have w := d.formulas φ _ (fun i _ => m L x u i)
    rw [mapped h rfl] at w
    exact w
  have w := d.rows r _ _ (fun i _ => ⟨m L x u i,m K y v i⟩)
  rw [mapped h rfl,mapped h rfl] at w
  exact w

theorem encode (a : s 0 ∈ X) {x : ℕ → I} {m : ℕ} (u : ∀ i < m, x i ∈ board X) :
    ∃ (L : List ℕ) (V : List X), ∀ i < m,
      plug L (s 1) (kShift M ∘ listed V) i = x i := by
  classical
  let L := (List.range m).filter fun i => decide (x i = s 1)
  have t (i) (b : i < m) : i ∈ L ↔ x i = s 1 := by
    simp only [L,List.mem_filter,List.mem_range,b,true_and,decide_eq_true_eq]
  have w (i : ℕ) : ∃ p ∈ X, i < m → x i ≠ s 1 → kShift M p = x i := by
    by_cases b : i < m ∧ x i ≠ s 1
    · obtain ⟨p,l,g⟩ := (u _ b.1).resolve_left b.2
      exact ⟨p,l,fun _ _ => g⟩
    exact ⟨_,a,fun h j => (b ⟨h,j⟩).elim⟩
  choose y l g using w
  obtain ⟨V,e⟩ := segment (n:=m) (fun i _ => l i)
  refine ⟨L,V,fun i b => ?_⟩
  by_cases q : i ∈ L
  · exact (Width.moving q).trans ((t i b).mp q).symm
  simp only [plug,q,if_false,Function.comp_apply,e i b]
  exact g i b (mt (t i b).mpr q)

theorem diagram (a : s 0 ∈ X) (h : ∀ p, f (kShift M p) = Direct.advance M n p)
    (w : ∀ (P : Probe) (V W : List X),
      truth P (s 1) (kShift M ∘ listed V) (kShift M ∘ listed W) ↔
        truth P (f (s 1)) (Direct.advance M n ∘ listed V) (Direct.advance M n ∘ listed W)) :
    DiagramOn (board X) f := by
  constructor
  · intro φ x u
    obtain ⟨L,V,e⟩ := encode a u
    have t := w (.inl (φ,L)) V V
    simp only [truth,←mapped h rfl] at t
    exact (sat_congr _ e).symm.trans (t.trans (sat_congr _ fun i b => congrArg f (e i b)))
  intro m x y u
  obtain ⟨L,V,e⟩ := encode a (m:=m+1) (x:=x) (fun i t => (u i (Nat.le_of_lt_succ t)).1)
  obtain ⟨K,W,g⟩ := encode a (m:=m+1) (x:=y) (fun i t => (u i (Nat.le_of_lt_succ t)).2)
  have t := w (.inr (m,L,K)) V W
  simp only [truth,←mapped h rfl] at t
  have X' (i) (b : i ≤ m) := e i (Nat.lt_succ_of_le b)
  have Y' (i) (b : i ≤ m) := g i (Nat.lt_succ_of_le b)
  exact (row_congr X' Y').symm.trans (t.trans (row_congr
    (fun i b => congrArg f (X' i b)) (fun i b => congrArg f (Y' i b))))

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.on_two
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.between
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.carries
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.encode
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.diagram

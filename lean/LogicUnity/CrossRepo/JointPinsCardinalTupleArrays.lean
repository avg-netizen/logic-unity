import LogicUnity.CrossRepo.JointPinsCardinalTuple

/-!
# One measure-one set for an entire family of moving slices

A moving entry may follow any curve indexed by the base. With at
most a base-sized family of curves and no independence property,
there is a common measure-one set on which every test stabilizes.
The fixed parameters are arbitrary points of the full iterate.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Traces.Tuple
variable {Y : Set (IterUlt M)} {G : Ω → IterUlt M → IterUlt M}

noncomputable def path (G : Ω → I → I) (L : List Y) (b : Ω) := G b ∘ listed L

def Tails (M : NormalMeasure Ω) (Y : Set (IterUlt M))
    (G : Ω → IterUlt M → IterUlt M) (H : Set Ω) :=
  ∀ (P : Probe) (L K : List Y) (x y : ℕ → IterUlt M) (p : Prop),
    {b | p ↔ test P (path G L b) (path G K b) x y} ∈ M.U →
    ∃ c, ∀ b ∈ H, c < b → (p ↔ test P (path G L b) (path G K b) x y)

theorem tails (h : ¬ IP Ω) (b : #Y ≤ #Ω) (G : Ω → I → I) :
    ∃ H ∈ M.U, Tails M Y G H := by
  classical
  haveI := infinite_base M
  let J := ULift.{u} Probe × List Y × List Y
  have c : #J ≤ #Ω := by
    have v := aleph0_le_mk Ω
    have t := (mk_list_le_max Y).trans (max_le v b)
    have w : #(ULift.{u} Probe) ≤ #Ω := mk_le_aleph0.trans v
    simp only [J,mk_prod,lift_id]
    exact mul_le_of_le v w (mul_le_of_le v t t)
  obtain ⟨e⟩ := c
  choose B m q using fun a : J => homogeneous a.1.down (path G a.2.1) (path G a.2.2) h
  have d := diagonal e m
  refine ⟨_,d,fun P L K x y p r => ?_⟩
  let a : J := (⟨P⟩,L,K)
  let T := {z | test P (path G L z) (path G K z) x y}
  have s' : Approximates (family P (path G L) (path G K)) T :=
    fun _ => ⟨T,⟨x,y,rfl⟩,fun _ _ => Iff.rfl⟩
  obtain ⟨i,w⟩ := q a T s'
  obtain ⟨z,⟨v,g⟩,l⟩ := M.above (M.U.inter_mem (m a) r) i
  have k := (Iff.trans g (w z v l))
  refine ⟨max i (e a),fun z t u => ?_⟩
  exact k.trans (w _ (t a (lt_of_le_of_lt (le_max_right _ _) u))
    (lt_of_le_of_lt (le_max_left _ _) u)).symm

theorem presentation (o : s 0 ∈ Y) (u : ∀ b, Function.LeftInverse (G b) (up M))
    (n : ℕ) (x : ℕ → I) (m : ∀ i, x i ∈ Y ∪ Set.range (up M)) :
    ∃ (J : List ℕ) (L : List Y) (z : ℕ → I), ∀ b i, i < n →
      G b (x i) = merge J (path G L b) z i := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let J := (List.range n).filter fun i => decide (x i ∈ Y)
  let f (i : ℕ) : Y := if h : x i ∈ Y then ⟨x i,h⟩ else ⟨s 0,o⟩
  let L := (List.range n).map f
  refine ⟨J,L,G d ∘ x,fun b i t => ?_⟩
  have v : i ∈ J ↔ x i ∈ Y := by
    simp only [J,List.mem_filter,List.mem_range,t,true_and,decide_eq_true_eq]
  by_cases r : x i ∈ Y
  · rw [merge,if_pos (v.mpr r)]
    have l : listed L i = x i := by
      rw [listed,List.getD_eq_getElem?_getD,List.getElem?_map]
      simp only [L,List.getElem?_map,List.getElem?_range t]
      change (f i).val = x i
      rw [show f i = ⟨x i,r⟩ from dif_pos r]
    exact congrArg (G b) l.symm
  rw [merge,if_neg (mt v.mp r),Function.comp_apply]
  obtain ⟨z,w⟩ := (m i).resolve_left r
  rw [←w,u b z,u d z]

theorem stable (h : ¬ IP Ω) (b : #Y ≤ #Ω) (o : s 0 ∈ Y)
    (u : ∀ b, Function.LeftInverse (G b) (up M))
    (v : ∀ B : Finset I, {b | DiagramOn (B : Set I) (G b)} ∈ M.U) :
    ∃ H ∈ M.U, Stable M H (Y ∪ Set.range (up M)) G := by
  classical
  obtain ⟨H,m,d⟩ := tails h b G
  refine ⟨H,m,?_,?_⟩
  · intro φ x r
    obtain ⟨J,L,z,e⟩ := presentation o u (bd φ) x r
    let B := ((List.range (bd φ)).map x).toFinset
    let P : Probe := .inl (φ,J)
    have q (a) : Sat φ (G a ∘ x) ↔ test P (path G L a) (path G L a) z z :=
      sat_congr φ (e a)
    obtain ⟨c,w⟩ := d P L L z z (Sat φ x)
      (Filter.mem_of_superset (v B) fun a t => (DiagramOn.formulas t φ x (fun i k =>
        List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_range.mpr k)))).trans (q a))
    exact ⟨c,fun a ma l => (w a ma l).trans (q a).symm⟩
  intro n x y t p
  obtain ⟨J,L,z,e⟩ := presentation o u (n+1) x t
  obtain ⟨K,N,r,f⟩ := presentation o u (n+1) y p
  let P : Probe := .inr (n,J,K)
  have q (a) : E n (G a ∘ x) (G a ∘ y) ↔ test P (path G L a) (path G N a) z r :=
    row_congr (fun i k => e a i (Nat.lt_succ_of_le k)) (fun i k => f a i (Nat.lt_succ_of_le k))
  let B := ((List.range (n+1)).map x ++ (List.range (n+1)).map y).toFinset
  have g (i) (k : i ≤ n) : x i ∈ B ∧ y i ∈ B := by
    have a := List.mem_range.mpr (Nat.lt_succ_of_le k)
    exact ⟨List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem a)),
      List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem a))⟩
  obtain ⟨c,w⟩ := d P L N z r (E n x y)
    (Filter.mem_of_superset (v B) fun a l => (DiagramOn.rows l n x y g).trans (q a))
  exact ⟨c,fun a ma l => (w a ma l).trans (q a).symm⟩

end Traces.Tuple

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Tuple.tails
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Tuple.presentation
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Tuple.stable

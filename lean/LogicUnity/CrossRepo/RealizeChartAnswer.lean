import LogicUnity.CrossRepo.RealizeChartInsertion

/-!
# What completion adds to the represented iterate

The map of the actual inherited word answers the raw request.
The entire answer is the inserted interval of names. Each answer
point lies outside the previous represented iterate.
-/

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega FactLogic ImageMover CompletionLos
open TriplesMeasureSeeds
open JointPins (up succ_strict)
open AlgebraBetweenSeedObstruction

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]


local notation "s" => seed (M:=U)
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppRibbonCopy RealizeQiSource RealizeOrbitRows
universe w
namespace Representation
variable (D : Representation U Y) (E : EmbeddingAlgebra.{0,w} ℕ)
  (C : ComposeLaws E) (j : E.A)
open RawBLPWellFormed RawCallOrder RealizeQiTrace
open AppSemanticCompletion AppMixedSuffix
open RealizeQiProcess (rowCode inputs)
open ReflectionCompletion

local notation "L" => D.onComposition E C
local notation "A" => D.onAlgebra E
variable {P Q : Pat} {T : Deck} {n : ℕ}
open RawOrderedCopy

theorem promote (h : Realized C j P T) : Realized L j P T := by
  refine ⟨h.valid,?_,?_⟩
  · rw [D.chart]
    exact D.incl.mono.comp ((seed_strictMono U).comp h.mono)
  let f := D.into ∘ seed (M:=U)
  have a (r : Row × ℕ) (b : E.A)
      (t : RowActs E b (r.1.map (interpret C j T).1) r.2) :
      RowActs A b (r.1.map (f ∘ (interpret C j T).1)) r.2 := by
    rw [←List.map_map]
    obtain ⟨⟨s₀,c⟩,step⟩ := t
    refine ⟨⟨by rwa [List.length_map],?_⟩,?_⟩
    · rw [List.getElem_map]
      exact congrArg f c
    · intro i u
      rw [List.length_map] at u
      rw [List.getElem_map (f:=f),List.getElem_map (f:=f),←step i u]
      exact D.along (E.act_strictMono b) _
  have z : (interpret L j T).2 = (interpret C j T).2 :=
    List.map_congr_left fun w _ => D.eval_eq E C j w
  rw [z,D.chart]
  exact List.Forall₂.imp (fun r b t => a r b t) h.rows

theorem chart_action (h : Realized C j P T) (i : ℕ) :
    (interpret L j T).1 i = D.includeOld h.mono (s i) := by rw [D.chart,D.axis];rfl

theorem actual_request (h : Realized C j P T) (i : n < P.length)
    (suit : suitable P[n].1 = true) (nonempty : requests P n ≠ []) :
    let θ := (interpret L j T).1
    ReqAt (P[n].1.map θ) P[n].2 ((inputs P n).map θ) := by
  intro θ
  have m : StrictMono θ := (D.promote E C j h).mono
  have row := h.valid.rows n i
  obtain ⟨sz,l2⟩ := suitable_size row suit
  obtain ⟨_,hi,lo,_⟩ := gap_bounds row suit
  have ord : Increasing (inputs P n) ∧ ∀ k ∈ inputs P n, gapLo P[n] < k ∧ k < gapHi P[n] := by
    rw [inputs,requests,List.getD_eq_getElem _ _ i]
    exact inserted_sort h.valid (by omega)
  refine ⟨?_,List.pairwise_map.mpr (ord.1.imp fun l => m l),?_⟩
  · intro e
    have b := congrArg List.length e
    simp only [inputs,List.length_map,List.length_insertionSort,List.length_nil] at b
    exact nonempty (List.length_eq_zero_iff.mp b)
  · intro u hu
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,c⟩ := ord.2 k hk
    rw [←List.map_take,←List.map_drop]
    constructor
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact m ((lo a ha).trans_lt b)
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      have d := le_of_mem_drop row.increasing (n:=P[n].2) (by omega) ha
      rw [gapHi,List.getD_eq_getElem _ _ (by omega)] at c
      exact m (c.trans_le d)

theorem actual_names (h : Realized C j P T) (i : n < P.length) (nonempty : requests P n ≠ []) :
    let θ := (interpret L j T).1
    let ψ := (interpret L j (RealizeQiTrace.complete P T n)).1
    let f := D.onMap E (eval C j (rowCode T n))
    (List.range' (n+2) (requests P n).length).map ψ = ((inputs P n).map θ).map f := by
  intro θ ψ f
  have g : n < T.2.length := by rw [h.length];exact i
  have d : (requests P n).length ≠ 0 := fun e => nonempty (List.length_eq_zero_iff.mp e)
  have e : (interpret L j T).2[n]? = some (eval (E:=E) C j (rowCode T n)) := by
    simp only [interpret,List.getElem?_map,List.getElem?_eq_getElem g,Option.map_some,
      D.eval_eq,rowCode,List.getD_eq_getElem _ _ g]
    rfl
  have z : ψ = compPts θ (n+1) (requests P n).length (((inputs P n).map θ).map f) := by
    unfold ψ
    rw [RealizeQiTrace.complete,fill_eq]
    simp only [compData,List.length_insertionSort,if_neg d,Nat.add_sub_cancel,e]
    rfl
  rw [z]
  have sz : (((inputs P n).map θ).map f).length = (requests P n).length := by simp [inputs]
  exact (compPts_range sz _ le_rfl).trans (by rw [←sz,List.take_length])

theorem actual (h : Realized C j P T) (i : n < P.length)
    (suit : suitable P[n].1 = true) (nonempty : requests P n ≠ []) :
    let θ := (interpret L j T).1
    let ψ := (interpret L j (RealizeQiTrace.complete P T n)).1
    let f := D.onMap E (eval C j (rowCode T n))
    let us := (inputs P n).map θ
    ReqAt (P[n].1.map θ) P[n].2 us ∧ Answered f (θ (n+2)) (P[n].1.map θ) P[n].2 us ∧
    us.map f = (List.range' (n+2) (requests P n).length).map ψ ∧
    ∀ y ∈ us.map f, y ∉ Set.range (D.includeOld h.mono) := by
  intro θ ψ f us
  have q := D.actual_request E C j h i suit nonempty
  have names := D.actual_names E C j h i nonempty
  refine ⟨q,D.respond E C j (D.promote E C j h) i suit q,names.symm,?_⟩
  intro y hy
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (names.symm ▸ hy :
    y ∈ (List.range' (n+2) (requests P n).length).map ψ)
  have b := List.mem_range'.mp hk
  rw [D.chart_action E C j (h.complete i suit).1]
  intro a
  have g := (D.completion_range h i suit).2 _ |>.mp a
  have m := g k (by rw [slots_seed];simp)
  omega


end Representation
end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.Representation.promote
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.actual_request
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.actual_names
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.actual

import LogicUnity.CrossRepo.RealizeAllAnswers

/-! # Every inherited row, with arbitrary requests in the new well-order -/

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

theorem eval_eq (w : Code) : eval L j w = eval C j w := by
  induction w with
  | gen => rfl
  | app x y h g => rw [eval,h,g];rfl
  | comp x y h g => rw [eval,h,g];rfl

theorem chart (T : Deck) :
    (interpret L j T).1 = D.into ∘ (seed (M:=U) ∘ (interpret C j T).1) := by
  funext i
  simp only [interpret,Function.comp_apply,pin,D.eval_eq]
  rfl

theorem initial_chart (P : Pat) :
    (interpret L j (source P)).1 = D.observe E j ∘ seed (M:=U) := by
  rw [D.chart,source_eq]
  exact funext fun i => (D.bridge_eq E j i).symm

theorem cert (h : Realized L j P T) :
    ReflectionCertificates.Cert (imageSystem Y).toSys P (interpret L j T).1 := by
  have m := h.mono
  let f := (interpret C j T).1
  have low : StrictMono f := by
    rw [D.chart] at m
    exact fun _ _ a => (seed_strictMono U).lt_iff_lt.mp (D.incl.mono.lt_iff_lt.mp (m a))
  refine ⟨fun _ _ l _ => m l,?_⟩
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have row := h.valid.rows i hi
  rw [D.chart,←List.map_map,←List.map_map]
  exact (D.incl.facts _ _).mpr (seed_fact (List.pairwise_map.mpr
    (row.increasing.imp fun h => low h)) row.step_pos (by
      rw [List.length_map];have := row.step_fits;omega))

theorem acts (h : Realized L j P T) (i : n < P.length) :
    RowActs A (eval (E:=E) C j (rowCode T n)) (P[n].1.map (interpret L j T).1) P[n].2 := by
  have l : n < T.2.length := by rw [h.length];exact i
  have g : n < (interpret L j T).2.length := by simp [interpret,l]
  have r := h.rows.get i g
  change RowActs A ((T.2.map (eval L j))[n]'g) _ _ at r
  rw [List.getElem_map,D.eval_eq] at r
  rw [rowCode,List.getD_eq_getElem _ _ l]
  exact r

theorem respond (h : Realized L j P T) (i : n < P.length)
    (suit : suitable P[n].1 = true) {us : List Y}
    (req : ReqAt (P[n].1.map (interpret L j T).1) P[n].2 us) :
    Answered (D.onMap E (eval C j (rowCode T n))) ((interpret L j T).1 (n+2))
      (P[n].1.map (interpret L j T).1) P[n].2 us := by
  let θ := (interpret L j T).1
  have r := D.acts E C j h i
  have row := h.valid.rows n i
  obtain ⟨sz,l2⟩ := suitable_size row suit
  have inc : (P[n].1.map θ).Pairwise (· < ·) :=
    List.pairwise_map.mpr (row.increasing.imp fun a => h.mono a)
  have len : (P[n].1.map θ).length = 2*P[n].2+1 := by rw [List.length_map,sz]
  have named : ∃ b, (P[n].1.map θ)[1]? = some (D.into (s b)) := by
    rw [List.getElem?_eq_getElem (by omega),List.getElem_map]
    exact ⟨_,rfl⟩
  have v := D.all_answers E r inc ⟨len,l2⟩ named req
  have im := image_last r len (by omega)
  rw [←r.1.choose_spec,List.getElem_map] at im
  have eq : P[n].1[2*P[n].2]'(by omega) = n+2 := by
    have q := row.next
    rw [fromEnd,List.getD_eq_getElem _ _ (by omega)] at q
    simpa only [sz,Nat.add_sub_cancel] using q
  rw [eq] at im
  rw [im]
  exact v

theorem any_walk (v : Valid P) {ms : List ℕ} (run : walk rawStep P ms = some Q) :
    let W := trace P (source P) ms
    let θ := (interpret L j W).1
    Realized L j Q W ∧ ReflectionCertificates.Cert (imageSystem Y).toSys Q θ ∧
    ∀ (k : ℕ) (i : k < Q.length), suitable Q[k].1 = true →
      ∀ us, ReqAt (Q[k].1.map θ) Q[k].2 us →
      Answered (D.onMap E (eval C j (rowCode W k))) (θ (k+2)) (Q[k].1.map θ) Q[k].2 us := by
  have h := walk_all L j v run
  exact ⟨h,D.cert E C j h,fun _ i a _ b => D.respond E C j h i a b⟩


end Representation
end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.Representation.eval_eq
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.chart
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.initial_chart
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.cert
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.acts
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.respond
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.any_walk

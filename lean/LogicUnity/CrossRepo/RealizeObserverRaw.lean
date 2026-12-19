import LogicUnity.CrossRepo.RealizeObserverTapes

/-!
# The witness formulation with no assigned table numbers

Raw requirements can be asked using ultrafilters alone. Declare all
names nonidentity, compare by absorption, and test the lifted words.
Recovering the levels is a theorem about these requirements.
-/

namespace LogicUnity.CrossRepo.RealizeObservers

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

open Proofs.III25 RealizeLaverLimit

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

variable (H : Leveled)
local notation "W" => eval C j
open RealizeRestriction (old seen)

variable {P Q R : Ultrafilter Stack} {x y z : Y}


open RealizeTapeRecognition (Admitted read)
open RealizeOrbitTapes (OrbitTape)
open RealizeTapeSupply (Supply)
open LaverDoughertyJech
variable {G : Pat} {xs : List ℕ} {π θ : ℕ → Ultrafilter Stack}

def proper (P : Ultrafilter Stack) := FreeIdem P ∧ lim P profile ≠ top

def namesOf (G : Pat) (π : ℕ → Ultrafilter Stack) := (List.range (G.length+2)).map π

def Holds (G : Pat) (π : ℕ → Ultrafilter Stack) :=
  Valid G ∧ (∀ i, proper (π i)) ∧ (namesOf G π).Pairwise Before ∧
    ∀ r ∈ G, ∃ c, RowTest c (r.1.map π) r.2

def Traversed (G : Pat) (π : ℕ → Ultrafilter Stack) :=
  Holds G π ∧ ∃ c, RowTest c (namesOf G π) 1

theorem proper_iff : proper P ↔ Finite P := by
  refine ⟨fun h => (finite_iff h.1).mpr h.2,fun h => ?_⟩
  have f : FreeIdem P := by obtain ⟨n,t⟩ := h; exact t.1
  exact ⟨f,(finite_iff f).mp h⟩

theorem replace_row (c : Code) (l : ℕ) (ys : List ℕ)
    (h : ∀ i ∈ ys, Same (π i) (θ i)) :
    RowTest c (ys.map π) l ↔ RowTest c (ys.map θ) l := by
  have e : (ys.map π).length = (ys.map θ).length := by simp
  have a (m : 0 < (ys.map π).length) (n : 0 < (ys.map θ).length) :
      FirstMove c (ys.map π)[0] ↔ FirstMove c (ys.map θ)[0] := by
    rw [List.getElem_map,List.getElem_map]
    have d := h _ (List.getElem_mem (show 0 < ys.length by simpa using m))
    unfold Same at d
    simp only [FirstMove,Before,Same,lift_profile,d]
  have b (i : ℕ) (m : i+l < (ys.map π).length) (n : i+l < (ys.map θ).length) :
      Same (liftList c ((ys.map π)[i]'(by omega))) (ys.map π)[i+l] ↔
        Same (liftList c ((ys.map θ)[i]'(by omega))) (ys.map θ)[i+l] := by
    simp only [List.getElem_map,Same,lift_profile]
    rw [List.length_map] at m
    rw [show lim (π ys[i]) profile = _ from h _ (List.getElem_mem (by omega)),
      show lim (π ys[i+l]) profile = _ from h _ (List.getElem_mem m)]
  constructor
  · rintro ⟨⟨m,p⟩,q⟩
    exact ⟨⟨by omega,(a m (by omega)).mp p⟩,fun i u => (b i (by omega) u).mp (q i (by omega))⟩
  rintro ⟨⟨m,p⟩,q⟩
  exact ⟨⟨by omega,(a (by omega) m).mpr p⟩,fun i u => (b i u (by omega)).mpr (q i (by omega))⟩

def positions (G : Pat) (d : ℕ → ℕ) := (List.range (G.length+2)).map d

theorem positions_read (h : xs.length = G.length+2) : positions G (read xs) = xs := by
  unfold positions
  apply List.ext_getElem (by simp [h])
  intro i l t
  rw [List.getElem_map,List.getElem_range,RealizeTapeRecognition.read,List.getD_eq_getElem _ _ t]

variable {d : ℕ → ℕ}

theorem addressed (u : ∀ i, AtMark (π i) (d i)) (z : SystemOfNames θ) :
    Holds G π ↔ Realizes θ G (positions G d) := by
  have inc : (namesOf G π).Pairwise Before ↔ (positions G d).Pairwise (· < ·) := by
    rw [namesOf,positions,List.pairwise_map,List.pairwise_map]
    exact ⟨fun h => h.imp fun {i j} => (atmark_before (u i) (u j)).mp,
      fun h => h.imp fun {i j} => (atmark_before (u i) (u j)).mpr⟩
  have f : ∀ i, proper (π i) := fun i => proper_iff.mpr ⟨_,u i⟩
  have len : (positions G d).length = G.length+2 := by simp [positions]
  simp only [Holds,Realizes,inc,increasing z,f,len,true_and,implies_true]
  refine and_congr_right fun v => and_congr_right fun _ => ?_
  refine forall₂_congr fun r m => exists_congr fun c => replace_row _ _ _ ?_
  intro i e
  have b := AppMixedSuffix.valid_bounded v r m i e
  unfold Same
  rw [Function.comp_apply,(u i).2,(z _).2,RealizeTapeRecognition.read,
    positions,List.getD_eq_getElem _ _ (by simp;omega),List.getElem_map,List.getElem_range]

theorem traversal (u : ∀ i, AtMark (π i) (d i)) (z : SystemOfNames θ) :
    Traversed G π ↔ Common θ G (positions G d) := by
  rw [Traversed,Common,addressed u z,positions,List.map_map,namesOf]
  refine and_congr_right fun _ => exists_congr fun c => replace_row _ _ _ ?_
  intro i _
  exact (u i).2.trans (z _).2.symm

theorem realization (G : Pat) : (∃ π, Holds G π) ↔ ∃ xs, Admitted G xs := by
  obtain ⟨θ,z⟩ := system_exists
  constructor
  · rintro ⟨π,h⟩
    choose d u using (show ∀ i, ∃ n, AtMark (π i) n from fun i => proper_iff.mp (h.2.1 i))
    exact ⟨_,(admit z).mp ((addressed u z).mp h)⟩
  rintro ⟨xs,a⟩
  have u (i) : AtMark ((θ ∘ read xs) i) (read xs i) := z _
  refine ⟨_,(addressed u z).mpr ?_⟩
  rw [positions_read a.length,admit z]
  exact a

theorem orbit_realization (G : Pat) : (∃ π, Traversed G π) ↔ ∃ xs, OrbitTape G xs := by
  obtain ⟨θ,z⟩ := system_exists
  constructor
  · rintro ⟨π,h⟩
    choose d u using (show ∀ i, ∃ n, AtMark (π i) n from fun i => proper_iff.mp (h.1.2.1 i))
    exact ⟨_,(common_iff z).mp ((traversal u z).mp h)⟩
  rintro ⟨xs,a⟩
  have u (i) : AtMark ((θ ∘ read xs) i) (read xs i) := z _
  refine ⟨_,(traversal u z).mpr ?_⟩
  rw [positions_read a.1.length,common_iff z]
  exact a

theorem names_supply : (∀ G, Valid G → ∃ π, Holds G π) ↔ Supply := by
  simp only [realization,←RealizeTapeSupply.admission_iff,RealizeTapeSupply.Admission]

theorem names_F : (∀ G, Valid G → ∃ π, Traversed G π) ↔ FTotal := by
  simp only [orbit_realization,RealizeOrbitTapes.all_valid]

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.proper_iff
#print axioms LogicUnity.CrossRepo.RealizeObservers.replace_row
#print axioms LogicUnity.CrossRepo.RealizeObservers.addressed
#print axioms LogicUnity.CrossRepo.RealizeObservers.traversal
#print axioms LogicUnity.CrossRepo.RealizeObservers.realization
#print axioms LogicUnity.CrossRepo.RealizeObservers.orbit_realization
#print axioms LogicUnity.CrossRepo.RealizeObservers.names_supply
#print axioms LogicUnity.CrossRepo.RealizeObservers.names_F

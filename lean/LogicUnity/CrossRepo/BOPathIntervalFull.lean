import LogicUnity.CrossRepo.BOPathIntervalHeight
import LogicUnity.CrossRepo.JointPinsFullDemandReduction

/-!
# Costs of consecutive blocks in a full positive image demand
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}

open Projection (calls rank_le_calls)
open JointPinsFullDemandReduction
open SubtleOmega (imageSystem)

abbrev Full := ∀ k, ∃ v : Fin (k+1) → O, RealizesFact (FullFactDemand k) v
variable {s : ℕ} {v : Fin (n+1) → O}

theorem initial (hv : RealizesFact (FullFactDemand n) v) (h : k ≤ n) :
    RealizesFact (FullFactDemand k)
      (fun i : Fin (k+1) => v (i.castLE (Nat.succ_le_succ h))) := by
  let f : Fin (k+1) → Fin (n+1) := Fin.castLE (Nat.succ_le_succ h)
  have mf : StrictMono f := fun _ _ t => t
  refine ⟨hv.1.comp mf, fun r hr => ?_⟩
  obtain ⟨hp, hl, hd⟩ := mem_fullFactDemand_iff.mp hr
  have hr' : (r.1.map f,r.2) ∈ FullFactDemand n :=
    mem_fullFactDemand_iff.mpr ⟨List.pairwise_map.mpr (hp.imp fun t => mf t),
      hl, by simpa using hd⟩
  simpa [List.map_map, f, Function.comp_def] using hv.2 _ hr'

def slot (s n i : ℕ) : Fin (n+1) := ⟨min n (s+i),by omega⟩

theorem segment_cert (hv : RealizesFact (FullFactDemand n) v) (w : Valid P)
    (h : s+P.length+1 ≤ n) :
    Cert (imageSystem O).toSys P (v ∘ slot s n) := by
  have inc {i j : ℕ} (d : i<j) (t : j ≤ P.length + 1) : slot s n i < slot s n j := by
    simp only [Fin.lt_def, slot]
    omega
  constructor
  · exact fun i j d t => hv.1 (inc d t)
  · intro r hr
    obtain ⟨i,j,rfl⟩ := List.getElem_of_mem hr
    have tag := w.rows i j
    have hreq : (P[i].1.map (slot s n),P[i].2) ∈ FullFactDemand n := by
      refine mem_fullFactDemand_iff.mpr ⟨List.pairwise_map.mpr ?_, tag.step_pos, ?_⟩
      · refine tag.increasing.imp_of_mem (fun _ hy e => inc e ?_)
        exact (tag.entry_le hy).trans (by omega)
      · simp only [List.length_map]
        have := tag.step_fits
        omega
    have hf := hv.2 _ hreq
    simp only [List.map_map] at hf
    exact hf

theorem full_cost (t : Full) (w : Valid P) (k : ℕ) :
    fullFactTop t k + 1 + calls P ≤ fullFactTop t (k+P.length+2) := by
  let n := k+P.length+2
  obtain ⟨v,hv,eq⟩ := (fullFactTop_spec t n).1
  have d : k ≤ n := by unfold n; omega
  let i := (Fin.last k).castLE (Nat.succ_le_succ d)
  have h : fullFactTop t k ≤ v i := (fullFactTop_spec t k).2 _ (initial hv d)
  have l : v i < (v ∘ slot (k+1) n) 0 := by
    apply hv.1
    simp only [Fin.lt_def, i, Fin.val_castLE, Fin.val_last, slot, n]
    omega
  have q := interval_calls (T:=imageSystem O) w (segment_cert hv w (s:=k+1) (by unfold n; omega)) (h.trans_lt l)
  exact q.trans ((hv.1.monotone (Fin.le_last _)).trans_eq eq)


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.initial
#print axioms LogicUnity.CrossRepo.BOPath.Interval.segment_cert
#print axioms LogicUnity.CrossRepo.BOPath.Interval.full_cost

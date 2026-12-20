import LogicUnity.CrossRepo.BOPathIntervalInside

/-!
# Full finite demands in arbitrary ordinal image systems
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

variable {v : Fin (n+1) → O} {s : ℕ}

def Displays (T : ImageSys O) {n : ℕ} (v : Fin (n+1) → O) : Prop :=
  StrictMono v ∧ ∀ r ∈ FullFactDemand n, T.Fact (r.1.map v) r.2

theorem Displays.select (d : Displays T v) {f : Fin (k+1) → Fin (n+1)} (u : StrictMono f) :
    Displays T (v ∘ f) := by
  refine ⟨d.1.comp u, fun r hr => ?_⟩
  obtain ⟨p,q,t⟩ := mem_fullFactDemand_iff.mp hr
  have z : (r.1.map f,r.2) ∈ FullFactDemand n :=
    mem_fullFactDemand_iff.mpr ⟨List.pairwise_map.mpr (p.imp fun b => u b),
      q, by simpa using t⟩
  simpa only [List.map_map] using d.2 _ z

theorem Displays.translate (d : Displays T v) (h : ∀ i, a < v i) :
    Displays (imageTail T a) (down a ∘ v) := by
  have e : up a ∘ down a ∘ v=v := funext fun i=>raise (h i)
  constructor
  · have k : StrictMono (up a ∘ down a ∘ v) := by rw [e];exact d.1
    exact fun _ _ l => (strict a).lt_iff_lt.mp (k l)
  · intro r t
    change T.Fact ((r.1.map (down a ∘ v)).map (up a)) _
    rw [List.map_map,e]
    exact d.2 r t

theorem Displays.cert (hv : Displays T v) (w : Valid P)
    (h : s+P.length+1 ≤ n) :
    Cert T.toSys P (v ∘ slot s n) := by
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

def RealizesTop (k : ℕ) (x : O) : Prop :=
  ∃ (T : ImageSys O) (v : Fin (k+1) → O), Inside T.Fact ∧ Displays T v ∧ v (Fin.last k)=x

def Feasible := ∀ k, ∃ x, RealizesTop k x

theorem Full.feasible (t : Full) : Feasible := by
  intro k
  obtain ⟨w,p⟩ := t k
  exact ⟨_,imageSystem O,w,native_inside,p,rfl⟩

theorem Feasible.certificate (t : Feasible) (w : Valid P) :
    ∃ (T : ImageSys O) (θ : ℕ → O), Inside T.Fact ∧ Cert T.toSys P θ := by
  obtain ⟨_,T,v,h,u,_⟩ := t (P.length+1)
  exact ⟨T,_,h,u.cert w (s:=0) (by omega)⟩


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Displays.select
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Displays.translate
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Displays.cert
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Full.feasible
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Feasible.certificate

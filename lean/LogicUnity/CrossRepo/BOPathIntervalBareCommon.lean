import LogicUnity.CrossRepo.BOPathIntervalBareAssembly

/-!
# A single countable cofinal family of finite displays suffices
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

namespace Bare

variable (t : Available)

def Late (T : ImageSys O) (b : O) :=
  ∀ n, ∀ x<b, ∃ y<b, BoundedAt T y ∧
    ∃ v : Fin (n+1) → O, Displays T v ∧ ∀ i, x < v i ∧ v i ≤ y

theorem late : ∃ T, Supported T (stage t) ∧ Late T (stage t) := by
  choose A p using fits_width t
  let B := blocks t A (fun i=>(p i).1)
  refine ⟨B.joined,?_,?_⟩
  · rintro xs l ⟨i,w,_⟩ x m
    exact (w x m).2.trans_lt (start_lt t (i+1))
  intro n x u
  obtain ⟨j,w⟩ := Ordinal.lt_iSup_iff.mp u
  let i := max j n
  have l : x < B.base i := w.trans_le ((start_strict t).monotone (le_max_left ..))
  obtain ⟨_,v,d,g⟩ := (p i).first (le_max_right j n)
  have e : up (B.base i) (v (Fin.last n)) ≤ start t (i+1) := by
    rw [start]
    exact (strict _).monotone g
  refine ⟨_,start_lt t (i+1),?_,_,B.display i d e,?_⟩
  · intro xs top m h F y
    obtain ⟨f,q,k⟩ := B.reflect _ _ _ h _ y
    exact ⟨f,fun z p=>q z p i,k⟩
  · intro r
    exact ⟨l.trans (above ..),((strict _).monotone (d.1.monotone (Fin.le_last _))).trans e⟩

theorem Local.available (h : Local T a) : Available := by
  intro n
  obtain ⟨_,_,_,v,d,_⟩ := h n
  exact ⟨T,v,d⟩

theorem countable_iff : Available ↔
    ∃ a<ω₁, ∃ T, Supported T a ∧ 0<a ∧ Late T a := by
  constructor
  · intro s
    obtain ⟨U,h,d⟩ := late s
    exact ⟨_,countable s,U,h,zero_lt_one.trans (above_one s),d⟩
  · rintro ⟨_,_,U,_,v,h⟩ n
    obtain ⟨_,_,_,u,d,_⟩ := h n _ v
    exact ⟨U,u,d⟩

theorem Late.cert (h : Late T a) (l : x<a) (w : Valid P) :
    ∃ θ : ℕ → O, Cert T.toSys P θ ∧ ∀ i,x<θ i ∧ θ i<a := by
  obtain ⟨_,b,_,_,d,k⟩ := h (P.length+1) _ l
  exact ⟨_,d.cert w (s:=0) (by omega),fun i=>⟨(k _).1,(k _).2.trans_lt b⟩⟩

end Bare


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.late
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.Local.available
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.countable_iff
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.Late.cert

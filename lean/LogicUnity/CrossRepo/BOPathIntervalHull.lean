import LogicUnity.CrossRepo.BOPathIntervalOptimal
import LogicUnity.CrossRepo.ImageInvarianceHull

/-!
# Countable closure under prescribed reflection and completion answers
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}


namespace Restriction
variable {X : Set O} {F : Finset O} {f g : O → O}

def Response (T : ImageSys O) (K : O → O → Prop) (xs : List O) (top : O) (l : ℕ) (F : Finset O)
    (f : O → O) : Prop :=
  (∀ y∈F, K top (f y)) ∧
  (∀ y∈F, ∀ z∈F, y < z → f y < f z) ∧
  (∀ y∈F, (∀ z∈xs, y < z) → f y=y) ∧
  (∀ i a b, xs[i]?=some a → xs[i+l]?=some b → b∈F → f b=a) ∧
  (∀ ys m, T.Fact ys m → (∀ y∈ys, y∈F) → T.Fact (ys.map f) m)

def Answer (T : ImageSys O) (xs : List O) (l : ℕ) (us ys : List O) : Prop :=
  ys.length = us.length ∧ ys.Pairwise (· < ·) ∧
  (∀ y∈ys, (∀ x∈xs.dropLast, x < y) ∧ (∀ x∈xs.drop (2*l), y < x)) ∧
  (∀ k, k < us.length →
    T.Fact (xs.take l ++ us.take (k+1) ++ (xs.drop l).dropLast ++ ys.take (k+1)) (l+k+1)) ∧
  T.Fact (xs.take l ++ us ++ (xs.drop l).dropLast ++ ys ++ xs.drop (2*l)) (l+us.length)

structure Closed (T : ImageSys O) (K : O → O → Prop) (X : Set O) : Prop where
  reflect : ∀ xs a l F, (∀ x∈xs,x∈X) → a∈X → (∀ y∈F,y∈X) →
    (∃ f, Response T K xs a l F f) → ∃ f, Response T K xs a l F f ∧ ∀ y∈F, f y∈X
  image : ∀ xs l us, (∀ x∈xs,x∈X) → (∀ y∈us,y∈X) →
    ImageAt T.toSys xs l us → ∃ ys, Answer T xs l us ys ∧ ∀ y∈ys, y∈X

noncomputable def ops (T : ImageSys O) (K : O → O → Prop) (l : ℕ) (xs us zs : List O) : List O := by
  classical
  let a := zs.headD 0
  exact (if r : ∃ f, Response T K xs a l us.toFinset f then us.map r.choose else []) ++
    (if k : ImageAt T.toSys xs l us then k.choose else [])

theorem hull (T : ImageSys O) (K : O → O → Prop) (p : X.Countable) :
    ∃ Y : Set O, X⊆Y ∧ Y.Countable ∧ Closed T K Y := by
  classical
  obtain ⟨Y,d,c,h⟩ := ImageInvariance.hull (ops T K) p
  refine ⟨Y,d,c,?_,?_⟩
  · intro xs a l F u v w k
    let t := F.toList
    have q : ∃ f, Response T K xs a l t.toFinset f := by simpa [t] using k
    refine ⟨q.choose,by simpa [t] using q.choose_spec,?_⟩
    intro y e
    apply h l xs t [a] u (by simpa [t]) (by simpa)
    simp only [ops,List.headD_cons,dif_pos q]
    exact List.mem_append_left _ (List.mem_map_of_mem (by simpa [t] using e))
  · intro xs l us u v k
    refine ⟨k.choose,k.choose_spec,?_⟩
    intro y e
    apply h l xs us [] u v (by simp)
    simp only [ops,dif_pos k]
    exact List.mem_append_right _ e
end Restriction


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Restriction.hull

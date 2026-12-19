import LogicUnity.CrossRepo.RealizeQiWalk

/-!
# Every seeded request on an acted suitable row has its literal image answer

This includes the exceptional length-six intermediate list. All facts
are proved in the completion system, including the strict roof bounds.
-/

namespace LogicUnity.CrossRepo.RealizeSeedAnswer

open LogicUnity.TrackA LaverFBridge AppSemanticCompletion
open TriplesMeasureSeeds SubtleOmega CompletionLos ImageMover RealizeDyadicLift

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}

local notation "s" => seed (M:=U)
local notation "Fct" => SubtleOmega.Fact

def Seeded (xs : List (IterUlt U)) := ∀ x ∈ xs, ∃ i, x = s i

variable {xs us : List (IterUlt U)}

omit [WellFoundedLT Ω] in
theorem Seeded.append (a : Seeded xs) (b : Seeded us) : Seeded (xs ++ us) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (a x) (b x)

omit [WellFoundedLT Ω] in
theorem Seeded.take (a : Seeded xs) (k : ℕ) : Seeded (xs.take k) :=
  fun x hx => a x (List.mem_of_mem_take hx)

omit [WellFoundedLT Ω] in
theorem Seeded.image (a : Seeded xs) {f : ℕ → ℕ} (m : StrictMono f) :
    Seeded (xs.map (shift U f m)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,rfl⟩ := a y hy
  exact ⟨_,shift_seed U _ _ _⟩

theorem Seeded.fact (a : Seeded xs) (inc : xs.Pairwise (· < ·)) {l : ℕ} (pos : 0 < l)
    (len : l < xs.length) : Fct xs l := by
  let inv := Function.invFun (seed (M:=U))
  have e : (xs.map inv).map (seed (M:=U)) = xs := by
    rw [List.map_map]
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id ..)
    intro x hx
    obtain ⟨i,rfl⟩ := a _ hx
    exact congrArg (seed (M:=U)) (Function.leftInverse_invFun (seed_strictMono U).injective i)
  have m : (xs.map inv).Pairwise (· < ·) := by
    have e' : ((xs.map inv).map (seed (M:=U))).Pairwise (· < ·) := e.symm ▸ inc
    exact (List.pairwise_map.mp e').imp fun h => (seed_strictMono U).lt_iff_lt.mp h
  exact e ▸ seed_fact (M:=U) m pos (by simpa using len)

def Answered (f : IterUlt U → IterUlt U) (z : IterUlt U)
    (xs : List (IterUlt U)) (l : ℕ) (us : List (IterUlt U)) :=
  Answer (BelowR Fct z) xs l us (us.map f) ∧
  Fct (fList xs us (us.map f) l) (l + us.length)

theorem seed_answer {f : ℕ → ℕ} (m : StrictMono f) {κ : IterUlt U}
    (J : MoverI (shift U f m) κ)
    {A : List (IterUlt U)} (hd : A.head? = some κ) (inc : A.Pairwise (· < ·))
    (lt : ∀ a ∈ A, a < shift U f m κ) (sa : Seeded A) (su : Seeded us)
    (req : ReqAt (A ++ (A.map (shift U f m) ++ [shift U f m (shift U f m κ)])) A.length us) :
    let j := shift U f m
    Answered j (j (j κ)) (A ++ (A.map j ++ [j (j κ)])) A.length us := by
  let j := shift U f m
  let c := j (j κ)
  have ne : A ≠ [] := fun h => by rw [h] at hd; cases hd
  have pos := List.length_pos_iff.mpr ne
  have cr := kappa_mem J hd inc lt
  have hdl : (A ++ (A.map j ++ [c])).dropLast = A ++ A.map j := by
    rw [←List.append_assoc,List.dropLast_concat]
  have htake : (A ++ (A.map j ++ [c])).take A.length = A := by simp
  have hdrop : (A ++ (A.map j ++ [c])).drop A.length = A.map j ++ [c] := by simp
  have hdrop2 : (A ++ (A.map j ++ [c])).drop (2*A.length) = [c] := by
    rw [two_mul,←List.drop_drop,hdrop]
    simp
  obtain ⟨_,ord,bin⟩ := req
  change ∀ u ∈ us, (∀ x ∈ (A ++ (A.map j ++ [c])).take A.length, x < u) ∧
    ∀ x ∈ (A ++ (A.map j ++ [c])).drop A.length, u < x at bin
  rw [htake,hdrop] at bin
  have ub (u) (hu : u ∈ us) : u < j κ :=
    (bin u hu).2 _ (List.mem_append_left _ (List.mem_map_of_mem cr))
  have bigger (n : ℕ) :
      (A ++ us.take n).head? = some κ ∧ (A ++ us.take n).Pairwise (· < ·) ∧
      ∀ a ∈ A ++ us.take n, a < j κ := by
    refine ⟨by rw [List.head?_append_of_ne_nil]; exact hd; exact ne,List.pairwise_append.mpr
      ⟨inc,ord.sublist (List.take_sublist ..),fun a ha u hu => (bin u (List.mem_of_mem_take hu)).1 a ha⟩,?_⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (lt x) (fun h => ub x (List.mem_of_mem_take h))
  change Answered j c (A ++ (A.map j ++ [c])) A.length us
  refine ⟨⟨by simp,List.pairwise_map.mpr (ord.imp fun h => J.mono h),?_,?_⟩,?_⟩
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    rw [hdl,hdrop2]
    refine ⟨fun x hx => ?_,fun x hx => ?_⟩
    · rcases List.mem_append.mp hx with h|h
      · exact (lt x h).trans (J.mono ((bin u hu).1 _ cr))
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
        exact J.mono ((bin u hu).1 a ha)
    · rw [List.mem_singleton] at hx
      rw [hx]
      exact J.mono (ub u hu)
  · intro k hk
    obtain ⟨h₁,h₂,h₃⟩ := bigger (k+1)
    have se := sa.append (su.take (k+1))
    have e : kList (A ++ (A.map j ++ [c])) us (us.map j) A.length k =
        (A ++ us.take (k+1)) ++ (A ++ us.take (k+1)).map j := by
      rw [kList,htake,hdrop,List.dropLast_concat,List.map_append,List.map_take]
      simp only [List.append_assoc]
    rw [e]
    exact ⟨(se.append (se.image m)).fact (inc_pair J h₁ h₂ h₃) (by omega)
      (by simp only [List.length_append,List.length_map,List.length_take]; omega),
      fun d h => pair_lt J h₁ h₂ h₃ d (List.mem_of_getLast? h)⟩
  · have full := bigger us.length
    rw [List.take_length] at full
    obtain ⟨h₁,h₂,h₃⟩ := full
    have se := sa.append su
    have sz : Seeded [c] := by
      intro x hx
      rw [List.mem_singleton] at hx
      obtain ⟨i,e⟩ := sa _ cr
      refine ⟨f (f i),?_⟩
      rw [hx]
      simp only [c,j,e,shift_seed]
    have e : fList (A ++ (A.map j ++ [c])) us (us.map j) A.length =
        ((A ++ us) ++ (A ++ us).map j) ++ [c] := by
      rw [fList,htake,hdrop,hdrop2,List.dropLast_concat,List.map_append]
      simp only [List.append_assoc]
    rw [e]
    apply ((se.append (se.image m)).append sz).fact _ (by omega)
      (by simp only [List.length_append,List.length_map,List.length_singleton]; omega)
    refine List.pairwise_append.mpr ⟨inc_pair J h₁ h₂ h₃,List.pairwise_singleton ..,?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    rw [hy]
    exact pair_lt J h₁ h₂ h₃ x hx

variable (E : EmbeddingAlgebra ℕ)

theorem acted_answer {a : E.A} {l : ℕ} (r : RowActs (lifted U E) a xs l)
    (inc : xs.Pairwise (· < ·)) (fit : Suitable xs l)
    (sx : Seeded xs) (su : Seeded us) (req : ReqAt xs l us) :
    Answered (lift U E a) (lift U E a (lift U E a (s (E.crit a)))) xs l us := by
  obtain ⟨len,l2⟩ := fit
  let j := lift U E a
  let κ := s (E.crit a)
  let A := xs.take l
  have L : A.length = l := by simp [A,len]; omega
  have pos : 0<l := by omega
  have c : κ = xs[0]'(by omega) := r.1.choose_spec
  have d : j κ = xs[l]'(by omega) := by
    rw [c]
    have e := r.2 0 (by omega)
    simp only [zero_add] at e
    exact e
  have hd : A.head? = some κ := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),c]
    exact congrArg some (List.getElem_take ..)
  have lt (x) (hx : x ∈ A) : x < j κ := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    rw [d]
    exact (List.getElem_take ..).trans_lt
      (List.pairwise_iff_getElem.mp inc i l (by omega) (by omega) (by omega))
  have shape : xs = A ++ (A.map j ++ [j (j κ)]) := by
    have head : A.map j = (xs.drop l).dropLast := image_head r len pos
    have tail : j (j κ) = xs[2*l]'(by omega) := by
      rw [c]
      exact (image_last r len pos).symm
    rw [head,tail]
    have e : (xs.drop l).dropLast ++ [xs[2*l]'(by omega)] = xs.drop l := by
      rw [List.dropLast_eq_take,List.length_drop,show xs.length-l-1=l by omega]
      have e := List.take_append_drop l (xs.drop l)
      rw [List.drop_drop,←two_mul,drop_two len] at e
      exact e
    rw [e,List.take_append_drop]
  have iA : A.Pairwise (· < ·) := inc.sublist (List.take_sublist ..)
  have req' : ReqAt (A ++ (A.map j ++ [j (j κ)])) A.length us := by rw [L,←shape]; exact req
  have h := seed_answer (E.act_strictMono a) (mover U E a) hd iA lt (sx.take _) su req'
  change Answered j (j (j κ)) (A ++ (A.map j ++ [j (j κ)])) A.length us at h
  rw [L,←shape] at h
  exact h

end LogicUnity.CrossRepo.RealizeSeedAnswer

#print axioms LogicUnity.CrossRepo.RealizeSeedAnswer.Seeded.fact
#print axioms LogicUnity.CrossRepo.RealizeSeedAnswer.seed_answer
#print axioms LogicUnity.CrossRepo.RealizeSeedAnswer.acted_answer

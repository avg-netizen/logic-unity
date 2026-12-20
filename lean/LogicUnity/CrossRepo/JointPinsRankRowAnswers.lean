import LogicUnity.CrossRepo.JointPinsRankRowChoice

/-!
# Realizing pointwise responses

The support combines the row entries and the finite challenge. A
single map on P realizes the chosen responses on a large set.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

universe u

namespace Hierarchy

namespace RowLos

open GenLos JointPins
open CompletionLos (Keeps)

universe v w z

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
  {X : Type v} {D : Type w} [SemilatticeSup D] [OrderBot D]
  {P : Type z} [LinearOrder P]
  (G : Pres Ω X D P)

variable {n : ℕ} {x y : ℕ → P} {F : Finset P}

theorem lift_answers (h : point G n x y) (l : ∀ p ∈ F, p < y n) :
    ∃ r : P → P, G.AE {s | ∃ f,
      Response n (vals G x s) (vals G y s) E E (F.image (G.val · s)) f ∧
      ∀ p ∈ F, G.val (r p) s = f (G.val p s)} := by
  letI : Nonempty Ω := G.ne
  let L := pairList n x y ++ F.toList
  let N := G.ar L
  let q := fun s => Classical.epsilon
    (Response n (vals G x s) (vals G y s) E E (F.image (G.val · s)))
  have m (p) (hp : p ∈ F) : p ∈ L :=
    List.mem_append_right _ (Finset.mem_toList.mpr hp)
  have u : G.ar (pairList n x y) ≤ N := by
    suffices H : ∀ A : List P, A ⊆ L → G.ar A ≤ N from H _ fun _ => List.mem_append_left _
    intro A t
    induction A with
    | nil => exact bot_le
    | cons p A ih =>
      exact sup_le (G.le_ar (t List.mem_cons_self)) (ih (fun _ i => t (List.mem_cons_of_mem _ i)))
  have e (s t) (w : G.Agr N s t) : q s = q t := by
    obtain ⟨a,b⟩ := agree G u w
    have c : F.image (G.val · s) = F.image (G.val · t) :=
      Finset.image_congr fun _ i => G.val_supp (A:=L) le_rfl w (m _ i)
    dsimp only [q]
    rw [resp_eq a b,c]
  let g (p : P) (s : X) := q s (G.val p s)
  let r (p : P) := G.ofFn N (g p)
  have z (p) (b : p ∈ F.toList) : G.AE {s | G.val (r p) s = q s (G.val p s)} := by
    refine G.val_ofFn (g:=g p) (d:=N) ?_
    intro s t w
    dsimp only [g]
    rw [e s t w,G.val_supp (A:=L) le_rfl w (List.mem_append_right _ b)]
  refine ⟨r, ((G.ae_inter h (G.mono_ae L)).inter (G.ae_list F.toList _ z)).mono ?_⟩
  rintro s ⟨⟨v,k⟩,a⟩
  refine ⟨q s,?_,fun p b => a p (Finset.mem_toList.mpr b)⟩
  apply Classical.epsilon_spec
  refine E.respond v _ ?_
  intro z b
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp b
  have t : pairList n x y ⊆ L := fun _ => List.mem_append_left _
  exact (k _ (m _ hp) _ (entries t n le_rfl).2).mp (l p hp)

end RowLos

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.lift_answers

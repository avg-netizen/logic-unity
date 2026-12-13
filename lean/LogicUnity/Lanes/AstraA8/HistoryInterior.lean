import LogicUnity.Lanes.AstraA8.HistoryBuild

/-! Moving the right endpoint of a saved world backwards is sound if no save is
lost. This is a statement about the past of the world, not a suffix transport. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves RawAffineTransient
variable {Γ : List ℕ} {P W K D : Pat} {i : ℕ}

theorem Real.restrictRight (u : Real Γ W) (s : Six W) (sub : P <+: W)
    (len : 2 ≤ P.length) (save : ∀ x∈Γ, x≤P.length) : Real Γ P := by
  induction Γ generalizing P W with
  | nil =>
    have bp  : Raw.base <+: P :=
      List.prefix_of_prefix_length_le s.1.starts sub (by simpa [Raw.base] using len)
    exact ⟨len, acc_pre s.1 s.2.1 u.base.2 bp sub⟩
  | cons i Γ ih =>
    obtain ⟨r,low,hi,past,more⟩ := pushed.mp u
    have here : i≤P.length := save i (by simp)
    refine pushed.mpr ⟨ih r s sub len (fun x hx => save x (List.mem_cons_of_mem _ hx)),
      low,here,?_,?_⟩
    · have e : P.take (i-1)=W.take (i-1) := by
        obtain ⟨T,rfl⟩ := sub
        exact (List.take_append_of_le_length (by omega)).symm
      rwa [e]
    · apply more.pre
      obtain ⟨T,rfl⟩ := sub
      rw [List.drop_append_of_le_length (by omega)]
      exact List.prefix_append ..

theorem Real.saveAbove (u : Real Γ W) (s : Six W) (lo : 3 ≤ i) (hi : i≤W.length)
    (old : ∀ x∈Γ, x < i) :
    Real (i::Γ) W ↔ Block Γ i (W.drop (i-1)) := by
  constructor
  · exact fun r => (pushed.mp r).2.2.2.2
  intro b
  have past := u.restrictRight s (List.take_prefix (i-1) W)
    (by rw [List.length_take];omega)
    (by intro x hx; have := old x hx; rw [List.length_take];omega)
  exact pushed.mpr ⟨u,lo,hi,past,b⟩

theorem Real.reclaimAbove (u : Real Γ W) (s : Six W) (lo : 3 ≤ i) (hi : i≤W.length)
    (old : ∀ x∈Γ, x < i) (h : Simple (i-1) (W.drop (i-1)))
    (c : Tight Γ i (W.drop (i-1))) : Real (i::Γ) W := by
  let K := W.take (i-1)
  let D := W.drop (i-1)
  have e : K++D=W := List.take_append_drop ..
  have len : K.length=i-1 := by unfold K;rw [List.length_take];omega
  have j : K.length+1=i := by omega
  have p : Real Γ K := u.restrictRight s (List.take_prefix ..) (by omega)
    (by intro x hx; have := old x hx; omega)
  have r : Ranked (K++D) := by
    rw [e]
    exact (ranked_iff_acc s.1).mpr u.base.2
  have sy : Six (K++D) := by rwa [e]
  have f := reclaim p sy r (len.symm ▸ h) (j.symm ▸ c)
    (by unfold D;rw [List.length_drop];omega)
  rwa [j,e] at f

#print axioms Real.restrictRight
#print axioms Real.saveAbove
#print axioms Real.reclaimAbove

/-- Materialize every intermediate save in a supported stem of simple rows.
No assertion that one new endpoint alone certifies the right-hand block. -/
theorem Real.fillSimple (u : Real Γ K) (s : Six (K++D))
    (support : Tight Γ (K.length+1) D)
    (simple : ∀ q∈D, hd q<3 ∨ hd q=src q) :
    ∃ Δ, Real (Δ++Γ) (K++D) ∧
      ∀ x, x∈Δ ↔ K.length<x ∧ x≤(K++D).length := by
  induction D using List.reverseRecOn with
  | nil =>
    refine ⟨[],by simpa using u,?_⟩
    intro x
    simp only [List.not_mem_nil,List.append_nil,false_iff]
    omega
  | append_singleton V q ih =>
    have pref : K++V <+: K++(V++[q]) := by
      rw [←List.append_assoc]; exact List.prefix_append ..
    have bk  : Raw.base <+: K :=
      List.prefix_of_prefix_length_le s.1.starts (List.prefix_append ..)
        (by simpa [Raw.base] using u.base.1)
    have s₀ : Six (K++V) := six_closed.pre s pref (bk.trans (List.prefix_append ..))
    obtain ⟨Δ,r,found⟩ := ih s₀
      (fun t mt => support t (List.mem_append_left _ mt))
      (fun t mt => simple t (List.mem_append_left _ mt))
    let j := (K++V).length+1
    have clear : Clear (Δ++Γ) j [q] := by
      intro t mt x mx
      have e : t=q := List.mem_singleton.mp mt
      subst t
      rcases support q (by simp) x mx with h|h|h
      · exact .inl h
      · exact .inr (.inl (List.mem_append_right _ h))
      by_cases p : j≤x
      · exact .inr (.inr (.inl p))
      exact .inr (.inl (List.mem_append_left _
        ((found x).mpr ⟨by omega,by dsimp [j] at p;omega⟩)))
    have ease := simple q (by simp)
    have sj : Six ((K++V)++[q]) := by rwa [List.append_assoc]
    have r' := r.cons r.base.1
      (simple_row ease clear (by have := r.base.1;omega)) (by simp) sj
    refine ⟨j::Δ,?_,?_⟩
    · rw [List.cons_append]
      simpa only [List.append_assoc,j] using r'
    intro x
    simp only [List.mem_cons,found,List.length_append,List.length_singleton,j]
    omega

/-- A fresh target can be paid for by a supported simple stem, provided
the read interval itself has only simple external calls. -/
theorem rankViaSimpleStem {q : R} (u : Real Γ K) (s : Six (K++D))
    (support : Tight Γ (K.length+1) D)
    (simple : ∀ t∈D, hd t<3 ∨ hd t=src t)
    (v : Valid ((K++D)++[q])) (hi : 3≤hd q)
    (fit : Fits q (spanRows (K++D) q))
    (read : Simple (cutLo q-1) (spanRows (K++D) q))
    (cover : ∀ t∈spanRows (K++D) q, ∀ x∈t.1, 3≤x → x<cutLo q →
      act q x∈Γ ∨ K.length<act q x) : Ranked ((K++D)++[q]) := by
  obtain ⟨Δ,r,found⟩ := u.fillSimple s support simple
  apply (wide r s v hi fit read ?_).1
  intro t mt x mx lo cut
  rcases cover t mt x mx lo cut with h|h
  · exact List.mem_append_right _ h
  have bound : act q x≤(K++D).length :=
    (act_ren (rowAt_last v) hi).low (fit.dom _ mt _ mx) (by omega)
  exact List.mem_append_left _ ((found _).mpr ⟨h,bound⟩)

#print axioms Real.fillSimple
#print axioms rankViaSimpleStem

end LogicUnity.Lanes.AstraA8.Transform.History


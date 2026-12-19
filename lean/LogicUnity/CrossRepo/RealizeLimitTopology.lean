import LogicUnity.CrossRepo.RealizeLimitMaps
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Compact table space, cylinders, and finite observation

The inverse limit carries its usual product topology. The profile of a
word is dense among profiles. A clopen question reads a single finite
level, uniformly over all inputs.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open Proofs.III25 Filter Topology

theorem compact_profiles : IsCompact {f : ℕ → ℕ | Coherent f} := by
  let B : ℕ → Set ℕ := fun n => Set.Icc 1 (2^n)
  let R (n i : ℕ) : Set (ℕ → ℕ) := {f | PositiveResidue (2^i) (f n) = f i}
  have comp : IsCompact {f : ℕ → ℕ | ∀ n, f n ∈ B n} :=
    isCompact_pi_infinite (fun n => (Set.finite_Icc _ _).isCompact)
  have cl (n i : ℕ) : IsClosed (R n i) :=
    isClosed_eq ((continuous_of_discreteTopology (f:=PositiveResidue (2^i))).comp (continuous_apply n)) (continuous_apply i)
  have e : {f : ℕ → ℕ | Coherent f} = {f : ℕ → ℕ | ∀ n, f n ∈ B n} ∩
      (⋂ n, ⋂ i, ⋂ (_ : i ≤ n), R n i) := by
    ext f
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,coherent_iff]
    rfl
  rw [e]
  exact comp.inter_right (isClosed_iInter fun n => isClosed_iInter fun i =>
    isClosed_iInter fun _ => cl n i)

instance : CompactSpace Point := isCompact_iff_compactSpace.mp compact_profiles

theorem cont_read (n : ℕ) : Continuous (fun x : Point => x.val n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem cont_app : Continuous (fun p : Point × Point => app p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology (f:=fun r : ℕ × ℕ => value (2^n) r.1 r.2)).comp
    (((cont_read n).comp continuous_fst).prodMk ((cont_read n).comp continuous_snd))

theorem cont_back : Continuous back := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology (f:=RealizeQiComparison.prev n)).comp (cont_read n)

theorem cont_comp : Continuous (fun p : Point × Point => comp p.1 p.2) :=
  cont_back.comp (cont_app.comp (continuous_fst.prodMk
    (cont_app.comp (continuous_snd.prodMk continuous_const))))

theorem tends_of_levels {f : ℕ → Point} {x : Point} (h : ∀ n, (f n).val n = x.val n) :
    Tendsto f atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_nhds_of_eventually_eq ((eventually_ge_atTop i).mono
    fun n l => earlier _ _ l (h n))

theorem sample_tends (x : Point) :
    Tendsto (fun n => word (sample x n)) atTop (𝓝 x) :=
  tends_of_levels (fun _ => sample_eq _ le_rfl)

def cylinder (x : Point) (n : ℕ) := {y : Point | y.val n = x.val n}

theorem clopen_cylinder (x : Point) (n : ℕ) : IsClopen (cylinder x n) :=
  (isClopen_discrete {x.val n}).preimage (cont_read n)

theorem cylinder_basis {U : Set Point} (o : IsOpen U) {x : Point} (p : x ∈ U) :
    ∃ n, cylinder x n ⊆ U := by
  by_contra! h
  have a (n) : ∃ y : Point, y.val n = x.val n ∧ y ∉ U := Set.not_subset.mp (h n)
  choose y e t using a
  obtain ⟨n,v⟩ := ((tends_of_levels e).eventually (o.eventually_mem p)).exists
  exact t n v

theorem density {S : Set Point} : Dense S ↔
    ∀ (x : Point) n, ∃ y ∈ S, y.val n = x.val n := by
  rw [dense_iff_inter_open]
  constructor
  · intro h x n
    obtain ⟨y,b,c⟩ := h _ (clopen_cylinder x n).isOpen ⟨x,rfl⟩
    exact ⟨y,c,b⟩
  · rintro h U o ⟨x,p⟩
    obtain ⟨n,s⟩ := cylinder_basis o p
    obtain ⟨y,t,e⟩ := h x n
    exact ⟨y,s e,t⟩

theorem dense_word : DenseRange word :=
  density.mpr (fun x n => ⟨_,⟨sample x n,rfl⟩,sample_eq x le_rfl⟩)

def AtLevel (S : Set Point) (n : ℕ) :=
  ∀ x y : Point, x.val n = y.val n → (x ∈ S ↔ y ∈ S)

theorem clopen_iff (S : Set Point) : IsClopen S ↔ ∃ n, AtLevel S n := by
  constructor
  · intro o
    by_contra! h
    let bad (n : ℕ) := {p : Point × Point | p.1.val n = p.2.val n ∧ p.1 ∈ S ∧ p.2 ∉ S}
    have cl (n) : IsClosed (bad n) :=
      (isClosed_eq ((cont_read n).comp continuous_fst)
        ((cont_read n).comp continuous_snd)).inter
          ((o.isClosed.preimage continuous_fst).inter
            (o.isOpen.isClosed_compl.preimage continuous_snd))
    have ne (n) : (bad n).Nonempty := by
      specialize h n
      unfold AtLevel at h
      push Not at h
      obtain ⟨x,y,e,q⟩ := h
      rcases q with q|q
      · exact ⟨(x,y),e,q⟩
      · exact ⟨(y,x),e.symm,q.2,q.1⟩
    have sub (n) : bad (n+1) ⊆ bad n :=
      fun _ h => ⟨earlier _ _ (Nat.le_succ n) h.1,h.2⟩
    obtain ⟨⟨x,y⟩,v⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      bad sub ne (cl 0).isCompact cl
    have e : x = y := ext _ _ fun n => (Set.mem_iInter.mp v n).1
    obtain ⟨_,a,b⟩ := Set.mem_iInter.mp v 0
    exact b (e ▸ a)
  · rintro ⟨n,h⟩
    let T : Set ℕ := (fun x : Point => x.val n) '' S
    have e : S = (fun x : Point => x.val n) ⁻¹' T := by
      ext x
      exact ⟨fun a => ⟨x,a,rfl⟩,by rintro ⟨y,p,e⟩;exact (h _ _ e).mp p⟩
    rw [e]
    exact (isClopen_discrete T).preimage (cont_read n)

theorem clopen_unique {S T : Set Point} (a : IsClopen S) (b : IsClopen T)
    (h : ∀ w, word w ∈ S ↔ word w ∈ T) : S = T := by
  obtain ⟨m,f⟩ := (clopen_iff _).mp a
  obtain ⟨n,g⟩ := (clopen_iff _).mp b
  ext x
  let y := word (sample x (max m n))
  exact (f y x (sample_eq _ (le_max_left m n))).symm.trans
    ((h _).trans (g y x (sample_eq _ (le_max_right m n))))

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.compact_profiles
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.cont_comp
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.dense_word
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.clopen_iff
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.clopen_unique

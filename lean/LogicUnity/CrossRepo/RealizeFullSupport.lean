import LogicUnity.CrossRepo.RealizeReplicaPeriod

/-!
# Every finite set occurs as the least support

A pairing operation on the ground set suffices. In particular losing a
single slot can remove elements arbitrarily far up the ordered iterate.
-/

namespace LogicUnity.CrossRepo.MixedIter
open SubtleOmega
universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

theorem pairing_exists (U : NormalMeasure Ω) : Nonempty (Ω × Ω ≃ Ω) := by
  haveI : Nonempty Ω := TriplesMeasureSeeds.nonempty_of_normalMeasure U
  haveI : NoMaxOrder Ω := ⟨fun x => U.U.nonempty_of_mem (U.tail x)⟩
  apply Cardinal.eq.mp
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mul_eq_self (Cardinal.aleph0_le_mk Ω)]

theorem decoded (w : Fn I Ω) (x : Ult S) (p : Ω → Ω)
    (e : ∀ z, p (w.f z) = (name S x).f z) :
    support S x ⊆ support S (mk S w) := by
  let a := name S (mk S w)
  let b : Fn I Ω := ⟨p ∘ a.f,a.F,fun s t h => congrArg p (a.sup s t h)⟩
  apply (supports_iff S).mp
  refine ⟨b,?_,Finset.Subset.refl _⟩
  apply Eq.trans _ (mk_name S x)
  exact (mk_eq S).mpr (((mk_eq S).mp (mk_name S (mk S w))).mono fun z h =>
    (congrArg p (show a.f z = w.f z from h)).trans (e z))

theorem pair_support (e : Ω × Ω ≃ Ω) (x y : Ult S) :
    ∃ z, support S z = support S x ∪ support S y := by
  let a := name S x
  let b := name S y
  let w : Fn I Ω := ⟨fun t => e (a.f t,b.f t),a.F ∪ b.F,by
    intro s t h
    rw [a.sup s t (fun k l => h k (Finset.mem_union_left _ l)),
      b.sup s t (fun k l => h k (Finset.mem_union_right _ l))]⟩
  refine ⟨mk S w,Finset.Subset.antisymm (support_mk S w) (Finset.union_subset ?_ ?_)⟩
  · exact decoded S w x (Prod.fst ∘ e.symm) fun t =>
      congrArg Prod.fst (e.symm_apply_apply (a.f t,b.f t))
  exact decoded S w y (Prod.snd ∘ e.symm) fun t =>
    congrArg Prod.snd (e.symm_apply_apply (a.f t,b.f t))

theorem every_support [Nonempty I] (F : Finset I) : ∃ x, support S x = F := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨b⟩ := TriplesMeasureSeeds.nonempty_of_normalMeasure (S i)
  obtain ⟨e⟩ := pairing_exists (S i)
  induction F using Finset.induction_on with
  | empty => exact ⟨_,(support_empty S _).mpr ⟨b,rfl⟩⟩
  | @insert k F _ ih =>
    obtain ⟨x,h⟩ := ih
    obtain ⟨z,t⟩ := pair_support S e (seed S k) x
    exact ⟨z,by rw [t,support_seed,h,Finset.singleton_union]⟩

end LogicUnity.CrossRepo.MixedIter

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega TriplesMeasureSeeds
open MixedIter (uniform prefixIso every_support)
variable {Ω : Type*} [LinearOrder Ω] (U : NormalMeasure Ω)

theorem every_slots (F : Finset ℕ) : ∃ x : IterUlt U, slots x = F := by
  obtain ⟨x,h⟩ := every_support (uniform U ℕ) F
  exact ⟨(prefixIso U).symm x,by rw [slots,OrderIso.apply_symm_apply,h]⟩

theorem above_with (i : ℕ) (x : IterUlt U) :
    ∃ y > x, i ∈ slots y ∧ (slots y).card = 2 := by
  obtain ⟨n,b⟩ := seed_cofinal U x
  let k := max i n + 1
  have p : i < k := by unfold k;omega
  obtain ⟨y,e⟩ := every_slots U {i,k}
  have a : seed (M:=U) k ≤ y := by
    by_contra! d
    exact (lt_irrefl k) ((slots_below y _).mp d k (by rw [e];simp))
  refine ⟨y,b.trans_le (((seed_strictMono U).monotone (show n ≤ k by unfold k;omega)).trans a),?_⟩
  simp [e,p.ne]

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.MixedIter.pair_support
#print axioms LogicUnity.CrossRepo.MixedIter.every_support
#print axioms LogicUnity.CrossRepo.RealizePair.every_slots
#print axioms LogicUnity.CrossRepo.RealizePair.above_with

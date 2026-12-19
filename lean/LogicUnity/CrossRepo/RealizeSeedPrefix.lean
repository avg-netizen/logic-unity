import LogicUnity.CrossRepo.RealizeSeedDilator

/-!
# Identifying the two existing presentations of the omega iterate

The fixed-arity product and the sorted finite-support quantifier agree on
each cylinder. The resulting order isomorphism intertwines every shift,
not just the passage to the next seed.
-/

namespace LogicUnity.CrossRepo.MixedIter
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds
universe u
variable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)
local notation "S" => uniform U ℕ

def take (n : ℕ) (b : ℕ → Ω) : Fin n → Ω := fun i => b i.val

theorem prod_range : ∀ (n : ℕ) (T : Set (Fin n → Ω)), prodMem U n T →
    ∀ b, Q S (List.range n) {s | take n s ∈ T} b
  | 0,T,h,b => by
    have e : take 0 b = Fin.elim0 := funext fun i => i.elim0
    change take 0 b ∈ T
    rw [e]
    exact h
  | n+1,T,h,b => by
    rw [List.range_succ_eq_map]
    refine Filter.mem_of_superset h fun x hx => ?_
    let t : Set (ℕ → Ω) := {s | Fin.cons x (take n s) ∈ T}
    have q := (Q_map S S (σ := Nat.succ) (fun _ _ l => Nat.succ_lt_succ l)
      (fun _ => rfl) (List.range n) t (Function.update b 0 x)).mpr
      (prod_range n {v | Fin.cons (α := fun _ : Fin (n+1) => Ω) x v ∈ T} hx _)
    refine Q_mono S _ ?_ _ (Q_fix S _ _ _ q)
    rintro s ⟨a,z⟩
    have zero : s 0 = x := by rw [z 0 (by simp),Function.update_self]
    have e : take (n+1) s = Fin.cons x (take n (s ∘ Nat.succ)) := by
      funext i
      cases i using Fin.cases with
      | zero => simpa [take] using zero
      | succ i => simp [take]
    change take (n+1) s ∈ T
    rw [e]
    exact a

theorem prod_large {n : ℕ} {T : Set (Fin n → Ω)} (h : prodMem U n T) :
    AE S {s | take n s ∈ T} := by
  have sup : Sup (Finset.range n) {s | take n s ∈ T} := by
    intro s t a (m : take n s ∈ T)
    have e : take n s = take n t := funext fun i => a _ (Finset.mem_range.mpr i.isLt)
    exact (show take n t ∈ T from e ▸ m)
  refine ae_of_sup sup fun b => ?_
  rw [srt,Finset.sort_range]
  exact prod_range U n T h b

theorem prod_iff (n : ℕ) (T : Set (Fin n → Ω)) :
    AE S {s | take n s ∈ T} ↔ prodMem U n T := by
  refine ⟨fun a => ?_,prod_large U⟩
  by_contra h
  obtain ⟨_,w,z⟩ := (a.inter (prod_large U ((prodMem_compl_iff U).mpr h))).ne
  exact z w

def asName (a : PreUlt Ω) : Fn ℕ Ω :=
  ⟨fun s => a.fn (take a.arity s),Finset.range a.arity,fun _ _ e =>
    congrArg a.fn (funext fun i => e _ (Finset.mem_range.mpr i.isLt))⟩

theorem prefix_eq (a b : PreUlt Ω) :
    mk S (asName a) = mk S (asName b) ↔ PreUlt.equiv U a b :=
  (mk_eq _).trans (prod_iff U (max a.arity b.arity)
    {xs | liftFn (le_max_left _ _) a.fn xs = liftFn (le_max_right _ _) b.fn xs})

theorem prefix_lt (a b : PreUlt Ω) :
    mk S (asName a) < mk S (asName b) ↔ PreUlt.lt U a b :=
  (mk_lt _).trans (prod_iff U (max a.arity b.arity)
    {xs | liftFn (le_max_left _ _) a.fn xs < liftFn (le_max_right _ _) b.fn xs})

def fromPrefix : IterUlt U → Power U ℕ :=
  Quotient.lift (fun a => mk S (asName a)) (fun _ _ h => (prefix_eq U _ _).mpr h)

theorem prefix_mono : StrictMono (fromPrefix U) := by
  intro x y
  exact Quotient.inductionOn₂ x y fun a b h => (prefix_lt U a b).mpr h

theorem prefix_surj : Function.Surjective (fromPrefix U) := by
  intro p
  let g := name S p
  let n := g.F.sup id + 1
  let a : PreUlt Ω :=
    ⟨n,fun x => g.f (fun i => if h : i < n then x ⟨i,h⟩ else dflt S i)⟩
  refine ⟨IterUlt.mk a,Eq.trans ?_ (mk_name S p)⟩
  change mk S (asName a) = mk S g
  refine (mk_eq S).mpr (ae_of_forall S fun s => ?_)
  refine g.sup _ _ fun i hi => ?_
  have l : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  exact dif_pos l

noncomputable def prefixIso : IterUlt U ≃o Power U ℕ :=
  RelIso.ofSurjective (OrderEmbedding.ofStrictMono _ (prefix_mono U)) (prefix_surj U)

theorem prefix_seed (i : ℕ) :
    prefixIso U (TriplesMeasureSeeds.seed i) = seed S i :=
  (mk_eq S).mpr (ae_of_forall S fun _ => rfl)

theorem prefix_shift (f : ℕ → ℕ) (h : StrictMono f) (x : IterUlt U) :
    prefixIso U (shift U f h x) =
      liftIndex U (OrderEmbedding.ofStrictMono _ h) (prefixIso U x) := by
  refine Quotient.inductionOn x fun a => ?_
  exact (mk_eq S).mpr (ae_of_forall S fun _ => rfl)

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.prod_iff
#print axioms LogicUnity.CrossRepo.MixedIter.prefixIso
#print axioms LogicUnity.CrossRepo.MixedIter.prefix_seed
#print axioms LogicUnity.CrossRepo.MixedIter.prefix_shift

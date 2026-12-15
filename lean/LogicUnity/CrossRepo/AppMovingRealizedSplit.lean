import LogicUnity.CrossRepo.AppMovingRealized

/-! The numeric same-cap order `NumLess` is transitive on admissible keys,
so the valuation block splits into two independent statements: the
*high* family (reverse depth divisible by `2^pivot`; it contains every
dyadic copy, i.e. branch (i)) and the *low* family (2-adic valuation of
the depth at most `κ₁`). -/
namespace LogicUnity.CrossRepo.AppMovingRealizedSplit

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open RawMacroLeaves RawBLPWellFormed AppRibbonCopy
open AppDyadicCritical AppDyadicOutputBound
open AppMovingObserverBarrier AppSourceSupply AppMovingRawLift
open AppMovingCapFrontier AppMovingSameCapNumeric AppMovingRealized
open AppFirstMovingCap (depth pivot)

variable {H : Leveled}

theorem topIter_add (n k f e : ℕ) :
    topIter H n k (f+e)=topIter H (n+f) (topIter H n k f) e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change topMap H (n+(f+e)) (topIter H n k (f+e))=topMap H (n+f+e) (topIter H (n+f) _ e)
    rw [ih,Nat.add_assoc]

theorem depthIter_add (n k d f e : ℕ) :
    depthIter H n k d (f+e)=depthIter H (n+f) (topIter H n k f) (depthIter H n k d f) e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change depthMap H (n+(f+e)) (topIter H n k (f+e)) (depthIter H n k d (f+e))=
      depthMap H (n+f+e) (topIter H (n+f) _ e) (depthIter H (n+f) _ _ e)
    rw [ih,topIter_add,Nat.add_assoc]

/-- Transported admissible depths stay below the transported cap. -/
theorem depthIter_lt_pow {n k d : ℕ} (pos : 0<d) (lt : d<2^k) (e : ℕ) :
    depthIter H n k d e<2^(topIter H n k e) := by
  let S : State H := ofKey (n,k,d) pos lt
  have kS := key_ofKey (H:=H) (n,k,d) pos lt
  obtain ⟨t,dd⟩ := future_top_depth S e
  have b := depth_lt_pow (S.future e).localCap
  have st : S.stage=n := congrArg (fun x => x.1) kS
  have tp : S.localCap.top=k := congrArg (fun x => x.2.1) kS
  have dp : depth S.localCap=d := congrArg (fun x => x.2.2) kS
  rw [dd,t,st,tp,dp] at b
  exact b

theorem depthIter_strictMono {n k d d' : ℕ} (pos : 0<d) (lt : d<d') (hk : d'<2^k) (e : ℕ) :
    depthIter H n k d e<depthIter H n k d' e := by
  induction e with
  | zero => exact lt
  | succ e ih =>
    exact depthMap_lt ih (depthIter_lt_pow (pos.trans lt) hk e)

/-- `NumLess` is transitive on admissible keys. -/
theorem numLess_trans {x y z : ℕ × ℕ × ℕ} (hy : 0<y.2.2) (hz : 0<z.2.2 ∧ z.2.2<2^z.2.1)
    (xy : NumLess H x y) (yz : NumLess H y z) : NumLess H x z := by
  obtain ⟨e,s1,t1,d1⟩ := xy
  obtain ⟨f,s2,t2,d2⟩ := yz
  refine ⟨f+e,by rw [s1,s2,Nat.add_assoc],?_,?_⟩
  · rw [t1,s2,t2,topIter_add]
  · rw [depthIter_add]
    have bound := depthIter_lt_pow (H:=H) (n:=z.1) hz.1 hz.2 f
    rw [s2,t2] at d1
    exact d1.trans (depthIter_strictMono hy d2 bound e)

/-- Well-foundedness of a transitive relation on a union of two classes. -/
theorem wf_union {β : Type*} {R : β → β → Prop} {A B : β → Prop}
    (trans : ∀ {a b c}, A a ∨ B a → A b ∨ B b → A c ∨ B c → R a b → R b c → R a c)
    (wa : WellFounded (fun (x y : {a // A a}) => R x.val y.val))
    (wb : WellFounded (fun (x y : {a // B a}) => R x.val y.val)) :
    WellFounded (fun (x y : {a // A a ∨ B a}) => R x.val y.val) := by
  classical
  refine ⟨fun s => ?_⟩
  by_contra no
  obtain ⟨w,_,step⟩ := not_acc_iff_exists_descending_chain.mp no
  have chain {i j : ℕ} (ij : i<j) : R (w j).val (w i).val := by
    induction ij with
    | refl => exact step i
    | step _ ih => exact trans (w _).prop (w _).prop (w i).prop (step _) ih
  by_cases many : ∀ N, ∃ i≥N, A (w i).val
  · choose q qN qA using many
    let f : ℕ → ℕ := Nat.rec (q 0) (fun _ j => q (j+1))
    have rise (i : ℕ) : f i<f (i+1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (qN _)
    let z (i : ℕ) : {a // A a} := ⟨(w (f i)).val,by
      cases i with
      | zero => exact qA 0
      | succ i => exact qA _⟩
    exact (not_acc_iff_exists_descending_chain.mpr ⟨z,rfl,fun i => chain (rise i)⟩)
      (wa.apply (z 0))
  · push Not at many
    obtain ⟨N,no⟩ := many
    let z (i : ℕ) : {a // B a} :=
      ⟨(w (N+i)).val,((w (N+i)).prop.resolve_left (no _ (by omega)))⟩
    exact (not_acc_iff_exists_descending_chain.mpr
      ⟨z,rfl,fun i => by simpa only [z,Nat.add_assoc] using step (N+i)⟩) (wb.apply (z 0))

/-- High family: depth divisible by `2^pivot` (contains the dyadic copies). -/
def HighKey (H : Leveled) (r : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  ValKey H r x ∧ 2^(pivot H x.1) ∣ x.2.2

/-- Low family: 2-adic valuation of the depth at most `κ₁`. -/
def LowKey (H : Leveled) (r : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  ValKey H r x ∧ ¬ 2^(kappa (canonicalAlgebra H) generator 1+1) ∣ x.2.2

/-- **Split.** The valuation block is exactly the conjunction of the high
and low blocks. -/
theorem valBlock_iff_split (H : Leveled) :
    ValBlock H ↔
      (∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // HighKey H r x}) => NumLess H x.val y.val)) ∧
      (∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // LowKey H r x}) => NumLess H x.val y.val)) := by
  constructor
  · intro b
    exact ⟨fun r => (InvImage.wf (fun x : {x // HighKey H r x} =>
        (⟨x.val,x.prop.1⟩ : {x // ValKey H r x})) (b r)).mono (fun _ _ h => h),
      fun r => (InvImage.wf (fun x : {x // LowKey H r x} =>
        (⟨x.val,x.prop.1⟩ : {x // ValKey H r x})) (b r)).mono (fun _ _ h => h)⟩
  · rintro ⟨hi,lo⟩ r
    have u := wf_union (R:=NumLess H) (A:=HighKey H r) (B:=LowKey H r)
      (fun ha hb hc ab bc => by
        have vb : ValKey H r _ := hb.elim (·.1) (·.1)
        have vc : ValKey H r _ := hc.elim (·.1) (·.1)
        exact numLess_trans vb.1.2.1 vc.1.2 ab bc) (hi r) (lo r)
    let f (x : {x // ValKey H r x}) : {x // HighKey H r x ∨ LowKey H r x} :=
      ⟨x.val,by
        by_cases d : 2^(kappa (canonicalAlgebra H) generator 1+1) ∣ x.val.2.2
        · exact Or.inl ⟨x.prop,x.prop.2.2 d⟩
        · exact Or.inr ⟨x.prop,d⟩⟩
    exact (InvImage.wf f u).mono (fun _ _ h => h)

#print axioms numLess_trans
#print axioms wf_union
#print axioms valBlock_iff_split

end LogicUnity.CrossRepo.AppMovingRealizedSplit

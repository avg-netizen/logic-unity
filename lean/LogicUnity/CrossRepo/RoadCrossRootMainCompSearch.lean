import LogicUnity.CrossRepo.RoadCrossRootMainCompName
/-!
# The searches: the programs are computable

The terms `Ot` as a coded type, the search `askF` for a term, the search `askB` for a class with any computable leaf test, the leaf tests of `OrdK` and `OrdC`, the comparison `cmpT`, one step `rstep` of the runs.
The statements `c_…`, `r_…`, `m_…` are generated, one for each definition on which the translator depends, and proved by the tactics of `RoadCrossRootMainCompTac`. `c_f` says that `f` is `Computable`; `r_f`, for an `f` with functions or budgeted searches among its arguments, is a rule for `RC`; `m_f` is a mutual recursion. The parts with a heading are written by hand.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA.Raw
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

section
open Encodable
variable {σ : Type} [Primcodable σ]
/-! ### `Calc.Gen.Ot` -/
noncomputable def otCode : Calc.Gen.Ot → ℕ
  | .z => 0
  | .ep D r => 2*(Nat.pair (encode D) (otCode r))+1
  | .pw e r => 2*(Nat.pair (otCode e) (otCode r))+2
theorem ot_inj : Function.Injective (otCode : Calc.Gen.Ot → ℕ) := by
  intro x
  induction x with
  | z   =>
    intro y h
    cases y with
    | z => rfl
    | _ => simp only [otCode] at h; omega
  | ep D r ihr =>
    intro y h
    cases y with
    | ep D2 r2 =>
      simp only [otCode] at h
      have h := mul_right_injective₀ (a:=2) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := encode_injective (h.1)
      have e1 := ihr (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [otCode] at h; omega
  | pw e r ihe ihr =>
    intro y h
    cases y with
    | pw e2 r2 =>
      simp only [otCode] at h
      have h := mul_right_injective₀ (a:=2) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := ihe (h.1)
      have e1 := ihr (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [otCode] at h; omega
theorem ot_surj : Function.Surjective (otCode : Calc.Gen.Ot → ℕ) := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases q0 : n = 0
    · exact ⟨.z,q0.symm⟩
    obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 2*t+1+j ∧ j < 2 := ⟨(n-1)/2,(n-1)%2,by omega,by omega⟩
    by_cases p0 : j = 0
    · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
      obtain ⟨xD,hD⟩ := Full.surj (α:=Calc.Gen.Desc) a0
      obtain ⟨xr,hr⟩ := ih r0 (by omega)
      refine ⟨.ep xD xr,?_⟩
      simp only [otCode,hD,hr,rr0]; omega
    obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
    obtain ⟨xe,he⟩ := ih a0 (by omega)
    obtain ⟨xr,hr⟩ := ih r0 (by omega)
    refine ⟨.pw xe xr,?_⟩
    simp only [otCode,he,hr,rr0]; omega
noncomputable instance : Primcodable (Calc.Gen.Ot) := ofCode otCode ⟨ot_inj,ot_surj⟩
instance : Full (Calc.Gen.Ot) := ofCode_full ⟨ot_inj,ot_surj⟩
/-! ### `Calc.Gen.Ot` -/
abbrev otV : Type := Unit ⊕ (Calc.Gen.Desc × Calc.Gen.Ot) ⊕ (Calc.Gen.Ot × Calc.Gen.Ot)
def otMk : otV → Calc.Gen.Ot
  | .inl () => .z
  | .inr (.inl (x0,x1)) => .ep x0 x1
  | .inr (.inr ((x0,x1))) => .pw x0 x1
def otView : Calc.Gen.Ot → otV
  | .z  => .inl ()
  | .ep x0 x1 => .inr (.inl (x0,x1))
  | .pw x0 x1 => .inr (.inr ((x0,x1)))
theorem ot_mkview (t : Calc.Gen.Ot) : otMk (otView t) = t := by cases t <;> rfl
theorem ot_viewmk (v : otV) : otView (otMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
theorem ot_mk_comp : Computable (otMk : otV → Calc.Gen.Ot) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : otV => match v with | .inl _ => 0 | .inr (.inl p) => 2*(Nat.pair (encode p.1) (encode p.2))+1 | .inr (.inr (p)) => 2*(Nat.pair (encode p.1) (encode p.2))+2) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
theorem ot_view_comp : Computable (otView : Calc.Gen.Ot → otV) := inv_comp ot_mk_comp ot_viewmk ot_mkview
@[rcomp] theorem ot_ep : Computable fun p : Calc.Gen.Desc × Calc.Gen.Ot => (.ep p.1 p.2 : Calc.Gen.Ot) := by
  have h : Computable fun p : Calc.Gen.Desc × Calc.Gen.Ot => (.inr (.inl p) : otV) := by comp
  exact ot_mk_comp.comp h
@[rcomp] theorem ot_pw : Computable fun p : Calc.Gen.Ot × Calc.Gen.Ot => (.pw p.1 p.2 : Calc.Gen.Ot) := by
  have h : Computable fun p : Calc.Gen.Ot × Calc.Gen.Ot => (.inr (.inr (p)) : otV) := by comp
  exact ot_mk_comp.comp h
def ot_d0 : Calc.Gen.Ot → Option (Unit)
  | .z => some ()
  | _ => none
theorem ot_d0_comp : Computable (ot_d0 : Calc.Gen.Ot → Option (Unit)) := by
  have h : Computable fun v : otV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp ot_view_comp).of_eq fun t => by cases t <;> rfl
def ot_d1 : Calc.Gen.Ot → Option (Calc.Gen.Desc × Calc.Gen.Ot)
  | .ep x0 x1 => some (x0,x1)
  | _ => none
theorem ot_d1_comp : Computable (ot_d1 : Calc.Gen.Ot → Option (Calc.Gen.Desc × Calc.Gen.Ot)) := by
  have h : Computable fun v : otV => (match v with | .inr (.inl x) => some x | _ => none : Option (Calc.Gen.Desc × Calc.Gen.Ot)) := by comp
  exact (h.comp ot_view_comp).of_eq fun t => by cases t <;> rfl
def ot_d2 : Calc.Gen.Ot → Option (Calc.Gen.Ot × Calc.Gen.Ot)
  | .pw x0 x1 => some (x0,x1)
  | _ => none
theorem ot_d2_comp : Computable (ot_d2 : Calc.Gen.Ot → Option (Calc.Gen.Ot × Calc.Gen.Ot)) := by
  have h : Computable fun v : otV => (match v with | .inr (.inr (x)) => some x | _ => none : Option (Calc.Gen.Ot × Calc.Gen.Ot)) := by comp
  exact (h.comp ot_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.otCases {t : γ → Calc.Gen.Ot} {f0 : γ → σ} {f1 : γ → Calc.Gen.Desc → Calc.Gen.Ot → σ} {f2 : γ → Calc.Gen.Ot → Calc.Gen.Ot → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .z) R f0)
    (h1 : RC F (fun p : γ × (Calc.Gen.Desc × Calc.Gen.Ot) => I p.1 ∧ t p.1 = .ep p.2.1 p.2.2) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2)
    (h2 : RC F (fun p : γ × (Calc.Gen.Ot × Calc.Gen.Ot) => I p.1 ∧ t p.1 = .pw p.2.1 p.2.2) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) :
    RC F I R fun c => Calc.Gen.Ot.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) := by
  refine RC.stepU (o:=fun c => ot_d0 (t c)) ((h.app ot_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [ot_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [ot_d0])
  refine RC.step (o:=fun c => ot_d1 (t c)) (f:=fun c p => f1 c p.1 p.2) ((h.app ot_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [ot_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [ot_d1] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => ot_d2 (t c)) (f:=fun c p => f2 c p.1 p.2) ((h.app ot_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [ot_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [ot_d2] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [ot_d0,ot_d1,ot_d2]

def otSz : Calc.Gen.Ot → ℕ
  | .z => 1
  | .ep _ r => otSz r+1
  | .pw e r => otSz e+otSz r+1
instance : Sz Calc.Gen.Ot := ⟨otSz⟩
@[simp] theorem otSz_z : tsz (Calc.Gen.Ot.z) = 1 := rfl
@[simp] theorem otSz_ep (D : Calc.Gen.Desc) (r : Calc.Gen.Ot) : tsz (Calc.Gen.Ot.ep D r) = tsz r+1 := rfl
@[simp] theorem otSz_pw (e r : Calc.Gen.Ot) : tsz (Calc.Gen.Ot.pw e r) = tsz e+tsz r+1 := rfl
@[rcomp] theorem c_otSz : Computable fun t : Calc.Gen.Ot => otSz t := by comp_rec fun t => tsz t
@[reducible] noncomputable instance : Primcodable Calc.Gen.Ans := inferInstanceAs (Primcodable (Option (Option Calc.Gen.Ot)))
@[reducible] noncomputable instance : Primcodable Calc.Gen.Ans3 := inferInstanceAs (Primcodable (Option Bool))
end

@[rcomp] theorem c_Calc_Gen_rstep : Computable fun p : ℕ × ℕ × (Pat × ℕ) => @Calc.Gen.rstep p.1 p.2.1 p.2.2 := by comp
@[rcomb] theorem r_Calc_Gen_Ans3_or {a0 : γ → Calc.Gen.Ans3} {f1 : γ → Unit → Calc.Gen.Ans3} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × Unit => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) : RC F I R fun c => @Calc.Gen.Ans3.or (a0 c) (f1 c) := by rel
@[rcomb] theorem r_Calc_Gen_omegaB {f0 : γ → Pat → Calc.Gen.Ans3} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Calc.Gen.omegaB (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Calc_Gen_anyT {f0 : γ → ℕ → Calc.Gen.Ans3} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Calc.Gen.anyT (f0 c) (a1 c) := by 
  have k : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => @Calc.Gen.anyT (f0 p.1) p.2 := by rel_rec fun p => p.2
  exact k.sub (RC.id.pair h1) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Calc_Gen_sumB {f0 : γ → Pat → Calc.Gen.Ans3} {a1 : γ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Calc.Gen.sumB (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Calc_Gen_backB {f0 : γ → Pat → Calc.Gen.Ans3} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Calc.Gen.backB (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Calc_Gen_askB {f0 : γ → Pat → Bool} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Calc.Gen.askB (f0 c) (a1 c) (a2 c) := by 
  have k : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Calc.Gen.askB (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_Calc_Gen_Ot_ofTm : Computable fun p : Compose.Tm => @Calc.Gen.Ot.ofTm p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Calc_Gen_leafF : Computable fun p : Pat => @Calc.Gen.leafF p := by comp
@[rcomp] theorem c_Calc_Gen_leafK : Computable fun p : Pat => @Calc.Gen.leafK p := by comp
@[rcomb] theorem r_Calc_Gen_cutC {f0 : γ → Pat → Bool} {a1 : γ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Calc.Gen.cutC (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Calc_Gen_blkCB {f0 : γ → Pat → Bool} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Calc.Gen.blkCB (f0 c) (a1 c) (a2 c) := by 
  have k : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Calc.Gen.blkCB (f0 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_Calc_Gen_blkQ : Computable fun p : Pat => @Calc.Gen.blkQ p := by comp
@[rcomp] theorem c_Calc_Gen_leafC : Computable fun p : Pat => @Calc.Gen.leafC p := by comp
@[rcomb] theorem r_Calc_Gen_Ans_or {a0 : γ → Calc.Gen.Ans} {f1 : γ → Unit → Calc.Gen.Ans} (h0 : RC F I R a0) (h1 : RC F (fun p : γ × Unit => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) : RC F I R fun c => @Calc.Gen.Ans.or (a0 c) (f1 c) := by rel
@[rcomp] theorem c_Calc_Gen_Ot_cmpO : Computable fun p : ℕ × Calc.Gen.Ot × Calc.Gen.Ot => @Calc.Gen.Ot.cmpO p.1 p.2.1 p.2.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_Calc_Gen_Ot_sz : Computable fun p : Calc.Gen.Ot => @Calc.Gen.Ot.sz p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Calc_Gen_Ot_cmp : Computable fun p : Calc.Gen.Ot × Calc.Gen.Ot => @Calc.Gen.Ot.cmp p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_Ot_ex : Computable fun p : Calc.Gen.Ot => @Calc.Gen.Ot.ex p := by comp
@[rcomp] theorem c_Calc_Gen_Ot_eats : Computable fun p : Calc.Gen.Ot × Calc.Gen.Ot => @Calc.Gen.Ot.eats p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_Ot_add : Computable fun p : Calc.Gen.Ot × Calc.Gen.Ot => @Calc.Gen.Ot.add p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomp] theorem c_Calc_Gen_Ot_times : Computable fun p : Calc.Gen.Ot => @Calc.Gen.Ot.times p := by comp
@[rcomb] theorem r_Calc_Gen_omegaA {f0 : γ → Pat → Calc.Gen.Ans} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Calc.Gen.omegaA (f0 c) (a1 c) := by rel
@[rcomb] theorem r_Calc_Gen_firstA {f0 : γ → ℕ → Calc.Gen.Ans} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Calc.Gen.firstA (f0 c) (a1 c) := by 
  have k : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => @Calc.Gen.firstA (f0 p.1) p.2 := by rel_rec fun p => p.2
  exact k.sub (RC.id.pair h1) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Calc_Gen_sumA {f0 : γ → Pat → Calc.Gen.Ans} {a1 : γ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Calc.Gen.sumA (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Calc_Gen_backA {f0 : γ → Pat → Calc.Gen.Ans} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Calc.Gen.backA (f0 c) (a1 c) := by rel
@[rcomp] theorem c_Calc_Gen_askF : Computable fun p : ℕ × Pat => @Calc.Gen.askF p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_Calc_Gen_cmpT : Computable fun p : Pat × Pat => @Calc.Gen.cmpT p.1 p.2 := by comp
@[rcomp] theorem c_OmegaLinedSeeds_rowSyntax : Computable fun p : ℕ × (LogicUnity.TrackA.Raw.Row × ℕ) => @OmegaLinedSeeds.rowSyntax p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_Count_subs : Computable fun p : ℕ => @Calc.Gen.Count.subs p := by comp_rec fun p => p
@[rcomp] theorem c_Calc_Gen_Count_rowsAt : Computable fun p : ℕ => @Calc.Gen.Count.rowsAt p := by comp
@[rcomp] theorem c_Calc_Gen_Count_tapes : Computable fun p : ℕ => @Calc.Gen.Count.tapes p := by comp_rec fun p => p
end LogicUnity.CrossRepo.RoadCrossRoot.Comp

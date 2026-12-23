import LogicUnity.CrossRepo.RoadCrossRootMainComp
import LogicUnity.CrossRepo.RoadCrossRootWqoYall
/-!
# The types of the wide blocks as `Primcodable` types

The mutual types `Wide.At` (epsilon numbers) and `Wide.Tm` (terms), each with a bijective code, and the notes `Wide.It` of the reader. Written by `computable-2/scratch/wtype.py`.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA LogicUnity.TrackA.Raw Encodable
open Calc.Gen.Wide (At Tm)
variable {β γ σ τ ρ : Type} [Primcodable β] [Primcodable γ] [Primcodable σ] [Primcodable τ] [Primcodable ρ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

mutual
noncomputable def watCode : At → ℕ
  | .sd => 0
  | .ix c => 2*wtmCode c+1
  | .mv i p q c => 2*Nat.pair i (Nat.pair (watCode p) (Nat.pair (watCode q) (wtmCode c)))+2
noncomputable def wtmCode : Tm → ℕ
  | .z => 0
  | .pw e r => 2*Nat.pair (wtmCode e) (wtmCode r)+1
  | .at a r => 2*Nat.pair (watCode a) (wtmCode r)+2
end
mutual
theorem wat_inj' : ∀ a b, watCode a = watCode b → a = b
  | .sd,.sd,_ => rfl
  | .sd,.ix _,h => by simp only [watCode] at h; omega
  | .sd,.mv _ _ _ _,h => by simp only [watCode] at h; omega
  | .ix _,.sd,h => by simp only [watCode] at h; omega
  | .mv _ _ _ _,.sd,h => by simp only [watCode] at h; omega
  | .ix _,.mv _ _ _ _,h => by simp only [watCode] at h; omega
  | .mv _ _ _ _,.ix _,h => by simp only [watCode] at h; omega
  | .ix c,.ix d,h => by
    simp only [watCode] at h
    rw [wtm_inj' c d (by omega)]
  | .mv i p q c,.mv i2 p2 q2 c2,h => by
    simp only [watCode] at h
    have h := Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel h)
    simp only [Nat.pair_eq_pair] at h
    rw [h.1,wat_inj' p p2 h.2.1,wat_inj' q q2 h.2.2.1,wtm_inj' c c2 h.2.2.2]
theorem wtm_inj' : ∀ a b, wtmCode a = wtmCode b → a = b
  | .z,.z,_ => rfl
  | .z,.pw _ _,h => by simp only [wtmCode] at h; omega
  | .z,.at _ _,h => by simp only [wtmCode] at h; omega
  | .pw _ _,.z,h => by simp only [wtmCode] at h; omega
  | .at _ _,.z,h => by simp only [wtmCode] at h; omega
  | .pw _ _,.at _ _,h => by simp only [wtmCode] at h; omega
  | .at _ _,.pw _ _,h => by simp only [wtmCode] at h; omega
  | .pw e r,.pw e2 r2,h => by
    simp only [wtmCode] at h
    have h := Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel h)
    simp only [Nat.pair_eq_pair] at h
    rw [wtm_inj' e e2 h.1,wtm_inj' r r2 h.2]
  | .at a r,.at a2 r2,h => by
    simp only [wtmCode] at h
    have h := Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel h)
    simp only [Nat.pair_eq_pair] at h
    rw [wat_inj' a a2 h.1,wtm_inj' r r2 h.2]
end
theorem wat_inj : Function.Injective watCode := fun a b => wat_inj' a b
theorem wtm_inj : Function.Injective wtmCode := fun a b => wtm_inj' a b
theorem wat_all (n : ℕ) : (∃ a, watCode a = n) ∧ ∃ t, wtmCode t = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases q0 : n = 0
    · subst q0; exact ⟨⟨.sd,by rw [watCode]⟩,⟨.z,by rw [wtmCode]⟩⟩
    obtain ⟨t,j,rfl,hj⟩ : ∃ t j, n = 2*t+1+j ∧ j < 2 := ⟨(n-1)/2,(n-1)%2,by omega,by omega⟩
    obtain ⟨a,b,rfl,ha,hb⟩ := ups t
    by_cases p0 : j = 0
    · subst p0
      obtain ⟨c,hc⟩ := (ih (Nat.pair a b) (by omega)).2
      obtain ⟨e,he⟩ := (ih a (by omega)).2
      obtain ⟨r,hr⟩ := (ih b (by omega)).2
      exact ⟨⟨.ix c,by rw [watCode,hc]⟩,⟨.pw e r,by rw [wtmCode,he,hr]⟩⟩
    · obtain rfl : j = 1 := by omega
      obtain ⟨x,y,rfl,hx,hy⟩ := ups b
      obtain ⟨u,v,rfl,hu,hv⟩ := ups y
      obtain ⟨p,hp⟩ := (ih x (by omega)).1
      obtain ⟨q,hq⟩ := (ih u (by omega)).1
      obtain ⟨c,hc⟩ := (ih v (by omega)).2
      obtain ⟨e,he⟩ := (ih a (by omega)).1
      obtain ⟨r,hr⟩ := (ih (Nat.pair x (Nat.pair u v)) (by omega)).2
      exact ⟨⟨.mv a p q c,by rw [watCode,hp,hq,hc]⟩,⟨.at e r,by rw [wtmCode,he,hr]⟩⟩
noncomputable instance : Primcodable At := ofCode watCode ⟨wat_inj,fun n => (wat_all n).1⟩
instance : Full At := ofCode_full ⟨wat_inj,fun n => (wat_all n).1⟩
noncomputable instance : Primcodable Tm := ofCode wtmCode ⟨wtm_inj,fun n => (wat_all n).2⟩
instance : Full Tm := ofCode_full ⟨wtm_inj,fun n => (wat_all n).2⟩
theorem wat_eix (c : Tm) : encode (At.ix c) = 2*encode c+1 := by show watCode _ = _; rw [watCode]; rfl
theorem wat_emv (i p q c) : encode (At.mv i p q c) = 2*Nat.pair i (Nat.pair (encode p) (Nat.pair (encode q) (encode c)))+2 := by show watCode _ = _; rw [watCode]; rfl
theorem wtm_epw (e r : Tm) : encode (Tm.pw e r) = 2*Nat.pair (encode e) (encode r)+1 := by show wtmCode _ = _; rw [wtmCode]; rfl
theorem wtm_eat (a : At) (r : Tm) : encode (Tm.at a r) = 2*Nat.pair (encode a) (encode r)+2 := by show wtmCode _ = _; rw [wtmCode]; rfl
/-! ### `At` -/
abbrev watV : Type := Unit ⊕ Tm ⊕ (ℕ × At × At × Tm)
def watMk : watV → At
  | .inl () => .sd
  | .inr (.inl x0) => .ix x0
  | .inr (.inr ((x0,x1,x2,x3))) => .mv x0 x1 x2 x3
def watView : At → watV
  | .sd  => .inl ()
  | .ix x0 => .inr (.inl x0)
  | .mv x0 x1 x2 x3 => .inr (.inr ((x0,x1,x2,x3)))
theorem wat_mkview (t : At) : watMk (watView t) = t := by cases t <;> rfl
theorem wat_viewmk (v : watV) : watView (watMk v) = v := by
  rcases v with ⟨_⟩ | _ | ⟨_,_,_,_⟩ <;> rfl
theorem wat_mk_comp : Computable (watMk : watV → At) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : watV => match v with | .inl _ => 0 | .inr (.inl c) => 2*encode c+1 | .inr (.inr p) => 2*Nat.pair p.1 (Nat.pair (encode p.2.1) (Nat.pair (encode p.2.2.1) (encode p.2.2.2)))+2) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨_⟩ | _ | ⟨_,_,_,_⟩ 
    · show watCode .sd = _; rw [watCode]
    · exact wat_eix _
    · exact wat_emv _ _ _ _
theorem wat_view_comp : Computable (watView : At → watV) := inv_comp wat_mk_comp wat_viewmk wat_mkview
@[rcomp] theorem wat_ix : Computable fun p : Tm => (.ix p : At) := by
  have h : Computable fun p : Tm => (.inr (.inl p) : watV) := by comp
  exact wat_mk_comp.comp h
@[rcomp] theorem wat_mv : Computable fun p : ℕ × At × At × Tm => (.mv p.1 p.2.1 p.2.2.1 p.2.2.2 : At) := by
  have h : Computable fun p : ℕ × At × At × Tm => (.inr (.inr (p)) : watV) := by comp
  exact wat_mk_comp.comp h
def wat_d0 : At → Option (Unit)
  | .sd => some ()
  | _ => none
theorem wat_d0_comp : Computable (wat_d0 : At → Option (Unit)) := by
  have h : Computable fun v : watV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp wat_view_comp).of_eq fun t => by cases t <;> rfl
def wat_d1 : At → Option (Tm)
  | .ix x0 => some x0
  | _ => none
theorem wat_d1_comp : Computable (wat_d1 : At → Option (Tm)) := by
  have h : Computable fun v : watV => (match v with | .inr (.inl x) => some x | _ => none : Option (Tm)) := by comp
  exact (h.comp wat_view_comp).of_eq fun t => by cases t <;> rfl
def wat_d2 : At → Option (ℕ × At × At × Tm)
  | .mv x0 x1 x2 x3 => some (x0,x1,x2,x3)
  | _ => none
theorem wat_d2_comp : Computable (wat_d2 : At → Option (ℕ × At × At × Tm)) := by
  have h : Computable fun v : watV => (match v with | .inr (.inr (x)) => some x | _ => none : Option (ℕ × At × At × Tm)) := by comp
  exact (h.comp wat_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.watCases {t : γ → At} {f0 : γ → σ} {f1 : γ → Tm → σ} {f2 : γ → ℕ → At → At → Tm → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .sd) R f0)
    (h1 : RC F (fun p : γ × (Tm) => I p.1 ∧ t p.1 = .ix p.2) (fun p => R p.1) fun p => f1 p.1 p.2)
    (h2 : RC F (fun p : γ × (ℕ × At × At × Tm) => I p.1 ∧ t p.1 = .mv p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :
    RC F I R fun c => At.casesOn (motive_1:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) := by
  refine RC.stepU (o:=fun c => wat_d0 (t c)) ((h.app wat_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [wat_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [wat_d0])
  refine RC.step (o:=fun c => wat_d1 (t c)) (f:=fun c p => f1 c p) ((h.app wat_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wat_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wat_d1] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wat_d2 (t c)) (f:=fun c p => f2 c p.1 p.2.1 p.2.2.1 p.2.2.2) ((h.app wat_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wat_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wat_d2] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [wat_d0,wat_d1,wat_d2]
/-! ### `Tm` -/
abbrev wtmV : Type := Unit ⊕ (Tm × Tm) ⊕ (At × Tm)
def wtmMk : wtmV → Tm
  | .inl () => .z
  | .inr (.inl (x0,x1)) => .pw x0 x1
  | .inr (.inr ((x0,x1))) => .at x0 x1
def wtmView : Tm → wtmV
  | .z  => .inl ()
  | .pw x0 x1 => .inr (.inl (x0,x1))
  | .at x0 x1 => .inr (.inr ((x0,x1)))
theorem wtm_mkview (t : Tm) : wtmMk (wtmView t) = t := by cases t <;> rfl
theorem wtm_viewmk (v : wtmV) : wtmView (wtmMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
theorem wtm_mk_comp : Computable (wtmMk : wtmV → Tm) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : wtmV => match v with | .inl _ => 0 | .inr (.inl p) => 2*Nat.pair (encode p.1) (encode p.2)+1 | .inr (.inr p) => 2*Nat.pair (encode p.1) (encode p.2)+2) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨_⟩ | ⟨_,_⟩ | ⟨_,_⟩ 
    · show wtmCode .z = _; rw [wtmCode]
    · exact wtm_epw _ _
    · exact wtm_eat _ _
theorem wtm_view_comp : Computable (wtmView : Tm → wtmV) := inv_comp wtm_mk_comp wtm_viewmk wtm_mkview
@[rcomp] theorem wtm_pw : Computable fun p : Tm × Tm => (.pw p.1 p.2 : Tm) := by
  have h : Computable fun p : Tm × Tm => (.inr (.inl p) : wtmV) := by comp
  exact wtm_mk_comp.comp h
@[rcomp] theorem wtm_at : Computable fun p : At × Tm => (.at p.1 p.2 : Tm) := by
  have h : Computable fun p : At × Tm => (.inr (.inr (p)) : wtmV) := by comp
  exact wtm_mk_comp.comp h
def wtm_d0 : Tm → Option (Unit)
  | .z => some ()
  | _ => none
theorem wtm_d0_comp : Computable (wtm_d0 : Tm → Option (Unit)) := by
  have h : Computable fun v : wtmV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp wtm_view_comp).of_eq fun t => by cases t <;> rfl
def wtm_d1 : Tm → Option (Tm × Tm)
  | .pw x0 x1 => some (x0,x1)
  | _ => none
theorem wtm_d1_comp : Computable (wtm_d1 : Tm → Option (Tm × Tm)) := by
  have h : Computable fun v : wtmV => (match v with | .inr (.inl x) => some x | _ => none : Option (Tm × Tm)) := by comp
  exact (h.comp wtm_view_comp).of_eq fun t => by cases t <;> rfl
def wtm_d2 : Tm → Option (At × Tm)
  | .at x0 x1 => some (x0,x1)
  | _ => none
theorem wtm_d2_comp : Computable (wtm_d2 : Tm → Option (At × Tm)) := by
  have h : Computable fun v : wtmV => (match v with | .inr (.inr (x)) => some x | _ => none : Option (At × Tm)) := by comp
  exact (h.comp wtm_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.wtmCases {t : γ → Tm} {f0 : γ → σ} {f1 : γ → Tm → Tm → σ} {f2 : γ → At → Tm → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .z) R f0)
    (h1 : RC F (fun p : γ × (Tm × Tm) => I p.1 ∧ t p.1 = .pw p.2.1 p.2.2) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2)
    (h2 : RC F (fun p : γ × (At × Tm) => I p.1 ∧ t p.1 = .at p.2.1 p.2.2) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) :
    RC F I R fun c => Tm.casesOn (motive_2:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) := by
  refine RC.stepU (o:=fun c => wtm_d0 (t c)) ((h.app wtm_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [wtm_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [wtm_d0])
  refine RC.step (o:=fun c => wtm_d1 (t c)) (f:=fun c p => f1 c p.1 p.2) ((h.app wtm_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wtm_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wtm_d1] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wtm_d2 (t c)) (f:=fun c p => f2 c p.1 p.2) ((h.app wtm_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wtm_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wtm_d2] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [wtm_d0,wtm_d1,wtm_d2]
/-! ### `Calc.Gen.Wide.It` -/
abbrev witV : Type := Pat ⊕ Pat ⊕ (ℕ × (Option ℕ) × (Option ℕ) × (Option (ℕ × ℕ)) × (Option Pat))
def witMk : witV → Calc.Gen.Wide.It
  | .inl x0 => .has x0
  | .inr (.inl x0) => .hit x0
  | .inr (.inr ((x0,x1,x2,x3,x4))) => .ent x0 x1 x2 x3 x4
def witView : Calc.Gen.Wide.It → witV
  | .has x0 => .inl x0
  | .hit x0 => .inr (.inl x0)
  | .ent x0 x1 x2 x3 x4 => .inr (.inr ((x0,x1,x2,x3,x4)))
theorem wit_mkview (t : Calc.Gen.Wide.It) : witMk (witView t) = t := by cases t <;> rfl
theorem wit_viewmk (v : witV) : witView (witMk v) = v := by
  rcases v with _ | _ | ⟨_,_,_,_,_⟩ <;> rfl
def witEquiv : Calc.Gen.Wide.It ≃ witV := ⟨witView,witMk,wit_mkview,wit_viewmk⟩
noncomputable instance : Primcodable (Calc.Gen.Wide.It) := Primcodable.ofEquiv _ witEquiv
theorem wit_view_comp : Computable (witView : Calc.Gen.Wide.It → witV) := (Primrec.of_equiv (e:=witEquiv)).to_comp
theorem wit_mk_comp : Computable (witMk : witV → Calc.Gen.Wide.It) := (Primrec.of_equiv_symm (e:=witEquiv)).to_comp
@[rcomp] theorem wit_has : Computable fun p : Pat => (.has p : Calc.Gen.Wide.It) := by
  have h : Computable fun p : Pat => (.inl p : witV) := by comp
  exact wit_mk_comp.comp h
@[rcomp] theorem wit_hit : Computable fun p : Pat => (.hit p : Calc.Gen.Wide.It) := by
  have h : Computable fun p : Pat => (.inr (.inl p) : witV) := by comp
  exact wit_mk_comp.comp h
@[rcomp] theorem wit_ent : Computable fun p : ℕ × (Option ℕ) × (Option ℕ) × (Option (ℕ × ℕ)) × (Option Pat) => (.ent p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 : Calc.Gen.Wide.It) := by
  have h : Computable fun p : ℕ × (Option ℕ) × (Option ℕ) × (Option (ℕ × ℕ)) × (Option Pat) => (.inr (.inr (p)) : witV) := by comp
  exact wit_mk_comp.comp h
def wit_d0 : Calc.Gen.Wide.It → Option (Pat)
  | .has x0 => some x0
  | _ => none
theorem wit_d0_comp : Computable (wit_d0 : Calc.Gen.Wide.It → Option (Pat)) := by
  have h : Computable fun v : witV => (match v with | .inl x => some x | _ => none : Option (Pat)) := by comp
  exact (h.comp wit_view_comp).of_eq fun t => by cases t <;> rfl
def wit_d1 : Calc.Gen.Wide.It → Option (Pat)
  | .hit x0 => some x0
  | _ => none
theorem wit_d1_comp : Computable (wit_d1 : Calc.Gen.Wide.It → Option (Pat)) := by
  have h : Computable fun v : witV => (match v with | .inr (.inl x) => some x | _ => none : Option (Pat)) := by comp
  exact (h.comp wit_view_comp).of_eq fun t => by cases t <;> rfl
def wit_d2 : Calc.Gen.Wide.It → Option (ℕ × (Option ℕ) × (Option ℕ) × (Option (ℕ × ℕ)) × (Option Pat))
  | .ent x0 x1 x2 x3 x4 => some (x0,x1,x2,x3,x4)
  | _ => none
theorem wit_d2_comp : Computable (wit_d2 : Calc.Gen.Wide.It → Option (ℕ × (Option ℕ) × (Option ℕ) × (Option (ℕ × ℕ)) × (Option Pat))) := by
  have h : Computable fun v : witV => (match v with | .inr (.inr (x)) => some x | _ => none : Option (ℕ × (Option ℕ) × (Option ℕ) × (Option (ℕ × ℕ)) × (Option Pat))) := by comp
  exact (h.comp wit_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.witCases {t : γ → Calc.Gen.Wide.It} {f0 : γ → Pat → σ} {f1 : γ → Pat → σ} {f2 : γ → ℕ → (Option ℕ) → (Option ℕ) → (Option (ℕ × ℕ)) → (Option Pat) → σ} (h : RC F I R t)
    (h0 : RC F (fun p : γ × (Pat) => I p.1 ∧ t p.1 = .has p.2) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h1 : RC F (fun p : γ × (Pat) => I p.1 ∧ t p.1 = .hit p.2) (fun p => R p.1) fun p => f1 p.1 p.2)
    (h2 : RC F (fun p : γ × (ℕ × (Option ℕ) × (Option ℕ) × (Option (ℕ × ℕ)) × (Option Pat)) => I p.1 ∧ t p.1 = .ent p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :
    RC F I R fun c => Calc.Gen.Wide.It.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) := by
  refine RC.step (o:=fun c => wit_d0 (t c)) (f:=fun c p => f0 c p) ((h.app wit_d0_comp).mono fun c h => h) (h0.mono fun p h => ⟨h.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wit_d0] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wit_d0] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wit_d1 (t c)) (f:=fun c p => f1 c p) ((h.app wit_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wit_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wit_d1] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => wit_d2 (t c)) (f:=fun c p => f2 c p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ((h.app wit_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [wit_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [wit_d2] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [wit_d0,wit_d1,wit_d2]

mutual
def watSz : At → ℕ
  | .sd => 1
  | .ix c => wtmSz c+1
  | .mv _ p q c => watSz p+watSz q+wtmSz c+1
def wtmSz : Tm → ℕ
  | .z => 1
  | .pw e r => wtmSz e+wtmSz r+1
  | .at a r => watSz a+wtmSz r+1
end
instance : Sz At := ⟨watSz⟩
instance : Sz Tm := ⟨wtmSz⟩
@[simp] theorem watSz_sd : tsz At.sd = 1 := by show watSz _ = _; rw [watSz]
@[simp] theorem watSz_ix (c : Tm) : tsz (At.ix c) = tsz c+1 := by show watSz _ = _; rw [watSz]; rfl
@[simp] theorem watSz_mv (i p q c) : tsz (At.mv i p q c) = tsz p+tsz q+tsz c+1 := by show watSz _ = _; rw [watSz]; rfl
@[simp] theorem wtmSz_z : tsz Tm.z = 1 := by show wtmSz _ = _; rw [wtmSz]
@[simp] theorem wtmSz_pw (e r : Tm) : tsz (Tm.pw e r) = tsz e+tsz r+1 := by show wtmSz _ = _; rw [wtmSz]; rfl
@[simp] theorem wtmSz_at (a : At) (r : Tm) : tsz (Tm.at a r) = tsz a+tsz r+1 := by show wtmSz _ = _; rw [wtmSz]; rfl
end LogicUnity.CrossRepo.RoadCrossRoot.Comp

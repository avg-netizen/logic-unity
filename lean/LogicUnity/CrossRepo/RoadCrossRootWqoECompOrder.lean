import LogicUnity.CrossRepo.RoadCrossRootOrdETestComp
import LogicUnity.CrossRepo.RoadCrossRootWqoEOrd
import LogicUnity.CrossRepo.RoadCrossRootOpsReachComp
/-!
# CROSS-ROOT: the orders behind `covE` and `covA` as computable functions

* `c_oLp`, `c_tmLe`, `c_wle`, `c_dlB`: the four orders on leaves (notes, terms of gaps, terms of wide blocks, rows of the chain cones) are `Computable`; `oLe_eq`, `wtm_le_eq`, `dlB_iff`: they are the orders used before.
* `G`: one type for the codes of all terms, with a bijective code; `cp`: all comparisons as one function with a budget and a mode, `c_cp`: it is `Computable`.
That `cp` is the order of `covE` and of `covA` is shown in `RoadCrossRootWqoEComp`.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open LogicUnity.CrossRepo.RoadCrossRoot.Walk Calc.Gen Open Encodable
open Calc.Gen.Wide (At Tm)
variable {β γ σ τ ρ : Type} [Primcodable β] [Primcodable γ] [Primcodable σ] [Primcodable τ] [Primcodable ρ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

/-! ## Terms below ε₀ and the terms of the reader -/

/-- `oLe`, with the coefficients compared as natural numbers. -/
def oLp (a : ONote) : ONote → Bool
  | .zero => decide (a = .zero)
  | .oadd e n r => (oLp a e || oLp a r) || match a with
    | .zero => true
    | .oadd e' n' r' => (oLp e' e && decide ((n':ℕ) ≤ (n:ℕ))) && oLp r' r
theorem oLp_eq : ∀ (b a : ONote), oLe a b = oLp a b
  | .zero, a => by cases a <;> simp [oLe,oLp]
  | .oadd e n r, a => by cases a <;> simp [oLe,oLp,oLp_eq e,oLp_eq r]
@[rcomp] theorem c_oLp : Computable fun p : ONote × ONote => oLp p.1 p.2 := by comp_rec fun p => tsz p.2
@[rceq] theorem oLe_eq (a b : ONote) : oLe a b = oLp a b := oLp_eq b a
@[rcomp] theorem c_tmLe : Computable fun p : Compose.Tm × Compose.Tm => Calc.Gen.tmLe p.1 p.2 := by comp_rec fun p => tsz p.2

/-! ## Terms of wide blocks -/

/-- `Tm.le` and `At.has` as one function with a budget. -/
def wle : ℕ → Tm → Tm ⊕ At → Bool
  | 0, _, _ => false
  | n+1, s, .inl t => match t with
    | .z => decide (s = .z)
    | .pw e t => (s.cuts.any fun p => wle n p.1 (.inl e) && wle n p.2 (.inl t)) || match s with
      | .pw e' t' => wle n e' (.inl e) && wle n t' (.inl t)
      | _ => false
    | .at a t => s.cuts.any fun p => wle n p.1 (.inr a) && wle n p.2 (.inl t)
  | n+1, s, .inr a => match a with
    | .sd => decide (s = .z) || decide (s = .at .sd .z)
    | .ix c => wle n s (.inl c) || match s with
      | .at (.ix c') r => decide (r = .z) && wle n c' (.inl c)
      | _ => false
    | .mv i p q c => (wle n s (.inr p) || (wle n s (.inr q) || wle n s (.inl c))) || match s with
      | .at (.ix c') r => decide (r = .z) && wle n c' (.inl c)
      | .at (.mv i' p' q' c') r => decide (r = .z) && ((decide (i' ≤ i) && wle n (.at p' .z) (.inr p)) && (wle n (.at q' .z) (.inr q) && wle n c' (.inl c)))
      | _ => false
theorem wle_eq : ∀ n, (∀ s t, tsz t ≤ n → wle n s (.inl t) = Tm.le s t) ∧ ∀ s a, tsz a ≤ n → wle n s (.inr a) = At.has s a
  | 0 => ⟨fun s t h => by cases t <;> simp at h,fun s a h => by cases a <;> simp at h⟩
  | n+1 => by
    obtain ⟨i,j⟩ := wle_eq n
    constructor
    · intro s t h
      cases t with
      | z => rw [wle]; cases s <;> simp [Tm.le]
      | pw e t =>
        simp only [wtmSz_pw] at h
        have a := fun s => i s e (by omega)
        have b := fun s => i s t (by omega)
        cases s <;> simp only [wle,Tm.le,a,b]
      | «at» e t =>
        simp only [wtmSz_at] at h
        have a := fun s => j s e (by omega)
        have b := fun s => i s t (by omega)
        rw [wle,Tm.le]; simp only [a,b]
    · intro s t h
      cases t with
      | sd => rcases s with _|_|⟨_|_|_,_|_|_⟩ <;> simp [wle,At.has]
      | ix c =>
        simp only [watSz_ix] at h
        have a := fun s => i s c (by omega)
        rcases s with _|_|⟨_|_|_,_|_|_⟩ <;> simp [wle,At.has,a]
      | mv k p q c =>
        simp only [watSz_mv] at h
        have a := fun s => i s c (by omega)
        have b := fun s => j s p (by omega)
        have d := fun s => j s q (by omega)
        rcases s with _|_|⟨_|_|_,_|_|_⟩ <;> simp [wle,At.has,a,b,d]
@[rcomp] theorem c_cuts : Computable fun p : Tm => Tm.cuts p := by comp_rec fun p => tsz p
@[rcomp] theorem c_wle : Computable fun p : ℕ × Tm × (Tm ⊕ At) => wle p.1 p.2.1 p.2.2 := by comp_rec fun p => p.1
theorem pr (a b : ℕ) : a+b ≤ Nat.pair a b := Nat.add_le_pair a b
mutual
theorem wat_bd : ∀ a : At, tsz a ≤ 3*watCode a+1
  | .sd => by simp
  | .ix c => by have := wtm_bd c; simp only [watSz_ix,watCode]; omega
  | .mv i p q c => by
    have := wat_bd p; have := wat_bd q; have := wtm_bd c
    have := pr i (Nat.pair (watCode p) (Nat.pair (watCode q) (wtmCode c)))
    have := pr (watCode p) (Nat.pair (watCode q) (wtmCode c))
    have := pr (watCode q) (wtmCode c)
    simp only [watSz_mv,watCode]; omega
theorem wtm_bd : ∀ t : Tm, tsz t ≤ 3*wtmCode t+1
  | .z => by simp
  | .pw e r => by have := wtm_bd e; have := wtm_bd r; have := pr (wtmCode e) (wtmCode r); simp only [wtmSz_pw,wtmCode]; omega
  | .at a r => by have := wat_bd a; have := wtm_bd r; have := pr (watCode a) (wtmCode r); simp only [wtmSz_at,wtmCode]; omega
end
@[rceq] theorem wtm_le_eq (s t : Tm) : Tm.le s t = wle (3*encode t+1) s (.inl t) := ((wle_eq _).1 s t (wtm_bd t)).symm

/-! ## The order of the chain cones by the rows -/

/-! ### `Shape.Kd` -/
abbrev skdV : Type := Unit ⊕ Unit ⊕ ℕ ⊕ ℕ ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ Unit
def skdMk : skdV → Shape.Kd
  | .inl () => .B
  | .inr (.inl ()) => .R
  | .inr (.inr (.inl x0)) => .N x0
  | .inr (.inr (.inr (.inl x0))) => .K x0
  | .inr (.inr (.inr (.inr (.inl x0)))) => .F x0
  | .inr (.inr (.inr (.inr (.inr (.inl (x0,x1)))))) => .S x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inr (())))))) => .V
def skdView : Shape.Kd → skdV
  | .B  => .inl ()
  | .R  => .inr (.inl ())
  | .N x0 => .inr (.inr (.inl x0))
  | .K x0 => .inr (.inr (.inr (.inl x0)))
  | .F x0 => .inr (.inr (.inr (.inr (.inl x0))))
  | .S x0 x1 => .inr (.inr (.inr (.inr (.inr (.inl (x0,x1))))))
  | .V  => .inr (.inr (.inr (.inr (.inr (.inr (()))))))
theorem skd_mkview (t : Shape.Kd) : skdMk (skdView t) = t := by cases t <;> rfl
theorem skd_viewmk (v : skdV) : skdView (skdMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_⟩ | _ | _ | _ | ⟨_,_⟩ | ⟨_⟩ <;> rfl
def skdEquiv : Shape.Kd ≃ skdV := ⟨skdView,skdMk,skd_mkview,skd_viewmk⟩
noncomputable instance : Primcodable (Shape.Kd) := Primcodable.ofEquiv _ skdEquiv
theorem skd_view_comp : Computable (skdView : Shape.Kd → skdV) := (Primrec.of_equiv (e:=skdEquiv)).to_comp
theorem skd_mk_comp : Computable (skdMk : skdV → Shape.Kd) := (Primrec.of_equiv_symm (e:=skdEquiv)).to_comp
@[rcomp] theorem skd_N : Computable fun p : ℕ => (.N p : Shape.Kd) := by
  have h : Computable fun p : ℕ => (.inr (.inr (.inl p)) : skdV) := by comp
  exact skd_mk_comp.comp h
@[rcomp] theorem skd_K : Computable fun p : ℕ => (.K p : Shape.Kd) := by
  have h : Computable fun p : ℕ => (.inr (.inr (.inr (.inl p))) : skdV) := by comp
  exact skd_mk_comp.comp h
@[rcomp] theorem skd_F : Computable fun p : ℕ => (.F p : Shape.Kd) := by
  have h : Computable fun p : ℕ => (.inr (.inr (.inr (.inr (.inl p)))) : skdV) := by comp
  exact skd_mk_comp.comp h
@[rcomp] theorem skd_S : Computable fun p : ℕ × ℕ => (.S p.1 p.2 : Shape.Kd) := by
  have h : Computable fun p : ℕ × ℕ => (.inr (.inr (.inr (.inr (.inr (.inl p))))) : skdV) := by comp
  exact skd_mk_comp.comp h
def skd_d0 : Shape.Kd → Option (Unit)
  | .B => some ()
  | _ => none
theorem skd_d0_comp : Computable (skd_d0 : Shape.Kd → Option (Unit)) := by
  have h : Computable fun v : skdV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp skd_view_comp).of_eq fun t => by cases t <;> rfl
def skd_d1 : Shape.Kd → Option (Unit)
  | .R => some ()
  | _ => none
theorem skd_d1_comp : Computable (skd_d1 : Shape.Kd → Option (Unit)) := by
  have h : Computable fun v : skdV => (match v with | .inr (.inl x) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp skd_view_comp).of_eq fun t => by cases t <;> rfl
def skd_d2 : Shape.Kd → Option (ℕ)
  | .N x0 => some x0
  | _ => none
theorem skd_d2_comp : Computable (skd_d2 : Shape.Kd → Option (ℕ)) := by
  have h : Computable fun v : skdV => (match v with | .inr (.inr (.inl x)) => some x | _ => none : Option (ℕ)) := by comp
  exact (h.comp skd_view_comp).of_eq fun t => by cases t <;> rfl
def skd_d3 : Shape.Kd → Option (ℕ)
  | .K x0 => some x0
  | _ => none
theorem skd_d3_comp : Computable (skd_d3 : Shape.Kd → Option (ℕ)) := by
  have h : Computable fun v : skdV => (match v with | .inr (.inr (.inr (.inl x))) => some x | _ => none : Option (ℕ)) := by comp
  exact (h.comp skd_view_comp).of_eq fun t => by cases t <;> rfl
def skd_d4 : Shape.Kd → Option (ℕ)
  | .F x0 => some x0
  | _ => none
theorem skd_d4_comp : Computable (skd_d4 : Shape.Kd → Option (ℕ)) := by
  have h : Computable fun v : skdV => (match v with | .inr (.inr (.inr (.inr (.inl x)))) => some x | _ => none : Option (ℕ)) := by comp
  exact (h.comp skd_view_comp).of_eq fun t => by cases t <;> rfl
def skd_d5 : Shape.Kd → Option (ℕ × ℕ)
  | .S x0 x1 => some (x0,x1)
  | _ => none
theorem skd_d5_comp : Computable (skd_d5 : Shape.Kd → Option (ℕ × ℕ)) := by
  have h : Computable fun v : skdV => (match v with | .inr (.inr (.inr (.inr (.inr (.inl x))))) => some x | _ => none : Option (ℕ × ℕ)) := by comp
  exact (h.comp skd_view_comp).of_eq fun t => by cases t <;> rfl
def skd_d6 : Shape.Kd → Option (Unit)
  | .V => some ()
  | _ => none
theorem skd_d6_comp : Computable (skd_d6 : Shape.Kd → Option (Unit)) := by
  have h : Computable fun v : skdV => (match v with | .inr (.inr (.inr (.inr (.inr (.inr (x)))))) => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp skd_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.skdCases {t : γ → Shape.Kd} {f0 : γ → σ} {f1 : γ → σ} {f2 : γ → ℕ → σ} {f3 : γ → ℕ → σ} {f4 : γ → ℕ → σ} {f5 : γ → ℕ → ℕ → σ} {f6 : γ → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .B) R f0)
    (h1 : RC F (fun c => I c ∧ t c = .R) R f1)
    (h2 : RC F (fun p : γ × (ℕ) => I p.1 ∧ t p.1 = .N p.2) (fun p => R p.1) fun p => f2 p.1 p.2)
    (h3 : RC F (fun p : γ × (ℕ) => I p.1 ∧ t p.1 = .K p.2) (fun p => R p.1) fun p => f3 p.1 p.2)
    (h4 : RC F (fun p : γ × (ℕ) => I p.1 ∧ t p.1 = .F p.2) (fun p => R p.1) fun p => f4 p.1 p.2)
    (h5 : RC F (fun p : γ × (ℕ × ℕ) => I p.1 ∧ t p.1 = .S p.2.1 p.2.2) (fun p => R p.1) fun p => f5 p.1 p.2.1 p.2.2)
    (h6 : RC F (fun c => I c ∧ t c = .V) R f6) :
    RC F I R fun c => Shape.Kd.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) (f3 c) (f4 c) (f5 c) (f6 c) := by
  refine RC.stepU (o:=fun c => skd_d0 (t c)) ((h.app skd_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [skd_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [skd_d0])
  refine RC.stepU (o:=fun c => skd_d1 (t c)) ((h.app skd_d1_comp).mono fun c h => h.1) (h1.mono fun c h => ⟨h.1.1,by have := h.2; revert this; cases t c <;> simp [skd_d1]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [skd_d1])
  refine RC.step (o:=fun c => skd_d2 (t c)) (f:=fun c p => f2 c p) ((h.app skd_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [skd_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [skd_d2] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => skd_d3 (t c)) (f:=fun c p => f3 c p) ((h.app skd_d3_comp).mono fun c h => h.1.1.1) (h3.mono fun p h => ⟨h.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [skd_d3] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [skd_d3] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => skd_d4 (t c)) (f:=fun c p => f4 c p) ((h.app skd_d4_comp).mono fun c h => h.1.1.1.1) (h4.mono fun p h => ⟨h.1.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [skd_d4] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [skd_d4] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => skd_d5 (t c)) (f:=fun c p => f5 c p.1 p.2) ((h.app skd_d5_comp).mono fun c h => h.1.1.1.1.1) (h5.mono fun p h => ⟨h.1.1.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [skd_d5] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [skd_d5] <;> rintro rfl <;> rfl)
  refine RC.stepU (o:=fun c => skd_d6 (t c)) ((h.app skd_d6_comp).mono fun c h => h.1.1.1.1.1.1) (h6.mono fun c h => ⟨h.1.1.1.1.1.1.1,by have := h.2; revert this; cases t c <;> simp [skd_d6]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [skd_d6])
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [skd_d0,skd_d1,skd_d2,skd_d3,skd_d4,skd_d5,skd_d6]

@[rcomp] theorem c_kdAt : Computable fun p : Pat × ℕ => Shape.kdAt p.1 p.2 := by comp
@[rcomp] theorem c_dep : Computable fun p : Pat × ℕ => Shape.dep (Shape.kdAt p.1) p.2 := by comp_rec fun p => p.2
@[rcomp] theorem c_lvl : Computable fun p : Pat × ℕ => Shape.lvl (Shape.kdAt p.1) p.2 := by comp_rec fun p => p.2

def kleB (a b : ℕ × ℕ) : Bool := decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 ≤ b.2))
/-- `Dl` as a computable test. -/
def dlB (Q P : Pat) : Bool := (List.range (P.length+1)).any fun k => decide (3 ≤ k) && ((List.range k).all fun i => decide (Shape.kdAt Q i = Shape.kdAt P i)) &&
  (decide (Q.length < k) || (decide (k ≤ Q.length) && (decide (Shape.dep (Shape.kdAt Q) k < Shape.dep (Shape.kdAt P) k) ||
    (decide (Shape.dep (Shape.kdAt Q) k = Shape.dep (Shape.kdAt P) k) && !(kleB (Shape.kno (Shape.kdAt P) k) (Shape.kno (Shape.kdAt Q) k))))))
theorem dlB_iff (Q P : Pat) : dlB Q P = true ↔ Dl Q P := by
  have e : ∀ a b, kleB a b = false ↔ ¬ Shape.kle a b := fun a b => by unfold kleB Shape.kle; rw [← Bool.not_eq_true]; simp
  unfold dlB Dl Shape.Dn
  simp only [List.any_eq_true,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',e]
  exact ⟨fun ⟨k,a,⟨b,c⟩,d⟩ => ⟨k,b,by omega,c,d⟩,fun ⟨k,b,a,c,d⟩ => ⟨k,by omega,⟨b,c⟩,d⟩⟩
@[rcomp] theorem c_kno : Computable fun p : Pat × ℕ => Shape.kno (Shape.kdAt p.1) p.2 := by comp
@[rcomp] theorem c_dlB : Computable fun p : Pat × Pat => dlB p.1 p.2 := by comp

/-! ## One type for all terms -/

/-- Codes of the terms: leaves of three kinds, and nodes with a label and two places. -/
inductive G
  | lw (t : Tm) | lg (A : Compose.Tm) | lc (P : Pat) | nd (i : ℕ) (a b : G)
noncomputable def gtCode : G → ℕ
  | .lw t => 4*encode t
  | .lg t => 4*encode t+1
  | .lc t => 4*encode t+2
  | .nd i a b => 4*Nat.pair i (Nat.pair (gtCode a) (gtCode b))+3
theorem gt_inj : Function.Injective gtCode := by
  intro x
  induction x with
  | lw t => intro y h; cases y <;> simp only [gtCode] at h <;> first | omega | exact congrArg _ (encode_injective (by omega))
  | lg t => intro y h; cases y <;> simp only [gtCode] at h <;> first | omega | exact congrArg _ (encode_injective (by omega))
  | lc t => intro y h; cases y <;> simp only [gtCode] at h <;> first | omega | exact congrArg _ (encode_injective (by omega))
  | nd i a b iha ihb =>
    intro y h
    cases y with
    | nd j c d =>
      simp only [gtCode] at h
      have h := Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel h)
      simp only [Nat.pair_eq_pair] at h
      rw [h.1,iha h.2.1,ihb h.2.2]
    | _ => simp only [gtCode] at h; omega
theorem gt_surj : Function.Surjective gtCode := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨t,j,rfl,hj⟩ : ∃ t j, n = 4*t+j ∧ j < 4 := ⟨n/4,n%4,by omega,by omega⟩
    obtain rfl|rfl|rfl|rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · obtain ⟨x,h⟩ := Full.surj (α:=Tm) t; exact ⟨.lw x,by rw [gtCode,h]; rfl⟩
    · obtain ⟨x,h⟩ := Full.surj (α:=Compose.Tm) t; exact ⟨.lg x,by rw [gtCode,h]⟩
    · obtain ⟨x,h⟩ := Full.surj (α:=Pat) t; exact ⟨.lc x,by rw [gtCode,h]⟩
    · obtain ⟨i,r,rfl,_,_⟩ := ups t
      obtain ⟨a,b,rfl,_,_⟩ := ups r
      obtain ⟨x,rfl⟩ := ih a (by omega)
      obtain ⟨y,rfl⟩ := ih b (by omega)
      exact ⟨.nd i x y,rfl⟩
noncomputable instance : Primcodable G := ofCode gtCode ⟨gt_inj,gt_surj⟩
/-! ### `G` -/
abbrev gtV : Type := Tm ⊕ Compose.Tm ⊕ Pat ⊕ (ℕ × G × G)
def gtMk : gtV → G
  | .inl x0 => .lw x0
  | .inr (.inl x0) => .lg x0
  | .inr (.inr (.inl x0)) => .lc x0
  | .inr (.inr (.inr ((x0,x1,x2)))) => .nd x0 x1 x2
def gtView : G → gtV
  | .lw x0 => .inl x0
  | .lg x0 => .inr (.inl x0)
  | .lc x0 => .inr (.inr (.inl x0))
  | .nd x0 x1 x2 => .inr (.inr (.inr ((x0,x1,x2))))
theorem gt_mkview (t : G) : gtMk (gtView t) = t := by cases t <;> rfl
theorem gt_viewmk (v : gtV) : gtView (gtMk v) = v := by
  rcases v with _ | _ | _ | ⟨_,_,_⟩ <;> rfl
theorem gt_mk_comp : Computable (gtMk : gtV → G) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : gtV => match v with | .inl t => 4*encode t | .inr (.inl t) => 4*encode t+1 | .inr (.inr (.inl t)) => 4*encode t+2 | .inr (.inr (.inr p)) => 4*Nat.pair p.1 (Nat.pair (encode p.2.1) (encode p.2.2))+3) ?_ fun v _ => ?_
  · rc
  · rcases v with _ | _ | _ | ⟨_,_,_⟩ <;> rfl
theorem gt_view_comp : Computable (gtView : G → gtV) := inv_comp gt_mk_comp gt_viewmk gt_mkview
@[rcomp] theorem gt_lw : Computable fun p : Tm => (.lw p : G) := by
  have h : Computable fun p : Tm => (.inl p : gtV) := by comp
  exact gt_mk_comp.comp h
@[rcomp] theorem gt_lg : Computable fun p : Compose.Tm => (.lg p : G) := by
  have h : Computable fun p : Compose.Tm => (.inr (.inl p) : gtV) := by comp
  exact gt_mk_comp.comp h
@[rcomp] theorem gt_lc : Computable fun p : Pat => (.lc p : G) := by
  have h : Computable fun p : Pat => (.inr (.inr (.inl p)) : gtV) := by comp
  exact gt_mk_comp.comp h
@[rcomp] theorem gt_nd : Computable fun p : ℕ × G × G => (.nd p.1 p.2.1 p.2.2 : G) := by
  have h : Computable fun p : ℕ × G × G => (.inr (.inr (.inr (p))) : gtV) := by comp
  exact gt_mk_comp.comp h
def gt_d0 : G → Option (Tm)
  | .lw x0 => some x0
  | _ => none
theorem gt_d0_comp : Computable (gt_d0 : G → Option (Tm)) := by
  have h : Computable fun v : gtV => (match v with | .inl x => some x | _ => none : Option (Tm)) := by comp
  exact (h.comp gt_view_comp).of_eq fun t => by cases t <;> rfl
def gt_d1 : G → Option (Compose.Tm)
  | .lg x0 => some x0
  | _ => none
theorem gt_d1_comp : Computable (gt_d1 : G → Option (Compose.Tm)) := by
  have h : Computable fun v : gtV => (match v with | .inr (.inl x) => some x | _ => none : Option (Compose.Tm)) := by comp
  exact (h.comp gt_view_comp).of_eq fun t => by cases t <;> rfl
def gt_d2 : G → Option (Pat)
  | .lc x0 => some x0
  | _ => none
theorem gt_d2_comp : Computable (gt_d2 : G → Option (Pat)) := by
  have h : Computable fun v : gtV => (match v with | .inr (.inr (.inl x)) => some x | _ => none : Option (Pat)) := by comp
  exact (h.comp gt_view_comp).of_eq fun t => by cases t <;> rfl
def gt_d3 : G → Option (ℕ × G × G)
  | .nd x0 x1 x2 => some (x0,x1,x2)
  | _ => none
theorem gt_d3_comp : Computable (gt_d3 : G → Option (ℕ × G × G)) := by
  have h : Computable fun v : gtV => (match v with | .inr (.inr (.inr (x))) => some x | _ => none : Option (ℕ × G × G)) := by comp
  exact (h.comp gt_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.gtCases {t : γ → G} {f0 : γ → Tm → σ} {f1 : γ → Compose.Tm → σ} {f2 : γ → Pat → σ} {f3 : γ → ℕ → G → G → σ} (h : RC F I R t)
    (h0 : RC F (fun p : γ × (Tm) => I p.1 ∧ t p.1 = .lw p.2) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h1 : RC F (fun p : γ × (Compose.Tm) => I p.1 ∧ t p.1 = .lg p.2) (fun p => R p.1) fun p => f1 p.1 p.2)
    (h2 : RC F (fun p : γ × (Pat) => I p.1 ∧ t p.1 = .lc p.2) (fun p => R p.1) fun p => f2 p.1 p.2)
    (h3 : RC F (fun p : γ × (ℕ × G × G) => I p.1 ∧ t p.1 = .nd p.2.1 p.2.2.1 p.2.2.2) (fun p => R p.1) fun p => f3 p.1 p.2.1 p.2.2.1 p.2.2.2) :
    RC F I R fun c => G.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) (f3 c) := by
  refine RC.step (o:=fun c => gt_d0 (t c)) (f:=fun c p => f0 c p) ((h.app gt_d0_comp).mono fun c h => h) (h0.mono fun p h => ⟨h.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [gt_d0] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [gt_d0] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => gt_d1 (t c)) (f:=fun c p => f1 c p) ((h.app gt_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [gt_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [gt_d1] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => gt_d2 (t c)) (f:=fun c p => f2 c p) ((h.app gt_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [gt_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [gt_d2] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => gt_d3 (t c)) (f:=fun c p => f3 c p.1 p.2.1 p.2.2) ((h.app gt_d3_comp).mono fun c h => h.1.1.1) (h3.mono fun p h => ⟨h.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [gt_d3] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [gt_d3] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [gt_d0,gt_d1,gt_d2,gt_d3]

def gtSz : G → ℕ
  | .nd _ a b => gtSz a+gtSz b+1
  | _ => 1
instance : Sz G := ⟨gtSz⟩
@[simp] theorem gtSz_lw (t) : tsz (G.lw t) = 1 := rfl
@[simp] theorem gtSz_lg (t) : tsz (G.lg t) = 1 := rfl
@[simp] theorem gtSz_lc (t) : tsz (G.lc t) = 1 := rfl
@[simp] theorem gtSz_nd (i a b) : tsz (G.nd i a b) = tsz a+tsz b+1 := rfl
theorem gtSz_pos (t : G) : 0 < tsz t := by cases t <;> simp
@[rcomp] theorem c_gtSz : Computable fun p : G => tsz p := by
  have h : Computable fun p : G => gtSz p := by comp_rec fun p => tsz p
  exact h

/-! ## The order -/

def tg : G → ℕ
  | .nd i _ _ => i
  | _ => 99
def la : G → G
  | .nd _ a _ => a
  | t => t
def ra : G → G
  | .nd _ _ b => b
  | t => t
def lfG : G → G → Bool
  | .lw s,.lw t => Tm.le s t
  | .lg s,.lg t => tmLe s t
  | .lc P,.lc Q => !(dlB Q P)
  | _,_ => false
section
variable (r : ℕ → G → G → Bool)
/-- Trees of Gemini's reader. -/
def ca (s t : G) : Bool := match t with
  | .nd i a b => (r 0 s a || (decide (i < 3) && r 0 s b)) || (decide (tg s = i) && (r 0 (la s) a && (decide (3 ≤ i) || r 0 (ra s) b)))
  | _ => lfG s t
def ct (s t : G) : Bool :=
  if tg t = 10 then decide (tg s = 10) && r 0 (la s) (la t) else
  if tg t < 13 then r 1 s (la t) || (decide (tg s = tg t) && r 1 (la s) (la t)) else
  if tg t = 13 then (r 1 s (la t) || r 1 s (ra t)) || (decide (tg s = 13) && (r 1 (la s) (la t) && r 1 (ra s) (ra t))) else
  (r 1 s (la t) || r 2 s (ra t)) || (decide (tg s = 14) && (r 1 (la s) (la t) && r 5 (ra s) (ra t)))
def cw (s t : G) : Bool := decide (tg t = 31) && (r 3 s (la t) || r 2 s (ra t))
def cs (s t : G) : Bool := if tg t = 20 then false else if tg t < 23 then r 1 s (la t) else r 2 s (la t)
def cl (s t : G) : Bool := if tg t = 20 then decide (tg s = 20) else if tg t < 23 then decide (tg s = tg t) && r 1 (la s) (la t) else
  r 5 (.nd 31 s (.nd 30 (.lc []) (.lc []))) (la t) || (decide (tg s = tg t) && r 5 (la s) (la t))
def cv (s t : G) : Bool := if tg t = 30 then decide (tg s = 30) else r 5 s (ra t) || (decide (tg s = 30) || (decide (tg s = 31) && (r 4 (la s) (la t) && r 5 (ra s) (ra t))))
def cpS (m : ℕ) (s t : G) : Bool := if m = 0 then ca r s t else if m = 1 then ct r s t else if m = 2 then cw r s t else if m = 3 then cs r s t else if m = 4 then cl r s t else cv r s t
end
/-- All orders in one, with a budget: 0 for trees, 1 `tl`, 2 `tw`, 3 `ts`, 4 `sl`, 5 `wl`. -/
def cp : ℕ → ℕ → G → G → Bool
  | 0,_,_,_ => false
  | n+1,m,s,t => cpS (cp n) m s t
@[rcomp] theorem c_tg : Computable fun p : G => tg p := by comp
@[rcomp] theorem c_la : Computable fun p : G => la p := by comp
@[rcomp] theorem c_ra : Computable fun p : G => ra p := by comp
@[rcomp] theorem c_lfG : Computable fun p : G × G => lfG p.1 p.2 := by comp
@[rcomp] theorem c_cp : Computable fun p : ℕ × ℕ × G × G => cp p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp_rec fun p => p.1

end LogicUnity.CrossRepo.RoadCrossRoot.Comp

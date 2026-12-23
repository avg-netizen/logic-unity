section
open Encodable
variable {σ : Type} [Primcodable σ] {ρ : Type} [Primcodable ρ]
/-! ### `Calc.Gen.Co` -/
noncomputable def coCode : Calc.Gen.Co → ℕ
  | .st T => 4*(encode T)+0
  | .cat a b => 4*(Nat.pair (coCode a) (coCode b))+1
  | .ov a X => 4*(Nat.pair (coCode a) (encode X))+2
  | .mk a x v => 4*(Nat.pair (coCode a) (Nat.pair (encode x) (encode v)))+3
theorem co_inj : Function.Injective (coCode : Calc.Gen.Co → ℕ) := by
  intro x
  induction x with
  | st T  =>
    intro y h
    cases y with
    | st T2 =>
      simp only [coCode] at h
      have h := mul_right_injective₀ (a:=4) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := encode_injective (h)
      subst e0; rfl
    | _ => simp only [coCode] at h; omega
  | cat a b iha ihb =>
    intro y h
    cases y with
    | cat a2 b2 =>
      simp only [coCode] at h
      have h := mul_right_injective₀ (a:=4) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := iha (h.1)
      have e1 := ihb (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [coCode] at h; omega
  | ov a X iha =>
    intro y h
    cases y with
    | ov a2 X2 =>
      simp only [coCode] at h
      have h := mul_right_injective₀ (a:=4) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := iha (h.1)
      have e1 := encode_injective (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [coCode] at h; omega
  | mk a x v iha =>
    intro y h
    cases y with
    | mk a2 x2 v2 =>
      simp only [coCode] at h
      have h := mul_right_injective₀ (a:=4) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := iha (h.1)
      have e1 := encode_injective (h.2.1)
      have e2 := encode_injective (h.2.2)
      subst e0; subst e1; subst e2; rfl
    | _ => simp only [coCode] at h; omega
theorem co_surj : Function.Surjective (coCode : Calc.Gen.Co → ℕ) := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 4*t+0+j ∧ j < 4 := ⟨(n-0)/4,(n-0)%4,by omega,by omega⟩
    by_cases p0 : j = 0
    · obtain ⟨xT,hT⟩ := Full.surj (α:=Pat) t
      refine ⟨.st xT,?_⟩
      simp only [coCode,hT]; omega
    by_cases p1 : j = 1
    · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
      obtain ⟨xa,ha⟩ := ih a0 (by omega)
      obtain ⟨xb,hb⟩ := ih r0 (by omega)
      refine ⟨.cat xa xb,?_⟩
      simp only [coCode,ha,hb,rr0]; omega
    by_cases p2 : j = 2
    · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
      obtain ⟨xa,ha⟩ := ih a0 (by omega)
      obtain ⟨xX,hX⟩ := Full.surj (α:=Pat) r0
      refine ⟨.ov xa xX,?_⟩
      simp only [coCode,ha,hX,rr0]; omega
    obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
    obtain ⟨a1,r1,rr1,la1,lr1⟩ := ups r0
    obtain ⟨xa,ha⟩ := ih a0 (by omega)
    obtain ⟨xx,hx⟩ := Full.surj (α:=ℕ) a1
    obtain ⟨xv,hv⟩ := Full.surj (α:=ℕ) r1
    refine ⟨.mk xa xx xv,?_⟩
    simp only [coCode,ha,hx,hv,rr0,rr1]; omega
noncomputable instance : Primcodable (Calc.Gen.Co) := ofCode coCode ⟨co_inj,co_surj⟩
instance : Full (Calc.Gen.Co) := ofCode_full ⟨co_inj,co_surj⟩
/-! ### `Calc.Gen.Co` -/
abbrev coV : Type := Pat ⊕ (Calc.Gen.Co × Calc.Gen.Co) ⊕ (Calc.Gen.Co × Pat) ⊕ (Calc.Gen.Co × ℕ × ℕ)
def coMk : coV → Calc.Gen.Co
  | .inl x0 => .st x0
  | .inr (.inl (x0,x1)) => .cat x0 x1
  | .inr (.inr (.inl (x0,x1))) => .ov x0 x1
  | .inr (.inr (.inr ((x0,x1,x2)))) => .mk x0 x1 x2
def coView : Calc.Gen.Co → coV
  | .st x0 => .inl x0
  | .cat x0 x1 => .inr (.inl (x0,x1))
  | .ov x0 x1 => .inr (.inr (.inl (x0,x1)))
  | .mk x0 x1 x2 => .inr (.inr (.inr ((x0,x1,x2))))
theorem co_mkview (t : Calc.Gen.Co) : coMk (coView t) = t := by cases t <;> rfl
theorem co_viewmk (v : coV) : coView (coMk v) = v := by
  rcases v with _ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ <;> rfl
theorem co_mk_comp : Computable (coMk : coV → Calc.Gen.Co) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : coV => match v with | .inl p => 4*(encode p)+0 | .inr (.inl p) => 4*(Nat.pair (encode p.1) (encode p.2))+1 | .inr (.inr (.inl p)) => 4*(Nat.pair (encode p.1) (encode p.2))+2 | .inr (.inr (.inr (p))) => 4*(Nat.pair (encode p.1) (Nat.pair (encode p.2.1) (encode p.2.2)))+3) ?_ fun v _ => ?_
  · rc
  · rcases v with _ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ <;> rfl
theorem co_view_comp : Computable (coView : Calc.Gen.Co → coV) := inv_comp co_mk_comp co_viewmk co_mkview
@[rcomp] theorem co_st : Computable fun p : Pat => (.st p : Calc.Gen.Co) := by
  have h : Computable fun p : Pat => (.inl p : coV) := by comp
  exact co_mk_comp.comp h
@[rcomp] theorem co_cat : Computable fun p : Calc.Gen.Co × Calc.Gen.Co => (.cat p.1 p.2 : Calc.Gen.Co) := by
  have h : Computable fun p : Calc.Gen.Co × Calc.Gen.Co => (.inr (.inl p) : coV) := by comp
  exact co_mk_comp.comp h
@[rcomp] theorem co_ov : Computable fun p : Calc.Gen.Co × Pat => (.ov p.1 p.2 : Calc.Gen.Co) := by
  have h : Computable fun p : Calc.Gen.Co × Pat => (.inr (.inr (.inl p)) : coV) := by comp
  exact co_mk_comp.comp h
@[rcomp] theorem co_mk : Computable fun p : Calc.Gen.Co × ℕ × ℕ => (.mk p.1 p.2.1 p.2.2 : Calc.Gen.Co) := by
  have h : Computable fun p : Calc.Gen.Co × ℕ × ℕ => (.inr (.inr (.inr (p))) : coV) := by comp
  exact co_mk_comp.comp h
def co_d0 : Calc.Gen.Co → Option (Pat)
  | .st x0 => some x0
  | _ => none
theorem co_d0_comp : Computable (co_d0 : Calc.Gen.Co → Option (Pat)) := by
  have h : Computable fun v : coV => (match v with | .inl x => some x | _ => none : Option (Pat)) := by comp
  exact (h.comp co_view_comp).of_eq fun t => by cases t <;> rfl
def co_d1 : Calc.Gen.Co → Option (Calc.Gen.Co × Calc.Gen.Co)
  | .cat x0 x1 => some (x0,x1)
  | _ => none
theorem co_d1_comp : Computable (co_d1 : Calc.Gen.Co → Option (Calc.Gen.Co × Calc.Gen.Co)) := by
  have h : Computable fun v : coV => (match v with | .inr (.inl x) => some x | _ => none : Option (Calc.Gen.Co × Calc.Gen.Co)) := by comp
  exact (h.comp co_view_comp).of_eq fun t => by cases t <;> rfl
def co_d2 : Calc.Gen.Co → Option (Calc.Gen.Co × Pat)
  | .ov x0 x1 => some (x0,x1)
  | _ => none
theorem co_d2_comp : Computable (co_d2 : Calc.Gen.Co → Option (Calc.Gen.Co × Pat)) := by
  have h : Computable fun v : coV => (match v with | .inr (.inr (.inl x)) => some x | _ => none : Option (Calc.Gen.Co × Pat)) := by comp
  exact (h.comp co_view_comp).of_eq fun t => by cases t <;> rfl
def co_d3 : Calc.Gen.Co → Option (Calc.Gen.Co × ℕ × ℕ)
  | .mk x0 x1 x2 => some (x0,x1,x2)
  | _ => none
theorem co_d3_comp : Computable (co_d3 : Calc.Gen.Co → Option (Calc.Gen.Co × ℕ × ℕ)) := by
  have h : Computable fun v : coV => (match v with | .inr (.inr (.inr (x))) => some x | _ => none : Option (Calc.Gen.Co × ℕ × ℕ)) := by comp
  exact (h.comp co_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.coCases {t : γ → Calc.Gen.Co} {f0 : γ → Pat → σ} {f1 : γ → Calc.Gen.Co → Calc.Gen.Co → σ} {f2 : γ → Calc.Gen.Co → Pat → σ} {f3 : γ → Calc.Gen.Co → ℕ → ℕ → σ} (h : RC F I R t)
    (h0 : RC F (fun p : γ × (Pat) => I p.1 ∧ t p.1 = .st p.2) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h1 : RC F (fun p : γ × (Calc.Gen.Co × Calc.Gen.Co) => I p.1 ∧ t p.1 = .cat p.2.1 p.2.2) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2)
    (h2 : RC F (fun p : γ × (Calc.Gen.Co × Pat) => I p.1 ∧ t p.1 = .ov p.2.1 p.2.2) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2)
    (h3 : RC F (fun p : γ × (Calc.Gen.Co × ℕ × ℕ) => I p.1 ∧ t p.1 = .mk p.2.1 p.2.2.1 p.2.2.2) (fun p => R p.1) fun p => f3 p.1 p.2.1 p.2.2.1 p.2.2.2) :
    RC F I R fun c => Calc.Gen.Co.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) (f3 c) := by
  refine RC.step (o:=fun c => co_d0 (t c)) (f:=fun c p => f0 c p) ((h.app co_d0_comp).mono fun c h => h) (h0.mono fun p h => ⟨h.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [co_d0] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [co_d0] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => co_d1 (t c)) (f:=fun c p => f1 c p.1 p.2) ((h.app co_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [co_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [co_d1] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => co_d2 (t c)) (f:=fun c p => f2 c p.1 p.2) ((h.app co_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [co_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [co_d2] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => co_d3 (t c)) (f:=fun c p => f3 c p.1 p.2.1 p.2.2) ((h.app co_d3_comp).mono fun c h => h.1.1.1) (h3.mono fun p h => ⟨h.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [co_d3] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [co_d3] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [co_d0,co_d1,co_d2,co_d3]

def coSz : Calc.Gen.Co → ℕ
  | .st _ => 1
  | .cat a b => coSz a+coSz b+1
  | .ov a _ => coSz a+1
  | .mk a _ _ => coSz a+1
instance : Sz Calc.Gen.Co := ⟨coSz⟩
@[simp] theorem coSz_st (T) : tsz (Calc.Gen.Co.st T) = 1 := rfl
@[simp] theorem coSz_cat (a b : Calc.Gen.Co) : tsz (Calc.Gen.Co.cat a b) = tsz a+tsz b+1 := rfl
@[simp] theorem coSz_ov (a : Calc.Gen.Co) (X) : tsz (Calc.Gen.Co.ov a X) = tsz a+1 := rfl
@[simp] theorem coSz_mk (a : Calc.Gen.Co) (x v) : tsz (Calc.Gen.Co.mk a x v) = tsz a+1 := rfl
/-! ### `Calc.Gen.St` -/
abbrev mstV : Type := ((List ℕ) × (Option (ℕ × Bool)))
def mstMk : mstV → Calc.Gen.St
  | (x0,x1) => .mk x0 x1
def mstView : Calc.Gen.St → mstV
  | .mk x0 x1 => (x0,x1)
theorem mst_mkview (t : Calc.Gen.St) : mstMk (mstView t) = t := by cases t <;> rfl
theorem mst_viewmk (v : mstV) : mstView (mstMk v) = v := by
  rcases v with ⟨_,_⟩ <;> rfl
def mstEquiv : Calc.Gen.St ≃ mstV := ⟨mstView,mstMk,mst_mkview,mst_viewmk⟩
noncomputable instance : Primcodable (Calc.Gen.St) := Primcodable.ofEquiv _ mstEquiv
theorem mst_view_comp : Computable (mstView : Calc.Gen.St → mstV) := (Primrec.of_equiv (e:=mstEquiv)).to_comp
theorem mst_mk_comp : Computable (mstMk : mstV → Calc.Gen.St) := (Primrec.of_equiv_symm (e:=mstEquiv)).to_comp
@[rcomp] theorem mst_mk : Computable fun p : (List ℕ) × (Option (ℕ × Bool)) => (.mk p.1 p.2 : Calc.Gen.St) := by
  have h : Computable fun p : (List ℕ) × (Option (ℕ × Bool)) => (p : mstV) := by comp
  exact mst_mk_comp.comp h
def mst_d0 : Calc.Gen.St → Option ((List ℕ) × (Option (ℕ × Bool)))
  | .mk x0 x1 => some (x0,x1)
theorem mst_d0_comp : Computable (mst_d0 : Calc.Gen.St → Option ((List ℕ) × (Option (ℕ × Bool)))) := by
  have h : Computable fun v : mstV => (match v with | x => some x : Option ((List ℕ) × (Option (ℕ × Bool)))) := by comp
  exact (h.comp mst_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.mstCases {t : γ → Calc.Gen.St} {f0 : γ → (List ℕ) → (Option (ℕ × Bool)) → σ} (h : RC F I R t)
    (h0 : RC F (fun p : γ × ((List ℕ) × (Option (ℕ × Bool))) => I p.1 ∧ t p.1 = .mk p.2.1 p.2.2) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) :
    RC F I R fun c => Calc.Gen.St.casesOn (motive:=fun _ => σ) (t c) (f0 c) := by
  refine RC.step (o:=fun c => mst_d0 (t c)) (f:=fun c p => f0 c p.1 p.2) ((h.app mst_d0_comp).mono fun c h => h) (h0.mono fun p h => ⟨h.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [mst_d0] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [mst_d0] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [mst_d0]
@[rcomp] theorem c_mst_st : Computable fun s : Calc.Gen.St => s.st := (Computable.fst.comp mst_view_comp).of_eq fun s => by cases s; rfl
@[rcomp] theorem c_mst_md : Computable fun s : Calc.Gen.St => s.md := (Computable.snd.comp mst_view_comp).of_eq fun s => by cases s; rfl

/-! ### Lists -/
@[rcomb] theorem RC.listContains {l : γ → List σ} {a : γ → σ} {i : BEq σ} [h : @LawfulBEq σ i] (hl : RC F I R l) (ha : RC F I R a) : RC F I R fun c => (l c).contains (a c) := by
  classical
  exact (RC.dec_mem (i:=fun c => Classical.propDecidable _) ha hl).congr fun c _ => by rw [Bool.eq_iff_iff]; simp
@[rcomb] theorem RC.listElem {l : γ → List σ} {a : γ → σ} {i : BEq σ} [h : @LawfulBEq σ i] (hl : RC F I R l) (ha : RC F I R a) : RC F I R fun c => List.elem (a c) (l c) := RC.listContains hl ha
@[rcomb] theorem RC.listCountP {l : γ → List σ} {g : γ → σ → Bool} (hl : RC F I R l) (hg : RC F (fun p : γ × σ => I p.1 ∧ p.2 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2) :
    RC F I R fun c => (l c).countP (g c) := ((RC.filter hl hg).app c_length).congr fun c _ => List.countP_eq_length_filter
def ersB {α : Type} [DecidableEq α] : List α → List α → List α
  | [],bs => bs.reverse
  | a::as,bs => if a ∈ bs then ersB as bs else ersB as (a::bs)
theorem ersB_eq {α : Type} [DecidableEq α] {i : BEq α} [LawfulBEq α] : ∀ as bs : List α, List.eraseDupsBy.loop (· == ·) as bs = ersB as bs
  | [],_ => rfl
  | a::as,bs => by
    rw [List.eraseDupsBy.loop,ersB,ersB_eq as,ersB_eq as]
    by_cases h : a ∈ bs
    · rw [if_pos h,show bs.any (fun x => a == x) = true from List.any_eq_true.mpr ⟨a,h,by simp⟩]
    · rw [if_neg h,show bs.any (fun x => a == x) = false from List.any_eq_false.mpr fun x m e => h (by rw [beq_iff_eq.mp e]; exact m)]
theorem c_ersB [DecidableEq σ] : Computable fun p : List σ × List σ => ersB p.1 p.2 := by comp_rec fun p => p.1.length
@[rcomb] theorem RC.listErase {l : γ → List σ} {i : BEq σ} [h : @LawfulBEq σ i] (hl : RC F I R l) : RC F I R fun c => (l c).eraseDups := by
  classical
  exact ((hl.pair (.const [])).app c_ersB).congr fun c _ => ersB_eq _ _
@[rcomb] theorem RC.listZip {a : γ → List σ} {b : γ → List ρ} {τ' : Type} [Primcodable τ'] {f : γ → σ → ρ → τ'} (hf : RC F (fun p : γ × σ × ρ => I p.1) (fun p => R p.1) fun p => f p.1 p.2.1 p.2.2)
    (ha : RC F I R a) (hb : RC F I R b) : RC F I R fun c => List.zipWith (f c) (a c) (b c) := by
  have k : RC F (fun p : γ × (List σ × List ρ) => I p.1) (fun p => R p.1) fun p => List.zipWith (f p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1.length
  exact k.sub (RC.id.pair (ha.pair hb)) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_put [DecidableEq σ] [DecidableEq ρ] : Computable fun p : σ × List ρ × List (σ × List ρ) => Calc.Gen.Wide.put p.1 p.2.1 p.2.2 := by comp_rec fun p => p.2.2.length
@[rcomp] theorem c_grp [DecidableEq σ] [DecidableEq ρ] : Computable fun p : List (σ × List ρ) => Calc.Gen.Wide.grp p := by comp
end

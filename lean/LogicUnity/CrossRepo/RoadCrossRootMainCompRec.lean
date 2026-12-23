import LogicUnity.CrossRepo.RoadCrossRootMainCompType
import Mathlib.Data.Nat.Nth
/-!
# Recursive data types as `Primcodable` types

Each type has a code: a bijection with the natural numbers, by recursion. `inv_comp`: the inverse of a computable bijection is computable; so constructors with a computable code give computable destructors.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA LogicUnity.TrackA.Raw Encodable
variable {β γ σ τ ρ : Type} [Primcodable β] [Primcodable γ] [Primcodable σ] [Primcodable τ] [Primcodable ρ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

@[rcomp] theorem c_encode : Computable fun a : σ => encode a := Computable.encode
@[rcomp] theorem c_decode : Computable fun a : ℕ => (decode a : Option σ) := Computable.decode
@[rcomp] theorem c_natpair : Computable fun p : ℕ × ℕ => Nat.pair p.1 p.2 := Primrec₂.natPair.to_comp
@[rcomp] theorem c_unpair : Computable fun p : ℕ => Nat.unpair p := Primrec.unpair.to_comp

theorem inv_comp {A B : Type} [Primcodable A] [Primcodable B] {f : A → B} {g : B → A} (h : Computable f) (l : ∀ a, g (f a) = a) (r : ∀ b, f (g b) = b) : Computable g := by
  classical
  have q : Computable₂ fun (b : B) (k : ℕ) => (decode (α:=A) k).bind fun a => if f a = b then some a else none := by
    show Computable fun p : B × ℕ => (decode (α:=A) p.2).bind fun a => if f a = p.1 then some a else none
    refine RC.plain (RC.optBind (.of_computable (Computable.decode.comp .snd)) (RC.ite (.dec_eq (.of_computable (h.comp .snd)) (.of_computable (Computable.fst.comp .fst))) (.of_computable (Computable.option_some.comp .snd)) (.const _)))
  refine Partrec.of_eq_tot (Partrec.rfindOpt q) fun b => ?_
  have dm := (Nat.rfindOpt_dom (f:=fun k => (decode (α:=A) k).bind fun a => if f a = b then some a else none)).mpr ⟨encode (g b),g b,by simp [encodek,r]⟩
  have m := Part.get_mem dm
  obtain ⟨k,e⟩ := Nat.rfindOpt_spec m
  obtain ⟨a,_,e⟩ := Option.bind_eq_some_iff.mp (Option.mem_def.mp e)
  split at e
  next h =>
    have q : g b = a := by rw [← h,l]
    rw [q]; exact Option.some.inj e ▸ m
  next => cases e

/-- Every number is a code. -/
class Full (α : Type) [Primcodable α] : Prop where
  surj : Function.Surjective (encode : α → ℕ)
instance : Full ℕ := ⟨fun n => ⟨n,rfl⟩⟩
instance {α β : Type} [Primcodable α] [Primcodable β] [Full α] [Full β] : Full (α × β) := ⟨fun n => by
  obtain ⟨a,ha⟩ := Full.surj (α:=α) n.unpair.1
  obtain ⟨b,hb⟩ := Full.surj (α:=β) n.unpair.2
  exact ⟨(a,b),by show Nat.pair (encode a) (encode b) = n; rw [ha,hb,Nat.pair_unpair]⟩⟩
instance {α : Type} [Primcodable α] [Full α] : Full (Option α) := ⟨fun n => by
  cases n with
  | zero => exact ⟨none,rfl⟩
  | succ n => obtain ⟨a,ha⟩ := Full.surj (α:=α) n; exact ⟨some a,by show encode a+1 = _; rw [ha]⟩⟩
instance {α : Type} [Primcodable α] [Full α] : Full (List α) := ⟨fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨[],rfl⟩
    | succ n =>
      obtain ⟨a,ha⟩ := Full.surj (α:=α) n.unpair.1
      obtain ⟨l,hl⟩ := ih n.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le n))
      exact ⟨a::l,by show Nat.pair (encode a) (encode l)+1 = _; rw [ha,hl,Nat.pair_unpair]⟩⟩
instance {α β : Type} [Primcodable α] [Primcodable β] [Full α] [Full β] : Full (α ⊕ β) := ⟨fun n => by
  obtain ⟨a,ha⟩ := Full.surj (α:=α) (n/2)
  obtain ⟨b,hb⟩ := Full.surj (α:=β) (n/2)
  by_cases h : n%2 = 0
  · exact ⟨.inl a,by show 2*encode a = n; omega⟩
  · exact ⟨.inr b,by show 2*encode b+1 = n; omega⟩⟩

@[reducible] noncomputable def ofCode {T : Type} (c : T → ℕ) (h : Function.Bijective c) : Primcodable T := Primcodable.ofEquiv ℕ (Equiv.ofBijective c h)
theorem ofCode_full {T : Type} {c : T → ℕ} (h : Function.Bijective c) : @Full T (ofCode c h) := @Full.mk T (ofCode c h) h.2
theorem ups (n : ℕ) : ∃ a b, Nat.pair a b = n ∧ a ≤ n ∧ b ≤ n := ⟨_,_,Nat.pair_unpair n,Nat.unpair_left_le n,Nat.unpair_right_le n⟩

instance : Full ℕ+ := ⟨fun n => ⟨n.succPNat,rfl⟩⟩
@[rcomp] theorem c_natPred : Computable fun n : ℕ+ => n.natPred := (Computable.encode (α:=ℕ+)).of_eq fun _ => rfl
@[rcomp] theorem c_pval : Computable fun n : ℕ+ => (n : ℕ) :=
  (Computable.succ.comp c_natPred).of_eq fun n => PNat.natPred_add_one n
@[rcomp] theorem c_succPNat : Computable fun n : ℕ => n.succPNat := Computable.encode_iff.mp (Computable.id.of_eq fun _ => rfl)
@[rcomp] theorem c_pmul : Computable fun p : ℕ+ × ℕ+ => p.1*p.2 := by
  have h : Computable fun p : ℕ+ × ℕ+ => ((p.1.natPred+1)*(p.2.natPred+1)-1).succPNat := by comp
  exact h.of_eq fun p => PNat.eq (by rw [PNat.natPred_add_one,PNat.natPred_add_one,Nat.succPNat_coe,PNat.mul_coe]; have := (p.1*p.2).pos; rw [PNat.mul_coe] at this; omega)
@[rcomp] theorem c_padd : Computable fun p : ℕ+ × ℕ+ => p.1+p.2 := by
  have h : Computable fun p : ℕ+ × ℕ+ => (p.1.natPred+p.2.natPred+1).succPNat := by comp
  exact h.of_eq fun p => PNat.eq (by have a := PNat.natPred_add_one p.1; have b := PNat.natPred_add_one p.2; simp only [Nat.succPNat_coe,PNat.add_coe]; omega)

noncomputable def onCode : ONote → ℕ
  | .zero => 0
  | .oadd e n a => Nat.pair (onCode e) (Nat.pair (encode n) (onCode a))+1
theorem on_inj : Function.Injective onCode := by
  intro x
  induction x with
  | zero => intro y h; cases y <;> simp_all [onCode]
  | oadd e n a ih1 ih2 =>
    intro y h
    cases y with
    | zero => simp [onCode] at h
    | oadd e' n' a' =>
      simp only [onCode,Nat.add_right_cancel_iff,Nat.pair_eq_pair] at h
      rw [ih1 h.1,encode_injective h.2.1,ih2 h.2.2]
theorem on_surj : Function.Surjective onCode := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨.zero,rfl⟩
    | succ n =>
      obtain ⟨a,b,rfl,ha,hb⟩ := ups n
      obtain ⟨c,d,rfl,hc,hd⟩ := ups b
      obtain ⟨x,rfl⟩ := ih a (by omega)
      obtain ⟨y,rfl⟩ := Full.surj (α:=ℕ+) c
      obtain ⟨z,rfl⟩ := ih d (by omega)
      exact ⟨.oadd x y z,rfl⟩
noncomputable instance : Primcodable (ONote) := ofCode onCode ⟨on_inj,on_surj⟩
instance : Full (ONote) := ofCode_full ⟨on_inj,on_surj⟩
/-! ### `ONote` -/
abbrev onV : Type := Unit ⊕ (ONote × ℕ+ × ONote)
def onMk : onV → ONote
  | .inl () => .zero
  | .inr ((x0,x1,x2)) => .oadd x0 x1 x2
def onView : ONote → onV
  | .zero  => .inl ()
  | .oadd x0 x1 x2 => .inr ((x0,x1,x2))
theorem on_mkview (t : ONote) : onMk (onView t) = t := by cases t <;> rfl
theorem on_viewmk (v : onV) : onView (onMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_,_,_⟩ <;> rfl
theorem on_mk_comp : Computable (onMk : onV → ONote) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : onV => match v with | .inl _ => 0 | .inr p => Nat.pair (encode p.1) (Nat.pair (encode p.2.1) (encode p.2.2))+1) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨_⟩ | ⟨_,_,_⟩ <;> rfl
theorem on_view_comp : Computable (onView : ONote → onV) := inv_comp on_mk_comp on_viewmk on_mkview
@[rcomp] theorem on_oadd : Computable fun p : ONote × ℕ+ × ONote => (.oadd p.1 p.2.1 p.2.2 : ONote) := by
  have h : Computable fun p : ONote × ℕ+ × ONote => (.inr (p) : onV) := by comp
  exact on_mk_comp.comp h
def on_d0 : ONote → Option (Unit)
  | .zero => some ()
  | _ => none
theorem on_d0_comp : Computable (on_d0 : ONote → Option (Unit)) := by
  have h : Computable fun v : onV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp on_view_comp).of_eq fun t => by cases t <;> rfl
def on_d1 : ONote → Option (ONote × ℕ+ × ONote)
  | .oadd x0 x1 x2 => some (x0,x1,x2)
  | _ => none
theorem on_d1_comp : Computable (on_d1 : ONote → Option (ONote × ℕ+ × ONote)) := by
  have h : Computable fun v : onV => (match v with | .inr (x) => some x | _ => none : Option (ONote × ℕ+ × ONote)) := by comp
  exact (h.comp on_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.onCases {t : γ → ONote} {f0 : γ → σ} {f1 : γ → ONote → ℕ+ → ONote → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .zero) R f0)
    (h1 : RC F (fun p : γ × (ONote × ℕ+ × ONote) => I p.1 ∧ t p.1 = .oadd p.2.1 p.2.2.1 p.2.2.2) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2) :
    RC F I R fun c => ONote.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) := by
  refine RC.stepU (o:=fun c => on_d0 (t c)) ((h.app on_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [on_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [on_d0])
  refine RC.step (o:=fun c => on_d1 (t c)) (f:=fun c p => f1 c p.1 p.2.1 p.2.2) ((h.app on_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [on_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [on_d1] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [on_d0,on_d1]

/-! ### `NONote`: the normal ones, counted in order -/
theorem bind_comp {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C] {f : A → Option B} {g : A → B → Option C} (hf : Computable f)
    (hg : Computable fun p : A × B => g p.1 p.2) : Computable fun a => (f a).bind (g a) :=
  RC.plain (RC.optBind (.of_computable hf) (.of_computable hg))
theorem of_graph {A B : Type} [Primcodable A] [Primcodable B] [DecidableEq B] {g : A → B} (h : Computable fun p : A × B => decide (g p.1 = p.2)) : Computable g := by
  have q : Computable₂ fun (a : A) (k : ℕ) => (decode (α:=B) k).bind fun b => bif decide (g a = b) then some b else none := by
    have h1 : Computable fun p : (A × ℕ) × B => (p.1.1,p.2) := (Computable.fst.comp .fst).pair .snd
    have h2 : Computable fun p : (A × ℕ) × B => decide (g p.1.1 = p.2) := by
      have h2 := h.comp h1
      exact h2.of_eq fun _ => rfl
    have k : Computable fun p : (A × ℕ) × B => bif decide (g p.1.1 = p.2) then some p.2 else none :=
      Computable.cond h2 (Computable.option_some.comp .snd) (Computable.const none)
    exact bind_comp (A:=A × ℕ) (f:=fun p => (decode p.2 : Option B)) (g:=fun p b => bif decide (g p.1 = b) then some b else none) (Computable.decode.comp .snd) k
  refine Partrec.of_eq_tot (Partrec.rfindOpt q) fun a => ?_
  have dm := (Nat.rfindOpt_dom (f:=fun k => (decode (α:=B) k).bind fun b => bif decide (g a = b) then some b else none)).mpr ⟨encode (g a),g a,by simp [encodek]⟩
  have m := Part.get_mem dm
  obtain ⟨k,e⟩ := Nat.rfindOpt_spec m
  obtain ⟨b,_,e⟩ := Option.bind_eq_some_iff.mp (Option.mem_def.mp e)
  cases x : decide (g a = b) with
  | true =>
    rw [x] at e
    have q := (of_decide_eq_true x).trans (Option.some.inj e)
    generalize Part.get _ dm = z at m q
    subst q; exact m
  | false => rw [x] at e; cases e

@[rcomp] theorem c_natcmp : Computable fun p : ℕ × ℕ => _root_.cmp p.1 p.2 := by comp
@[rcomp] theorem c_pcmp : Computable fun p : ℕ+ × ℕ+ => _root_.cmp p.1 p.2 := (c_natcmp.comp ((c_pval.comp .fst).pair (c_pval.comp .snd))).of_eq fun p => rfl
@[rcomp] theorem c_then : Computable fun p : Ordering × Ordering => p.1.then p.2 := by comp
@[simp] def onSize : ONote → ℕ
  | .zero => 0
  | .oadd e _ a => onSize e+onSize a+1
@[rcomp] theorem c_ocmp : Computable fun p : ONote × ONote => ONote.cmp p.1 p.2 := by comp_rec fun p => onSize p.1
def nfB : ONote → Bool
  | .zero => true
  | .oadd e _ a => nfB e && nfB a && (match a with | .zero => true | .oadd e' _ _ => decide (ONote.cmp e' e = .lt))
@[rcomp] theorem c_nfB : Computable fun p : ONote => nfB p := by comp_rec onSize
theorem nfB_iff : ∀ {o : ONote}, nfB o = true ↔ o.NF
  | .zero => ⟨fun _ => ONote.NF.zero,fun _ => rfl⟩
  | .oadd e n a => by
    rw [nfB.eq_def]; simp only []; rw [Bool.and_eq_true,Bool.and_eq_true,nfB_iff,nfB_iff]
    constructor
    · rintro ⟨⟨he,ha⟩,t⟩
      refine ONote.NF.oadd he n (ONote.nfBelow_iff_topBelow.mpr ⟨ha,?_⟩)
      cases a with
      | zero => trivial
      | oadd e' n' a' => exact of_decide_eq_true t
    · intro h
      refine ⟨⟨h.fst,h.snd⟩,?_⟩
      haveI := h.fst
      have t := (ONote.nfBelow_iff_topBelow.mp h.snd').2
      cases a with
      | zero => rfl
      | oadd e' n' a' => exact decide_eq_true t
/-- The codes of normal terms. -/
noncomputable def nfCode (k : ℕ) : Bool := (decode (α:=ONote) k).any nfB
theorem nfCode_iff {o : ONote} : nfCode (encode o) = true ↔ o.NF := by rw [nfCode,encodek]; exact nfB_iff
theorem nfCode_inf : (setOf fun k => nfCode k = true).Infinite :=
  Set.infinite_of_injective_forall_mem (f:=fun n : ℕ => encode (ONote.oadd .zero n.succPNat .zero)) (fun a b h => by
    have := encode_injective h
    injection this with _ h _
    exact Nat.succPNat_injective h) fun n => nfCode_iff.mpr (@ONote.NF.oadd_zero .zero _ ONote.NF.zero)
@[rcomp] theorem c_nfCode : Computable fun k : ℕ => nfCode k := by comp
theorem c_count : Computable fun n : ℕ => Nat.count (fun k => nfCode k = true) n := by
  have h : Computable fun n : ℕ => (List.range n).foldl (fun s k => bif nfCode k then s+1 else s) 0 := by comp
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih,Nat.count_succ]
    cases h : nfCode n <;> simp [h]
noncomputable def nnCode (o : NONote) : ℕ := Nat.count (fun k => nfCode k = true) (encode o.1)
theorem nn_inj : Function.Injective nnCode := fun a b h => by
  have := congrArg (Nat.nth fun k => nfCode k = true) h
  rw [nnCode,nnCode,Nat.nth_count (p:=fun k => nfCode k = true) (nfCode_iff.mpr a.2),Nat.nth_count (p:=fun k => nfCode k = true) (nfCode_iff.mpr b.2)] at this
  exact Subtype.ext (encode_injective this)
theorem nn_surj : Function.Surjective nnCode := fun n => by
  obtain ⟨o,h⟩ := Full.surj (α:=ONote) (Nat.nth (fun k => nfCode k = true) n)
  have m := Nat.nth_mem_of_infinite nfCode_inf n
  refine ⟨⟨o,nfCode_iff.mp (h ▸ m)⟩,?_⟩
  rw [nnCode,h,Nat.count_nth_of_infinite nfCode_inf]
noncomputable instance : Primcodable NONote := ofCode nnCode ⟨nn_inj,nn_surj⟩
instance : Full NONote := ofCode_full ⟨nn_inj,nn_surj⟩
@[reducible] noncomputable instance : Primcodable {o : ONote // o.NF} := inferInstanceAs (Primcodable NONote)
@[rcomp] theorem c_nval : Computable fun o : NONote => o.1 := by
  have a : Computable fun p : NONote × ONote => decide (Nat.count (fun k => nfCode k = true) (encode p.2) = encode p.1) :=
    RC.plain (RC.dec_eq (.of_computable (c_count.comp (Computable.encode.comp .snd))) (.of_computable (Computable.encode.comp .fst)))
  have b : Computable fun p : NONote × ONote => nfB p.2 && decide (Nat.count (fun k => nfCode k = true) (encode p.2) = encode p.1) :=
    c_and.comp ((c_nfB.comp .snd).pair a)
  refine of_graph (b.of_eq fun p => ?_)
  rw [Bool.eq_iff_iff,Bool.and_eq_true,nfB_iff,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨h,e⟩
    exact (congrArg Subtype.val (nn_inj (a₁:=⟨p.2,h⟩) (a₂:=p.1) e)).symm
  · intro h; rw [← h]; exact ⟨p.1.2,rfl⟩
theorem nn_comp {f : σ → NONote} (h : Computable fun s => (f s).1) : Computable f :=
  Computable.encode_iff.mp ((c_count.comp (Computable.encode.comp h)).of_eq fun _ => rfl)
/-- The normal terms among the terms. -/
def toNN (o : ONote) : Option NONote := if h : nfB o = true then some ⟨o,nfB_iff.mp h⟩ else none
theorem c_toNN : Computable toNN := by
  classical
  have h : Computable fun o : ONote => if nfB o = true then o else .zero := by comp
  have k : Computable fun o : ONote => (if h : nfB o = true then ⟨o,nfB_iff.mp h⟩ else ⟨.zero,.zero⟩ : NONote) := nn_comp (h.of_eq fun o => by split <;> simp_all)
  exact ((Computable.cond c_nfB (Computable.option_some.comp k) (Computable.const none))).of_eq fun o => by
    unfold toNN
    by_cases e : nfB o = true
    · simp only [e,dif_pos,cond_true]
    · simp only [Bool.eq_false_iff.mpr e,cond_false]; rfl
@[rcomb] theorem RC.nn {e : γ → ONote} {h : ∀ c, (e c).NF} (k : RC F I R e) : RC (σ:=NONote) F I R fun c => Subtype.mk (p:=ONote.NF) (e c) (h c) :=
  RC.of_some (k.app c_toNN) fun c _ => by rw [toNN,dif_pos (nfB_iff.mpr (h c))]

/-! ### The order of the normal terms is decided by `ONote.cmp` -/
theorem ocmp_lt {a b : NONote} : ONote.cmp a.1 b.1 = .lt ↔ a.1.repr < b.1.repr := by
  have h := @ONote.cmp_compares a.1 b.1 a.2 b.2
  cases e : ONote.cmp a.1 b.1 <;> rw [e] at h <;> simp only [Ordering.Compares] at h
  · exact ⟨fun _ => h,fun _ => rfl⟩
  · exact ⟨fun x => by simp at x,fun x => absurd x (by rw [h]; exact lt_irrefl _)⟩
  · exact ⟨fun x => by simp at x,fun x => absurd x (not_lt_of_gt h)⟩
theorem ocmp_eq {a b : NONote} : ONote.cmp a.1 b.1 = .eq ↔ a.1.repr = b.1.repr := by
  have h := @ONote.cmp_compares a.1 b.1 a.2 b.2
  cases e : ONote.cmp a.1 b.1 <;> rw [e] at h <;> simp only [Ordering.Compares] at h
  · exact ⟨fun x => by simp at x,fun x => absurd h (by show ¬ a.1.repr < b.1.repr; rw [x]; exact lt_irrefl _)⟩
  · exact ⟨fun _ => by rw [h],fun _ => rfl⟩
  · exact ⟨fun x => by simp at x,fun x => absurd h (by show ¬ b.1.repr < a.1.repr; rw [x]; exact lt_irrefl _)⟩
section
variable {a b : γ → NONote} (ha : RC F I R a) (hb : RC F I R b)
include ha hb
theorem RC.ncmp (o : Ordering) : RC F I R fun c => decide (ONote.cmp (a c).1 (b c).1 = o) := by
  refine RC.dec_eq ?_ (.const o)
  have h : Computable fun p : NONote × NONote => ONote.cmp p.1.1 p.2.1 := by comp
  exact (ha.pair hb).app h
@[rcomb] theorem RC.dec_onlt {i : ∀ c, Decidable ((a c).1.repr < (b c).1.repr)} : RC F I R fun c => @decide ((a c).1.repr < (b c).1.repr) (i c) :=
  RC.of_iff (RC.ncmp ha hb .lt) fun c _ => by rw [decide_eq_true_eq,ocmp_lt]
@[rcomb] theorem RC.dec_onle {i : ∀ c, Decidable ((a c).1.repr ≤ (b c).1.repr)} : RC F I R fun c => @decide ((a c).1.repr ≤ (b c).1.repr) (i c) :=
  RC.of_iff ((RC.ncmp hb ha .lt).app c_not) fun c _ => by rw [Bool.not_eq_true',decide_eq_false_iff_not,ocmp_lt,not_lt]
@[rcomb] theorem RC.dec_oneq {i : ∀ c, Decidable ((a c).1.repr = (b c).1.repr)} : RC F I R fun c => @decide ((a c).1.repr = (b c).1.repr) (i c) :=
  RC.of_iff (RC.ncmp ha hb .eq) fun c _ => by rw [decide_eq_true_eq,ocmp_eq]
end
/-! ### `Compose.Tm` -/
noncomputable def tmCode : Compose.Tm → ℕ
  | .z => 0
  | .pw e r => 2*(Nat.pair (tmCode e) (tmCode r))+1
  | .ep f r => 2*(Nat.pair (encode f) (tmCode r))+2
theorem tm_inj : Function.Injective (tmCode : Compose.Tm → ℕ) := by
  intro x
  induction x with
  | z   =>
    intro y h
    cases y with
    | z => rfl
    | _ => simp only [tmCode] at h; omega
  | pw e r ihe ihr =>
    intro y h
    cases y with
    | pw e2 r2 =>
      simp only [tmCode] at h
      have h := mul_right_injective₀ (a:=2) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := ihe (h.1)
      have e1 := ihr (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [tmCode] at h; omega
  | ep f r ihr =>
    intro y h
    cases y with
    | ep f2 r2 =>
      simp only [tmCode] at h
      have h := mul_right_injective₀ (a:=2) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := encode_injective (h.1)
      have e1 := ihr (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [tmCode] at h; omega
theorem tm_surj : Function.Surjective (tmCode : Compose.Tm → ℕ) := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases q0 : n = 0
    · exact ⟨.z,q0.symm⟩
    obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 2*t+1+j ∧ j < 2 := ⟨(n-1)/2,(n-1)%2,by omega,by omega⟩
    by_cases p0 : j = 0
    · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
      obtain ⟨xe,he⟩ := ih a0 (by omega)
      obtain ⟨xr,hr⟩ := ih r0 (by omega)
      refine ⟨.pw xe xr,?_⟩
      simp only [tmCode,he,hr,rr0]; omega
    obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
    obtain ⟨xf,hf⟩ := Full.surj (α:=NONote) a0
    obtain ⟨xr,hr⟩ := ih r0 (by omega)
    refine ⟨.ep xf xr,?_⟩
    simp only [tmCode,hf,hr,rr0]; omega
noncomputable instance : Primcodable (Compose.Tm) := ofCode tmCode ⟨tm_inj,tm_surj⟩
instance : Full (Compose.Tm) := ofCode_full ⟨tm_inj,tm_surj⟩
/-! ### `Compose.Tm` -/
abbrev tmV : Type := Unit ⊕ (Compose.Tm × Compose.Tm) ⊕ (NONote × Compose.Tm)
def tmMk : tmV → Compose.Tm
  | .inl () => .z
  | .inr (.inl (x0,x1)) => .pw x0 x1
  | .inr (.inr ((x0,x1))) => .ep x0 x1
def tmView : Compose.Tm → tmV
  | .z  => .inl ()
  | .pw x0 x1 => .inr (.inl (x0,x1))
  | .ep x0 x1 => .inr (.inr ((x0,x1)))
theorem tm_mkview (t : Compose.Tm) : tmMk (tmView t) = t := by cases t <;> rfl
theorem tm_viewmk (v : tmV) : tmView (tmMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
theorem tm_mk_comp : Computable (tmMk : tmV → Compose.Tm) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : tmV => match v with | .inl _ => 0 | .inr (.inl p) => 2*(Nat.pair (encode p.1) (encode p.2))+1 | .inr (.inr (p)) => 2*(Nat.pair (encode p.1) (encode p.2))+2) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
theorem tm_view_comp : Computable (tmView : Compose.Tm → tmV) := inv_comp tm_mk_comp tm_viewmk tm_mkview
@[rcomp] theorem tm_pw : Computable fun p : Compose.Tm × Compose.Tm => (.pw p.1 p.2 : Compose.Tm) := by
  have h : Computable fun p : Compose.Tm × Compose.Tm => (.inr (.inl p) : tmV) := by comp
  exact tm_mk_comp.comp h
@[rcomp] theorem tm_ep : Computable fun p : NONote × Compose.Tm => (.ep p.1 p.2 : Compose.Tm) := by
  have h : Computable fun p : NONote × Compose.Tm => (.inr (.inr (p)) : tmV) := by comp
  exact tm_mk_comp.comp h
def tm_d0 : Compose.Tm → Option (Unit)
  | .z => some ()
  | _ => none
theorem tm_d0_comp : Computable (tm_d0 : Compose.Tm → Option (Unit)) := by
  have h : Computable fun v : tmV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp tm_view_comp).of_eq fun t => by cases t <;> rfl
def tm_d1 : Compose.Tm → Option (Compose.Tm × Compose.Tm)
  | .pw x0 x1 => some (x0,x1)
  | _ => none
theorem tm_d1_comp : Computable (tm_d1 : Compose.Tm → Option (Compose.Tm × Compose.Tm)) := by
  have h : Computable fun v : tmV => (match v with | .inr (.inl x) => some x | _ => none : Option (Compose.Tm × Compose.Tm)) := by comp
  exact (h.comp tm_view_comp).of_eq fun t => by cases t <;> rfl
def tm_d2 : Compose.Tm → Option (NONote × Compose.Tm)
  | .ep x0 x1 => some (x0,x1)
  | _ => none
theorem tm_d2_comp : Computable (tm_d2 : Compose.Tm → Option (NONote × Compose.Tm)) := by
  have h : Computable fun v : tmV => (match v with | .inr (.inr (x)) => some x | _ => none : Option (NONote × Compose.Tm)) := by comp
  exact (h.comp tm_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.tmCases {t : γ → Compose.Tm} {f0 : γ → σ} {f1 : γ → Compose.Tm → Compose.Tm → σ} {f2 : γ → NONote → Compose.Tm → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .z) R f0)
    (h1 : RC F (fun p : γ × (Compose.Tm × Compose.Tm) => I p.1 ∧ t p.1 = .pw p.2.1 p.2.2) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2)
    (h2 : RC F (fun p : γ × (NONote × Compose.Tm) => I p.1 ∧ t p.1 = .ep p.2.1 p.2.2) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) :
    RC F I R fun c => Compose.Tm.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) := by
  refine RC.stepU (o:=fun c => tm_d0 (t c)) ((h.app tm_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [tm_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [tm_d0])
  refine RC.step (o:=fun c => tm_d1 (t c)) (f:=fun c p => f1 c p.1 p.2) ((h.app tm_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [tm_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [tm_d1] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => tm_d2 (t c)) (f:=fun c p => f2 c p.1 p.2) ((h.app tm_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [tm_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [tm_d2] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [tm_d0,tm_d1,tm_d2]
/-! ### `PointerCover.Stack.Script` -/
noncomputable def scrCode : PointerCover.Stack.Script → ℕ
  | .nil => 0
  | .say p => 3*(encode p)+1
  | .seq s t => 3*(Nat.pair (scrCode s) (scrCode t))+2
  | .loop s a => 3*(Nat.pair (scrCode s) (scrCode a))+3
theorem scr_inj : Function.Injective (scrCode : PointerCover.Stack.Script → ℕ) := by
  intro x
  induction x with
  | nil   =>
    intro y h
    cases y with
    | nil => rfl
    | _ => simp only [scrCode] at h; omega
  | say p  =>
    intro y h
    cases y with
    | say p2 =>
      simp only [scrCode] at h
      have h := mul_right_injective₀ (a:=3) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := encode_injective (h)
      subst e0; rfl
    | _ => simp only [scrCode] at h; omega
  | seq s t ihs iht =>
    intro y h
    cases y with
    | seq s2 t2 =>
      simp only [scrCode] at h
      have h := mul_right_injective₀ (a:=3) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := ihs (h.1)
      have e1 := iht (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [scrCode] at h; omega
  | loop s a ihs iha =>
    intro y h
    cases y with
    | loop s2 a2 =>
      simp only [scrCode] at h
      have h := mul_right_injective₀ (a:=3) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := ihs (h.1)
      have e1 := iha (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [scrCode] at h; omega
theorem scr_surj : Function.Surjective (scrCode : PointerCover.Stack.Script → ℕ) := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases q0 : n = 0
    · exact ⟨.nil,q0.symm⟩
    obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 3*t+1+j ∧ j < 3 := ⟨(n-1)/3,(n-1)%3,by omega,by omega⟩
    by_cases p0 : j = 0
    · obtain ⟨xp,hp⟩ := Full.surj (α:=ℕ) t
      refine ⟨.say xp,?_⟩
      simp only [scrCode,hp]; omega
    by_cases p1 : j = 1
    · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
      obtain ⟨xs,hs⟩ := ih a0 (by omega)
      obtain ⟨xt,ht⟩ := ih r0 (by omega)
      refine ⟨.seq xs xt,?_⟩
      simp only [scrCode,hs,ht,rr0]; omega
    obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
    obtain ⟨xs,hs⟩ := ih a0 (by omega)
    obtain ⟨xa,ha⟩ := ih r0 (by omega)
    refine ⟨.loop xs xa,?_⟩
    simp only [scrCode,hs,ha,rr0]; omega
noncomputable instance : Primcodable (PointerCover.Stack.Script) := ofCode scrCode ⟨scr_inj,scr_surj⟩
instance : Full (PointerCover.Stack.Script) := ofCode_full ⟨scr_inj,scr_surj⟩
/-! ### `PointerCover.Stack.Script` -/
abbrev scrV : Type := Unit ⊕ ℕ ⊕ (PointerCover.Stack.Script × PointerCover.Stack.Script) ⊕ (PointerCover.Stack.Script × PointerCover.Stack.Script)
def scrMk : scrV → PointerCover.Stack.Script
  | .inl () => .nil
  | .inr (.inl x0) => .say x0
  | .inr (.inr (.inl (x0,x1))) => .seq x0 x1
  | .inr (.inr (.inr ((x0,x1)))) => .loop x0 x1
def scrView : PointerCover.Stack.Script → scrV
  | .nil  => .inl ()
  | .say x0 => .inr (.inl x0)
  | .seq x0 x1 => .inr (.inr (.inl (x0,x1)))
  | .loop x0 x1 => .inr (.inr (.inr ((x0,x1))))
theorem scr_mkview (t : PointerCover.Stack.Script) : scrMk (scrView t) = t := by cases t <;> rfl
theorem scr_viewmk (v : scrV) : scrView (scrMk v) = v := by
  rcases v with ⟨_⟩ | _ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
theorem scr_mk_comp : Computable (scrMk : scrV → PointerCover.Stack.Script) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : scrV => match v with | .inl _ => 0 | .inr (.inl p) => 3*(encode p)+1 | .inr (.inr (.inl p)) => 3*(Nat.pair (encode p.1) (encode p.2))+2 | .inr (.inr (.inr (p))) => 3*(Nat.pair (encode p.1) (encode p.2))+3) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨_⟩ | _ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
theorem scr_view_comp : Computable (scrView : PointerCover.Stack.Script → scrV) := inv_comp scr_mk_comp scr_viewmk scr_mkview
@[rcomp] theorem scr_say : Computable fun p : ℕ => (.say p : PointerCover.Stack.Script) := by
  have h : Computable fun p : ℕ => (.inr (.inl p) : scrV) := by comp
  exact scr_mk_comp.comp h
@[rcomp] theorem scr_seq : Computable fun p : PointerCover.Stack.Script × PointerCover.Stack.Script => (.seq p.1 p.2 : PointerCover.Stack.Script) := by
  have h : Computable fun p : PointerCover.Stack.Script × PointerCover.Stack.Script => (.inr (.inr (.inl p)) : scrV) := by comp
  exact scr_mk_comp.comp h
@[rcomp] theorem scr_loop : Computable fun p : PointerCover.Stack.Script × PointerCover.Stack.Script => (.loop p.1 p.2 : PointerCover.Stack.Script) := by
  have h : Computable fun p : PointerCover.Stack.Script × PointerCover.Stack.Script => (.inr (.inr (.inr (p))) : scrV) := by comp
  exact scr_mk_comp.comp h
def scr_d0 : PointerCover.Stack.Script → Option (Unit)
  | .nil => some ()
  | _ => none
theorem scr_d0_comp : Computable (scr_d0 : PointerCover.Stack.Script → Option (Unit)) := by
  have h : Computable fun v : scrV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp scr_view_comp).of_eq fun t => by cases t <;> rfl
def scr_d1 : PointerCover.Stack.Script → Option (ℕ)
  | .say x0 => some x0
  | _ => none
theorem scr_d1_comp : Computable (scr_d1 : PointerCover.Stack.Script → Option (ℕ)) := by
  have h : Computable fun v : scrV => (match v with | .inr (.inl x) => some x | _ => none : Option (ℕ)) := by comp
  exact (h.comp scr_view_comp).of_eq fun t => by cases t <;> rfl
def scr_d2 : PointerCover.Stack.Script → Option (PointerCover.Stack.Script × PointerCover.Stack.Script)
  | .seq x0 x1 => some (x0,x1)
  | _ => none
theorem scr_d2_comp : Computable (scr_d2 : PointerCover.Stack.Script → Option (PointerCover.Stack.Script × PointerCover.Stack.Script)) := by
  have h : Computable fun v : scrV => (match v with | .inr (.inr (.inl x)) => some x | _ => none : Option (PointerCover.Stack.Script × PointerCover.Stack.Script)) := by comp
  exact (h.comp scr_view_comp).of_eq fun t => by cases t <;> rfl
def scr_d3 : PointerCover.Stack.Script → Option (PointerCover.Stack.Script × PointerCover.Stack.Script)
  | .loop x0 x1 => some (x0,x1)
  | _ => none
theorem scr_d3_comp : Computable (scr_d3 : PointerCover.Stack.Script → Option (PointerCover.Stack.Script × PointerCover.Stack.Script)) := by
  have h : Computable fun v : scrV => (match v with | .inr (.inr (.inr (x))) => some x | _ => none : Option (PointerCover.Stack.Script × PointerCover.Stack.Script)) := by comp
  exact (h.comp scr_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.scrCases {t : γ → PointerCover.Stack.Script} {f0 : γ → σ} {f1 : γ → ℕ → σ} {f2 : γ → PointerCover.Stack.Script → PointerCover.Stack.Script → σ} {f3 : γ → PointerCover.Stack.Script → PointerCover.Stack.Script → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .nil) R f0)
    (h1 : RC F (fun p : γ × (ℕ) => I p.1 ∧ t p.1 = .say p.2) (fun p => R p.1) fun p => f1 p.1 p.2)
    (h2 : RC F (fun p : γ × (PointerCover.Stack.Script × PointerCover.Stack.Script) => I p.1 ∧ t p.1 = .seq p.2.1 p.2.2) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2)
    (h3 : RC F (fun p : γ × (PointerCover.Stack.Script × PointerCover.Stack.Script) => I p.1 ∧ t p.1 = .loop p.2.1 p.2.2) (fun p => R p.1) fun p => f3 p.1 p.2.1 p.2.2) :
    RC F I R fun c => PointerCover.Stack.Script.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) (f3 c) := by
  refine RC.stepU (o:=fun c => scr_d0 (t c)) ((h.app scr_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [scr_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [scr_d0])
  refine RC.step (o:=fun c => scr_d1 (t c)) (f:=fun c p => f1 c p) ((h.app scr_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [scr_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [scr_d1] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => scr_d2 (t c)) (f:=fun c p => f2 c p.1 p.2) ((h.app scr_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [scr_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [scr_d2] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => scr_d3 (t c)) (f:=fun c p => f3 c p.1 p.2) ((h.app scr_d3_comp).mono fun c h => h.1.1.1) (h3.mono fun p h => ⟨h.1.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [scr_d3] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [scr_d3] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [scr_d0,scr_d1,scr_d2,scr_d3]
/-! ### `Calc.Src` -/
noncomputable def srcCode : Calc.Src → ℕ
  | .seed => 0
  | .mv p q => Nat.pair (srcCode p) (srcCode q)+1
theorem src_inj : Function.Injective (srcCode : Calc.Src → ℕ) := by
  intro x
  induction x with
  | seed   =>
    intro y h
    cases y with
    | seed => rfl
    | _ => simp only [srcCode] at h; omega
  | mv p q ihp ihq =>
    intro y h
    cases y with
    | mv p2 q2 =>
      simp only [srcCode] at h
      have h := Nat.add_right_cancel h
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := ihp (h.1)
      have e1 := ihq (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [srcCode] at h; omega
theorem src_surj : Function.Surjective (srcCode : Calc.Src → ℕ) := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases q0 : n = 0
    · exact ⟨.seed,q0.symm⟩
    obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 1*t+1+j ∧ j < 1 := ⟨(n-1)/1,(n-1)%1,by omega,by omega⟩
    obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
    obtain ⟨xp,hp⟩ := ih a0 (by omega)
    obtain ⟨xq,hq⟩ := ih r0 (by omega)
    refine ⟨.mv xp xq,?_⟩
    simp only [srcCode,hp,hq,rr0]; omega
noncomputable instance : Primcodable (Calc.Src) := ofCode srcCode ⟨src_inj,src_surj⟩
instance : Full (Calc.Src) := ofCode_full ⟨src_inj,src_surj⟩
/-! ### `Calc.Src` -/
abbrev srcV : Type := Unit ⊕ (Calc.Src × Calc.Src)
def srcMk : srcV → Calc.Src
  | .inl () => .seed
  | .inr ((x0,x1)) => .mv x0 x1
def srcView : Calc.Src → srcV
  | .seed  => .inl ()
  | .mv x0 x1 => .inr ((x0,x1))
theorem src_mkview (t : Calc.Src) : srcMk (srcView t) = t := by cases t <;> rfl
theorem src_viewmk (v : srcV) : srcView (srcMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_,_⟩ <;> rfl
theorem src_mk_comp : Computable (srcMk : srcV → Calc.Src) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : srcV => match v with | .inl _ => 0 | .inr (p) => Nat.pair (encode p.1) (encode p.2)+1) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨_⟩ | ⟨_,_⟩ <;> rfl
theorem src_view_comp : Computable (srcView : Calc.Src → srcV) := inv_comp src_mk_comp src_viewmk src_mkview
@[rcomp] theorem src_mv : Computable fun p : Calc.Src × Calc.Src => (.mv p.1 p.2 : Calc.Src) := by
  have h : Computable fun p : Calc.Src × Calc.Src => (.inr (p) : srcV) := by comp
  exact src_mk_comp.comp h
def src_d0 : Calc.Src → Option (Unit)
  | .seed => some ()
  | _ => none
theorem src_d0_comp : Computable (src_d0 : Calc.Src → Option (Unit)) := by
  have h : Computable fun v : srcV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp src_view_comp).of_eq fun t => by cases t <;> rfl
def src_d1 : Calc.Src → Option (Calc.Src × Calc.Src)
  | .mv x0 x1 => some (x0,x1)
  | _ => none
theorem src_d1_comp : Computable (src_d1 : Calc.Src → Option (Calc.Src × Calc.Src)) := by
  have h : Computable fun v : srcV => (match v with | .inr (x) => some x | _ => none : Option (Calc.Src × Calc.Src)) := by comp
  exact (h.comp src_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.srcCases {t : γ → Calc.Src} {f0 : γ → σ} {f1 : γ → Calc.Src → Calc.Src → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .seed) R f0)
    (h1 : RC F (fun p : γ × (Calc.Src × Calc.Src) => I p.1 ∧ t p.1 = .mv p.2.1 p.2.2) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2) :
    RC F I R fun c => Calc.Src.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) := by
  refine RC.stepU (o:=fun c => src_d0 (t c)) ((h.app src_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [src_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [src_d0])
  refine RC.step (o:=fun c => src_d1 (t c)) (f:=fun c p => f1 c p.1 p.2) ((h.app src_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [src_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [src_d1] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [src_d0,src_d1]
/-! ### `Compose.Te ι` -/
noncomputable def teCode {ι : Type} [Primcodable ι] [Full ι] : Compose.Te ι → ℕ
  | .z => 0
  | .pw e r => 2*(Nat.pair (teCode e) (teCode r))+1
  | .ep f r => 2*(Nat.pair (encode f) (teCode r))+2
theorem te_inj {ι : Type} [Primcodable ι] [Full ι] : Function.Injective (teCode : Compose.Te ι → ℕ) := by
  intro x
  induction x with
  | z   =>
    intro y h
    cases y with
    | z => rfl
    | _ => simp only [teCode] at h; omega
  | pw e r ihe ihr =>
    intro y h
    cases y with
    | pw e2 r2 =>
      simp only [teCode] at h
      have h := mul_right_injective₀ (a:=2) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := ihe (h.1)
      have e1 := ihr (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [teCode] at h; omega
  | ep f r ihr =>
    intro y h
    cases y with
    | ep f2 r2 =>
      simp only [teCode] at h
      have h := mul_right_injective₀ (a:=2) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := encode_injective (h.1)
      have e1 := ihr (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [teCode] at h; omega
theorem te_surj {ι : Type} [Primcodable ι] [Full ι] : Function.Surjective (teCode : Compose.Te ι → ℕ) := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases q0 : n = 0
    · exact ⟨.z,q0.symm⟩
    obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 2*t+1+j ∧ j < 2 := ⟨(n-1)/2,(n-1)%2,by omega,by omega⟩
    by_cases p0 : j = 0
    · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
      obtain ⟨xe,he⟩ := ih a0 (by omega)
      obtain ⟨xr,hr⟩ := ih r0 (by omega)
      refine ⟨.pw xe xr,?_⟩
      simp only [teCode,he,hr,rr0]; omega
    obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
    obtain ⟨xf,hf⟩ := Full.surj (α:=ι) a0
    obtain ⟨xr,hr⟩ := ih r0 (by omega)
    refine ⟨.ep xf xr,?_⟩
    simp only [teCode,hf,hr,rr0]; omega
noncomputable instance {ι : Type} [Primcodable ι] [Full ι] : Primcodable (Compose.Te ι) := ofCode teCode ⟨te_inj,te_surj⟩
instance {ι : Type} [Primcodable ι] [Full ι] : Full (Compose.Te ι) := ofCode_full ⟨te_inj,te_surj⟩
/-! ### `Compose.Te ι` -/
abbrev teV {ι : Type} [Primcodable ι] [Full ι] : Type := Unit ⊕ ((Compose.Te ι) × (Compose.Te ι)) ⊕ (ι × (Compose.Te ι))
def teMk {ι : Type} [Primcodable ι] [Full ι] : teV (ι:=ι) → Compose.Te ι
  | .inl () => .z
  | .inr (.inl (x0,x1)) => .pw x0 x1
  | .inr (.inr ((x0,x1))) => .ep x0 x1
def teView {ι : Type} [Primcodable ι] [Full ι] : Compose.Te ι → teV (ι:=ι)
  | .z  => .inl ()
  | .pw x0 x1 => .inr (.inl (x0,x1))
  | .ep x0 x1 => .inr (.inr ((x0,x1)))
theorem te_mkview {ι : Type} [Primcodable ι] [Full ι] (t : Compose.Te ι) : teMk (teView t) = t := by cases t <;> rfl
theorem te_viewmk {ι : Type} [Primcodable ι] [Full ι] (v : teV (ι:=ι)) : teView (teMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
theorem te_mk_comp {ι : Type} [Primcodable ι] [Full ι] : Computable (teMk : teV (ι:=ι) → Compose.Te ι) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : teV (ι:=ι) => match v with | .inl _ => 0 | .inr (.inl p) => 2*(Nat.pair (encode p.1) (encode p.2))+1 | .inr (.inr (p)) => 2*(Nat.pair (encode p.1) (encode p.2))+2) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
theorem te_view_comp {ι : Type} [Primcodable ι] [Full ι] : Computable (teView : Compose.Te ι → teV (ι:=ι)) := inv_comp te_mk_comp te_viewmk te_mkview
@[rcomp] theorem te_pw {ι : Type} [Primcodable ι] [Full ι] : Computable fun p : (Compose.Te ι) × (Compose.Te ι) => (.pw p.1 p.2 : Compose.Te ι) := by
  have h : Computable fun p : (Compose.Te ι) × (Compose.Te ι) => (.inr (.inl p) : teV (ι:=ι)) := by comp
  exact te_mk_comp.comp h
@[rcomp] theorem te_ep {ι : Type} [Primcodable ι] [Full ι] : Computable fun p : ι × (Compose.Te ι) => (.ep p.1 p.2 : Compose.Te ι) := by
  have h : Computable fun p : ι × (Compose.Te ι) => (.inr (.inr (p)) : teV (ι:=ι)) := by comp
  exact te_mk_comp.comp h
def te_d0 {ι : Type} [Primcodable ι] [Full ι] : Compose.Te ι → Option (Unit)
  | .z => some ()
  | _ => none
theorem te_d0_comp {ι : Type} [Primcodable ι] [Full ι] : Computable (te_d0 : Compose.Te ι → Option (Unit)) := by
  have h : Computable fun v : teV (ι:=ι) => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp te_view_comp).of_eq fun t => by cases t <;> rfl
def te_d1 {ι : Type} [Primcodable ι] [Full ι] : Compose.Te ι → Option ((Compose.Te ι) × (Compose.Te ι))
  | .pw x0 x1 => some (x0,x1)
  | _ => none
theorem te_d1_comp {ι : Type} [Primcodable ι] [Full ι] : Computable (te_d1 : Compose.Te ι → Option ((Compose.Te ι) × (Compose.Te ι))) := by
  have h : Computable fun v : teV (ι:=ι) => (match v with | .inr (.inl x) => some x | _ => none : Option ((Compose.Te ι) × (Compose.Te ι))) := by comp
  exact (h.comp te_view_comp).of_eq fun t => by cases t <;> rfl
def te_d2 {ι : Type} [Primcodable ι] [Full ι] : Compose.Te ι → Option (ι × (Compose.Te ι))
  | .ep x0 x1 => some (x0,x1)
  | _ => none
theorem te_d2_comp {ι : Type} [Primcodable ι] [Full ι] : Computable (te_d2 : Compose.Te ι → Option (ι × (Compose.Te ι))) := by
  have h : Computable fun v : teV (ι:=ι) => (match v with | .inr (.inr (x)) => some x | _ => none : Option (ι × (Compose.Te ι))) := by comp
  exact (h.comp te_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.teCases {ι : Type} [Primcodable ι] [Full ι] {t : γ → Compose.Te ι} {f0 : γ → σ} {f1 : γ → (Compose.Te ι) → (Compose.Te ι) → σ} {f2 : γ → ι → (Compose.Te ι) → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .z) R f0)
    (h1 : RC F (fun p : γ × ((Compose.Te ι) × (Compose.Te ι)) => I p.1 ∧ t p.1 = .pw p.2.1 p.2.2) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2)
    (h2 : RC F (fun p : γ × (ι × (Compose.Te ι)) => I p.1 ∧ t p.1 = .ep p.2.1 p.2.2) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) :
    RC F I R fun c => Compose.Te.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) := by
  refine RC.stepU (o:=fun c => te_d0 (t c)) ((h.app te_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [te_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [te_d0])
  refine RC.step (o:=fun c => te_d1 (t c)) (f:=fun c p => f1 c p.1 p.2) ((h.app te_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [te_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [te_d1] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => te_d2 (t c)) (f:=fun c p => f2 c p.1 p.2) ((h.app te_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [te_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [te_d2] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [te_d0,te_d1,te_d2]

/-! ### `Expr` and `Cnf` -/
open PointerCover.Stack (Expr Cnf Mixed)
mutual
noncomputable def exCode : Expr → ℕ
  | .seed => 0
  | .move s p q c => Nat.pair s (Nat.pair (exCode p) (Nat.pair (exCode q) (cnfCode c)))+1
noncomputable def cnfCode : List (Option Expr × NONote) → ℕ
  | [] => 0
  | d::c => Nat.pair (digCode d) (cnfCode c)+1
noncomputable def digCode : Option Expr × NONote → ℕ
  | (o,f) => Nat.pair (oexCode o) (encode f)
noncomputable def oexCode : Option Expr → ℕ
  | none => 0
  | some e => exCode e+1
end
mutual
theorem ex_inj' : ∀ a b, exCode a = exCode b → a = b
  | .seed,.seed,_ => rfl
  | .seed,.move _ _ _ _,h => by simp only [exCode] at h; omega
  | .move _ _ _ _,.seed,h => by simp only [exCode] at h; omega
  | .move s p q c,.move s2 p2 q2 c2,h => by
    simp only [exCode,Nat.add_right_cancel_iff,Nat.pair_eq_pair] at h
    obtain ⟨h1,h2,h3,h4⟩ := h
    rw [h1,ex_inj' p p2 h2,ex_inj' q q2 h3,cnf_inj' c c2 h4]
theorem cnf_inj' : ∀ a b, cnfCode a = cnfCode b → a = b
  | [],[],_ => rfl
  | [],_::_,h => by simp only [cnfCode] at h; omega
  | _::_,[],h => by simp only [cnfCode] at h; omega
  | d::c,d2::c2,h => by
    simp only [cnfCode,Nat.add_right_cancel_iff,Nat.pair_eq_pair] at h
    rw [dig_inj' d d2 h.1,cnf_inj' c c2 h.2]
theorem dig_inj' : ∀ a b, digCode a = digCode b → a = b
  | (o,f),(o2,f2),h => by
    simp only [digCode,Nat.pair_eq_pair] at h
    rw [oex_inj' o o2 h.1,encode_injective h.2]
theorem oex_inj' : ∀ a b, oexCode a = oexCode b → a = b
  | none,none,_ => rfl
  | none,some _,h => by simp only [oexCode] at h; omega
  | some _,none,h => by simp only [oexCode] at h; omega
  | some a,some b,h => by simp only [oexCode,Nat.add_right_cancel_iff] at h; rw [ex_inj' a b h]
end
theorem ex_inj : Function.Injective exCode := fun a b => ex_inj' a b
theorem ex_all (n : ℕ) : (∃ e, exCode e = n) ∧ (∃ c, cnfCode c = n) ∧ ∃ o, oexCode o = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨⟨.seed,rfl⟩,⟨[],rfl⟩,⟨none,rfl⟩⟩
    | succ n =>
      obtain ⟨a,b,rfl,ha,hb⟩ := ups n
      refine ⟨?_,?_,?_⟩
      · obtain ⟨c,d,rfl,hc,hd⟩ := ups b
        obtain ⟨e,f,rfl,he,hf⟩ := ups d
        obtain ⟨p,rfl⟩ := (ih c (by omega)).1
        obtain ⟨q,rfl⟩ := (ih e (by omega)).1
        obtain ⟨r,rfl⟩ := (ih f (by omega)).2.1
        exact ⟨.move a p q r,by simp only [exCode]⟩
      · obtain ⟨c,d,rfl,hc,hd⟩ := ups a
        obtain ⟨o,rfl⟩ := (ih c (by omega)).2.2
        obtain ⟨f,rfl⟩ := Full.surj (α:=NONote) d
        obtain ⟨r,rfl⟩ := (ih b (by omega)).2.1
        exact ⟨(o,f)::r,by simp only [cnfCode,digCode]⟩
      · obtain ⟨p,h⟩ := (ih (Nat.pair a b) (by omega)).1
        exact ⟨some p,by simp only [oexCode,h]⟩
theorem ex_surj : Function.Surjective exCode := fun n => (ex_all n).1
noncomputable instance : Primcodable Expr := ofCode exCode ⟨ex_inj,ex_surj⟩
instance : Full Expr := ofCode_full ⟨ex_inj,ex_surj⟩
theorem oex_eq : ∀ o : Option Expr, oexCode o = encode o
  | none => by simp only [oexCode]; rfl
  | some e => by simp only [oexCode]; rfl
theorem cnf_eq : ∀ c : List (Option Expr × NONote), cnfCode c = encode c
  | [] => by simp only [cnfCode]; rfl
  | (o,f)::c => by simp only [cnfCode,digCode,cnf_eq c,oex_eq]; rfl
theorem ex_enc (s p q c) : encode (Expr.move s p q c) = Nat.pair s (Nat.pair (encode p) (Nat.pair (encode q) (encode c)))+1 := by
  show exCode _ = _; simp only [exCode,cnf_eq]; rfl
/-! ### `Expr` -/
abbrev exV : Type := Unit ⊕ (ℕ × Expr × Expr × (List (Option Expr × NONote)))
def exMk : exV → Expr
  | .inl () => .seed
  | .inr ((x0,x1,x2,x3)) => .move x0 x1 x2 x3
def exView : Expr → exV
  | .seed  => .inl ()
  | .move x0 x1 x2 x3 => .inr ((x0,x1,x2,x3))
theorem ex_mkview (t : Expr) : exMk (exView t) = t := by cases t <;> rfl
theorem ex_viewmk (v : exV) : exView (exMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_,_,_,_⟩ <;> rfl
theorem ex_mk_comp : Computable (exMk : exV → Expr) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : exV => match v with | .inl _ => 0 | .inr (p) => Nat.pair (encode p.1) (Nat.pair (encode p.2.1) (Nat.pair (encode p.2.2.1) (encode p.2.2.2)))+1) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨_⟩ | ⟨_,_,_,_⟩ 
    · show exCode .seed = _; simp only [exCode]
    · exact ex_enc _ _ _ _
theorem ex_view_comp : Computable (exView : Expr → exV) := inv_comp ex_mk_comp ex_viewmk ex_mkview
@[rcomp] theorem ex_move : Computable fun p : ℕ × Expr × Expr × (List (Option Expr × NONote)) => (.move p.1 p.2.1 p.2.2.1 p.2.2.2 : Expr) := by
  have h : Computable fun p : ℕ × Expr × Expr × (List (Option Expr × NONote)) => (.inr (p) : exV) := by comp
  exact ex_mk_comp.comp h
def ex_d0 : Expr → Option (Unit)
  | .seed => some ()
  | _ => none
theorem ex_d0_comp : Computable (ex_d0 : Expr → Option (Unit)) := by
  have h : Computable fun v : exV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp ex_view_comp).of_eq fun t => by cases t <;> rfl
def ex_d1 : Expr → Option (ℕ × Expr × Expr × (List (Option Expr × NONote)))
  | .move x0 x1 x2 x3 => some (x0,x1,x2,x3)
  | _ => none
theorem ex_d1_comp : Computable (ex_d1 : Expr → Option (ℕ × Expr × Expr × (List (Option Expr × NONote)))) := by
  have h : Computable fun v : exV => (match v with | .inr (x) => some x | _ => none : Option (ℕ × Expr × Expr × (List (Option Expr × NONote)))) := by comp
  exact (h.comp ex_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.exCases {t : γ → Expr} {f0 : γ → σ} {f1 : γ → ℕ → Expr → Expr → (List (Option Expr × NONote)) → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .seed) R f0)
    (h1 : RC F (fun p : γ × (ℕ × Expr × Expr × (List (Option Expr × NONote))) => I p.1 ∧ t p.1 = .move p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :
    RC F I R fun c => Expr.casesOn (motive_1:=fun _ => σ) (t c) (f0 c) (f1 c) := by
  refine RC.stepU (o:=fun c => ex_d0 (t c)) ((h.app ex_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [ex_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [ex_d0])
  refine RC.step (o:=fun c => ex_d1 (t c)) (f:=fun c p => f1 c p.1 p.2.1 p.2.2.1 p.2.2.2) ((h.app ex_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [ex_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [ex_d1] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [ex_d0,ex_d1]

instance : Full (List (Option Expr × NONote)) := inferInstance
open Calc.Gen (Desc)
/-! ### `Desc` -/
abbrev descV : Type := NONote ⊕ ((List (Option Expr × NONote)))
def descMk : descV → Desc
  | .inl x0 => .low x0
  | .inr (x0) => .idx x0
def descView : Desc → descV
  | .low x0 => .inl x0
  | .idx x0 => .inr (x0)
theorem desc_mkview (t : Desc) : descMk (descView t) = t := by cases t <;> rfl
theorem desc_viewmk (v : descV) : descView (descMk v) = v := by
  rcases v with _ | _ <;> rfl
def descEquiv : Desc ≃ descV := ⟨descView,descMk,desc_mkview,desc_viewmk⟩
noncomputable instance : Primcodable (Desc) := Primcodable.ofEquiv _ descEquiv
theorem desc_view_comp : Computable (descView : Desc → descV) := (Primrec.of_equiv (e:=descEquiv)).to_comp
theorem desc_mk_comp : Computable (descMk : descV → Desc) := (Primrec.of_equiv_symm (e:=descEquiv)).to_comp
@[rcomp] theorem desc_low : Computable fun p : NONote => (.low p : Desc) := by
  have h : Computable fun p : NONote => (.inl p : descV) := by comp
  exact desc_mk_comp.comp h
@[rcomp] theorem desc_idx : Computable fun p : (List (Option Expr × NONote)) => (.idx p : Desc) := by
  have h : Computable fun p : (List (Option Expr × NONote)) => (.inr (p) : descV) := by comp
  exact desc_mk_comp.comp h
def desc_d0 : Desc → Option (NONote)
  | .low x0 => some x0
  | _ => none
theorem desc_d0_comp : Computable (desc_d0 : Desc → Option (NONote)) := by
  have h : Computable fun v : descV => (match v with | .inl x => some x | _ => none : Option (NONote)) := by comp
  exact (h.comp desc_view_comp).of_eq fun t => by cases t <;> rfl
def desc_d1 : Desc → Option ((List (Option Expr × NONote)))
  | .idx x0 => some x0
  | _ => none
theorem desc_d1_comp : Computable (desc_d1 : Desc → Option ((List (Option Expr × NONote)))) := by
  have h : Computable fun v : descV => (match v with | .inr (x) => some x | _ => none : Option ((List (Option Expr × NONote)))) := by comp
  exact (h.comp desc_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.descCases {t : γ → Desc} {f0 : γ → NONote → σ} {f1 : γ → (List (Option Expr × NONote)) → σ} (h : RC F I R t)
    (h0 : RC F (fun p : γ × (NONote) => I p.1 ∧ t p.1 = .low p.2) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h1 : RC F (fun p : γ × ((List (Option Expr × NONote))) => I p.1 ∧ t p.1 = .idx p.2) (fun p => R p.1) fun p => f1 p.1 p.2) :
    RC F I R fun c => Desc.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) := by
  refine RC.step (o:=fun c => desc_d0 (t c)) (f:=fun c p => f0 c p) ((h.app desc_d0_comp).mono fun c h => h) (h0.mono fun p h => ⟨h.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [desc_d0] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [desc_d0] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => desc_d1 (t c)) (f:=fun c p => f1 c p) ((h.app desc_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [desc_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [desc_d1] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [desc_d0,desc_d1]

theorem desc_full : Function.Surjective (encode : Desc → ℕ) := fun n => by
  obtain ⟨v,h⟩ := Full.surj (α:=descV) n
  exact ⟨descMk v,by show encode (descView (descMk v)) = n; rw [desc_viewmk,h]⟩
instance : Full Desc := ⟨desc_full⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Comp

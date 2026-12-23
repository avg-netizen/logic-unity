exec(open('gen.py').read())
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
T='''import LogicUnity.CrossRepo.RoadCrossRootMainCompType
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

'''
def code(ty,short,cases,inj,surj,params='',full=True):
    s=f'noncomputable def {short}Code {params}: {ty} → ℕ\n'
    for l,r in cases: s+=f'  | {l} => {r}\n'
    s+=inj+surj
    s+=f'noncomputable instance {params}: Primcodable ({ty}) := ofCode {short}Code ⟨{short}_inj,{short}_surj⟩\n'
    s+=f'instance {params}: Full ({ty}) := ofCode_full ⟨{short}_inj,{short}_surj⟩\n'
    return s
T+=code('ONote','on',[('.zero','0'),('.oadd e n a','Nat.pair (onCode e) (Nat.pair (encode n) (onCode a))+1')],
'''theorem on_inj : Function.Injective onCode := by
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
''','''theorem on_surj : Function.Surjective onCode := fun n => by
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
''')
T+=gen('ONote','on',[('zero',[]),('oadd',['ONote','ℕ+','ONote'])],kind='match v with | .inl _ => 0 | .inr p => Nat.pair (encode p.1) (Nat.pair (encode p.2.1) (encode p.2.2))+1')
T+='''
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
'''
def simple(ty,short,ctors,params='',extra=''):
    # ctors: (name,[(argname,kind)]) kind 'r' recursive else Full type
    m=sum(1 for _,a in ctors if not a); k=len(ctors)-m
    cs=[];z=0;j=0;o=[]
    def pr(xs): return xs[0] if len(xs)==1 else f'Nat.pair ({xs[0]}) ({pr(xs[1:])})'
    kinds=[]
    for n,a in ctors:
        if not a: cs.append((f'.{n}',str(z))); kinds.append(('z',z)); z+=1
        else:
            e=pr([f'{short}Code {x}' if t=='r' else f'encode {x}' for x,t in a])
            rhs=(f'{k}*({e})' if k>1 else f'{e}')+f'+{m+j}'
            cs.append((f'.{n} '+' '.join(x for x,_ in a),rhs)); kinds.append(('k',j)); j+=1
    inj=f'theorem {short}_inj {params}: Function.Injective ({short}Code : {ty} → ℕ) := by\n  intro x\n  induction x with\n'
    for (n,a),kd in zip(ctors,kinds):
        ihs=[f'ih{x}' for x,t in a if t=='r']
        inj+=f'  | {n} {" ".join(x for x,_ in a)} {" ".join(ihs)} =>\n    intro y h\n    cases y with\n'
        inj+=f'    | {n} {" ".join(x+"2" for x,_ in a)} =>\n' if a else f'    | {n} => rfl\n'
        if a:
            inj+=f'      simp only [{short}Code] at h\n      have h := {"mul_right_injective₀ (a:="+str(k)+") (by norm_num) (Nat.add_right_cancel h)" if k>1 else "Nat.add_right_cancel h"}\n      try dsimp only at h\n      try simp only [Nat.pair_eq_pair] at h\n'
            n_=len(a)
            for i,(x,t) in enumerate(a):
                pj='h' if n_==1 else ('h'+'.2'*i+('.1' if i<n_-1 else ''))
                inj+=f'      have e{i} := '+(f'ih{x} ({pj})' if t=='r' else f'encode_injective ({pj})')+'\n'
            inj+='      '+' '.join(f'subst e{i};' for i in range(n_))+' rfl\n'
        inj+=f'    | _ => simp only [{short}Code] at h; omega\n' if len(ctors)>1 else ''
    sur=f'theorem {short}_surj {params}: Function.Surjective ({short}Code : {ty} → ℕ) := fun n => by\n  induction n using Nat.strong_induction_on with\n  | _ n ih =>\n'
    for (n,a),kd in zip(ctors,kinds):
        if kd[0]=='z': sur+=f'    by_cases q{kd[1]} : n = {kd[1]}\n    · exact ⟨.{n},q{kd[1]}.symm⟩\n'
    sur+=f'    obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = {k}*t+{m}+j ∧ j < {k} := ⟨(n-{m})/{k},(n-{m})%{k},by omega,by omega⟩\n'
    jj=0
    ks=[(n,a) for n,a in ctors if a]
    for i,(n,a) in enumerate(ks):
        last = i==len(ks)-1
        ind='    '
        if not last: sur+=f'    by_cases p{i} : j = {i}\n    · '; ind='      '
        else: sur+='    '
        cur='t'; first=True; L=[]
        for q in range(len(a)-1):
            L.append(f'obtain ⟨a{q},r{q},rr{q},la{q},lr{q}⟩ := ups {cur}'); cur=f'r{q}'
        vs=[f'a{q}' for q in range(len(a)-1)]+[cur]
        for (x,t),v in zip(a,vs):
            L.append(f'obtain ⟨x{x},h{x}⟩ := ih {v} (by omega)' if t=='r' else f'obtain ⟨x{x},h{x}⟩ := Full.surj (α:={t}) {v}')
        L.append(f'refine ⟨.{n} {" ".join("x"+x for x,_ in a)},?_⟩')
        L.append(f'simp only [{short}Code,{",".join("h"+x for x,_ in a)}'+''.join(f',rr{q}' for q in range(len(a)-1))+']; omega')
        sur+=('\n'+ind).join(L)+'\n'
    return f'/-! ### `{ty}` -/\n'+extra+code(ty,short,cs,inj,sur,params)

def kind(ty,short,ctors,V=None):
    m=sum(1 for _,a in ctors if not a); k=len(ctors)-m; z=0;j=0;alts=[];K=len(ctors)
    def pr(xs): return xs[0] if len(xs)==1 else f'Nat.pair ({xs[0]}) ({pr(xs[1:])})'
    for i,(n,a) in enumerate(ctors):
        if not a: alts.append(f'| {inj(i,K,"_")} => {z}'); z+=1
        else:
            e=pr([f'encode {x}' for x in (projs('p',len(a)))]); alts.append(f'| {inj(i,K,"p")} => '+(f'{k}*({e})' if k>1 else e)+f'+{m+j}'); j+=1
    return 'match v with '+' '.join(alts)
def both(ty,short,ctors,tys):
    return simple(ty,short,ctors)+gen(ty,short,[(n,[ (ty if t=='r' else t) for _,t in a]) for n,a in ctors],kind=kind(ty,short,ctors))
T+=both('Compose.Tm','tm',[('z',[]),('pw',[('e','r'),('r','r')]),('ep',[('f','NONote'),('r','r')])],None)
T+=both('PointerCover.Stack.Script','scr',[('nil',[]),('say',[('p','ℕ')]),('seq',[('s','r'),('t','r')]),('loop',[('s','r'),('a','r')])],None)
T+=both('Calc.Src','src',[('seed',[]),('mv',[('p','r'),('q','r')])],None)
T+=simple('Compose.Te ι','te',[('z',[]),('pw',[('e','r'),('r','r')]),('ep',[('f','ι'),('r','r')])],params='{ι : Type} [Primcodable ι] [Full ι] ').replace('teCode : Compose.Te ι → ℕ','teCode : Compose.Te ι → ℕ')
T+=gen('Compose.Te ι','te',[('z',[]),('pw',['Compose.Te ι','Compose.Te ι']),('ep',['ι','Compose.Te ι'])],kind=kind('','te',[('z',[]),('pw',[('e','r'),('r','r')]),('ep',[('f','ι'),('r','r')])]),params='{ι : Type} [Primcodable ι] [Full ι] ',pvars='(ι:=ι)')
T+='''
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
'''
def G(ty,short,ctors,tail='rfl'):
    t=gen(ty,short,[(n,[ (ty if t=='r' else t) for _,t in a]) for n,a in ctors],kind=kind(ty,short,ctors))
    return t
def fix(t,short,old,new):
    i=t.index(f'theorem {short}_mk_comp'); assert old in t[i:]
    return t[:i]+t[i:].replace(old,new,1)
t=G('Expr','ex',[('seed',[]),('move',[('s','ℕ'),('p','r'),('q','r'),('c','List (Option Expr × NONote)')])])
t=fix(t,'ex','<;> rfl','\n    · show exCode .seed = _; simp only [exCode]\n    · exact ex_enc _ _ _ _')
T+=t
T+='''
instance : Full (List (Option Expr × NONote)) := inferInstance
'''
T+='open Calc.Gen (Desc)\n'
T+=gen('Desc','desc',[('low',['NONote']),('idx',['List (Option Expr × NONote)'])])
T+='''
theorem desc_full : Function.Surjective (encode : Desc → ℕ) := fun n => by
  obtain ⟨v,h⟩ := Full.surj (α:=descV) n
  exact ⟨descMk v,by show encode (descView (descMk v)) = n; rw [desc_viewmk,h]⟩
instance : Full Desc := ⟨desc_full⟩
'''
T+='end LogicUnity.CrossRepo.RoadCrossRoot.Comp\n'
open(L+'RoadCrossRootMainCompRec.lean','w').write(T)

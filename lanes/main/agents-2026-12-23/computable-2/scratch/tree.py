exec(open('rec.py').read().split("exec(open('gen.py').read())")[0])
exec(open('gen.py').read())
src=open('rec.py').read()
exec(src[src.index("def kind("):src.index("def both(")])
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
fams={'Tr':('tr',[('leaf',['Pat','ℕ']),('src',['Calc.Src']),('stub',['Tr']),('row',['Op','Tr','Sp','Wd']),('big',['Op','Tr','Tr','Sp','Wd'])]),
 'Sp':('sp',[('eps',[]),('ins',['ℕ','Tr','Tr'])]),
 'Wd':('wd',[('one',['Sp']),('put',['Sp','Tr']),('sm',['Sp','Pat','ℕ']),('cat',['Wd','Wd']),('cap',['Sp','Wd']),('inn',['Sp','Wd']),('ptr',['Sp','Wd','Wd']),('ovr',['Sp','Wd','Pat','ℕ']),('nst',['Sp','Wd','Wd','Wd']),('hi',['Sp','Wd','ℕ']),('mk',['Sp','Wd','List Dir','ℕ'])])}
tag={'leaf':0,'src':1,'stub':2,'row':3,'big':6}
def pr(xs): return xs[0] if len(xs)==1 else f'Nat.pair ({xs[0]}) ({pr(xs[1:])})'
def cd(t,x,enc=False):
    if t in fams: return (f'encode {x}' if enc else f'{fams[t][0]}Code {x}')
    if t=='List Dir': return f'dirsCode {x}'
    return f'encode {x}'
def rhs(T,c,a,xs,enc=False):
    if not a: return '0'
    if a[0]=='Op': return f'9*({pr([cd(t,x,enc) for t,x in list(zip(a,xs))[1:]])})+({tag[c]}+opN {xs[0]})'
    e=pr([cd(t,x,enc) for t,x in zip(a,xs)])
    if T=='Tr': return f'9*({e})+{tag[c]}'
    if T=='Sp': return f'{e}+1'
    return f'11*({e})+{[k for k,_ in fams["Wd"][1]].index(c)}'
def vs(a,s=''): return [f'x{i}{s}' for i in range(len(a))]
T='''import LogicUnity.CrossRepo.RoadCrossRootMainCompRec
/-!
# The terms of the recursive class as `Primcodable` types

The three mutual types `Tr`, `Sp`, `Wd` of `RoadCrossRootTreeSyn` and `Mixed`. Written by `computable/scratch/tree.py`.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA LogicUnity.TrackA.Raw Encodable
open Calc.Gen (Op Dir Tr Sp Wd Desc)
open PointerCover.Stack (Expr Cnf Mixed)
variable {β γ σ τ ρ : Type} [Primcodable β] [Primcodable γ] [Primcodable σ] [Primcodable τ] [Primcodable ρ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

def opN : Op → ℕ | .opn => 0 | .cls => 1 | .inn => 2
@[rcomp] theorem c_opN : Computable fun o => opN o := by comp
theorem opN_lt (o) : opN o < 3 := by cases o <;> decide
theorem opN_inj {a b} (h : opN a = opN b) : a = b := by cases a <;> cases b <;> first | rfl | cases h
theorem opN_surj {n : ℕ} (h : n < 3) : ∃ o, opN o = n := by
  rcases n with _|_|_|n
  exacts [⟨.opn,rfl⟩,⟨.cls,rfl⟩,⟨.inn,rfl⟩,by omega]
def dirN : Dir → ℕ | .l => 0 | .r => 1 | .c => 2 | .s => 3
@[rcomp] theorem c_dirN : Computable fun o => dirN o := by comp
theorem dirN_lt (o) : dirN o < 4 := by cases o <;> decide
theorem dirN_inj {a b} (h : dirN a = dirN b) : a = b := by cases a <;> cases b <;> first | rfl | cases h
def dirsCode (l : List Dir) : ℕ := l.foldr (fun d s => 4*s+dirN d+1) 0
@[rcomp] theorem c_dirsCode : Computable fun l => dirsCode l := by comp
theorem dirs_inj : ∀ a b, dirsCode a = dirsCode b → a = b
  | [],[],_ => rfl
  | [],_::_,h => by simp only [dirsCode,List.foldr_cons,List.foldr_nil] at h; omega
  | _::_,[],h => by simp only [dirsCode,List.foldr_cons,List.foldr_nil] at h; omega
  | d::a,e::b,h => by
    change 4*dirsCode a+dirN d+1 = 4*dirsCode b+dirN e+1 at h
    have := dirN_lt d; have := dirN_lt e
    rw [dirN_inj (a:=d) (b:=e) (by omega),dirs_inj a b (by omega)]
theorem dirs_surj (n : ℕ) : ∃ l, dirsCode l = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨[],rfl⟩
    | succ n =>
      obtain ⟨l,h⟩ := ih (n/4) (by omega)
      obtain ⟨d,k⟩ : ∃ d, dirN d = n%4 := by
        have : n%4 < 4 := Nat.mod_lt _ (by norm_num)
        generalize n%4 = m at this
        rcases m with _|_|_|_|m
        exacts [⟨.l,rfl⟩,⟨.r,rfl⟩,⟨.c,rfl⟩,⟨.s,rfl⟩,by omega]
      exact ⟨d::l,by change 4*dirsCode l+dirN d+1 = _; omega⟩

/-! ### Codes -/
mutual
'''
for ty,(sh,cs) in fams.items():
    T+=f'noncomputable def {sh}Code : {ty} → ℕ\n'
    for c,a in cs: T+=f'  | .{c} {" ".join(vs(a))} => {rhs(ty,c,a,vs(a))}\n'.replace('  =>',' =>')
T+='end\n'
allc=','.join(f'{sh}Code' for sh,_ in fams.values())
for ty,(sh,cs) in fams.items(): pass
T+='mutual\n'
for ty,(sh,cs) in fams.items():
    T+=f'theorem {sh}_inj (x y : {ty}) (h : {sh}Code x = {sh}Code y) : x = y := by\n  cases x with\n'
    for c,a in cs:
        T+=f'  | {c} {" ".join(vs(a))} =>\n    cases y with\n    | {c} {" ".join(vs(a,"y"))} =>\n'
        if not a: T+='      rfl\n'
        else:
            T+=f'      simp only [{sh}Code] at h\n'
            r=list(zip(a,vs(a),vs(a,'y')))
            if a[0]=='Op':
                T+='      have o1 := opN_lt x0; have o2 := opN_lt x0y\n      have e0 := opN_inj (a:=x0) (b:=x0y) (by omega)\n'
                r=r[1:]; st=1
            else: st=0
            n=len(r)
            lhs=pr([cd(t,x) for t,x,_ in r]); rh=pr([cd(t,x) for t,_,x in r])
            T+=f'      have h : {lhs} = {rh} := by omega\n'
            if n>1: T+='      simp only [Nat.pair_eq_pair] at h\n'
            for i,(t,x,y) in enumerate(r):
                pj='h' if n==1 else 'h'+'.2'*i+('.1' if i<n-1 else '')
                f=f'{fams[t][0]}_inj {x} {y} ({pj})' if t in fams else (f'dirs_inj _ _ ({pj})' if t=='List Dir' else f'encode_injective ({pj})')
                T+=f'      have e{i+st} := {f}\n'
            T+='      '+' '.join(f'subst e{i};' for i in range(len(a)))+' rfl\n'
        if len(cs)>1: T+=f'    | _ =>\n      simp only [{sh}Code] at h\n      try have o1 := opN_lt x0\n      first\n      | omega\n      | (rename_i o _ _ _; have o2 := opN_lt o; omega)\n      | (rename_i o _ _ _ _; have o3 := opN_lt o; omega)\n'
    T+=f'termination_by structural x\n'
T+='end\n'
T+='theorem tree_all (n : ℕ) : '+' ∧ '.join(f'(∃ x, {sh}Code x = n)' for sh,_ in fams.values())+''' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine ⟨?_,?_,?_⟩
'''
def dec(a,t,ind,c,ty,sh,o=''):
    L=[];cur=t
    pos={'Tr':'.1','Sp':'.2.1','Wd':'.2.2'}
    for q in range(len(a)-1):
        L.append(f'obtain ⟨a{q},r{q},rr{q},la{q},lr{q}⟩ := ups {cur}'); cur=f'r{q}'
    v=[f'a{q}' for q in range(len(a)-1)]+[cur]
    for i,(t_,w) in enumerate(zip(a,v)):
        L.append(f'obtain ⟨x{i},h{i}⟩ := '+(f'(ih {w} (by omega)){pos[t_]}' if t_ in fams else f'dirs_surj {w}' if t_=='List Dir' else f'Full.surj (α:={t_}) {w}'))
    L.append(f'exact ⟨.{c} {o}{" ".join(f"x{i}" for i in range(len(a)))},by simp only [{sh}Code,{",".join(f"h{i}" for i in range(len(a)))}'+''.join(f',rr{q}' for q in range(len(a)-1))+(',ho' if o else '')+']; try omega⟩')
    return ('\n'+ind).join(L)+'\n'
# Tr
T+='    · obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 9*t+j ∧ j < 9 := ⟨n/9,n%9,by omega,by omega⟩\n'
for i,(c,a) in enumerate(fams['Tr'][1][:3]):
    T+=f'      by_cases p{i} : j = {i}\n      · '+dec(a,'t','        ',c,'Tr','tr')
T+='      by_cases p3 : j < 6\n      · obtain ⟨o,ho⟩ := opN_surj (n:=j-3) (by omega)\n        '+dec(fams['Tr'][1][3][1][1:],'t','        ','row','Tr','tr','o ')
T+='      · obtain ⟨o,ho⟩ := opN_surj (n:=j-6) (by omega)\n        '+dec(fams['Tr'][1][4][1][1:],'t','        ','big','Tr','tr','o ')
T+='    · by_cases p : n = 0\n      · exact ⟨.eps,by simp only [spCode]; omega⟩\n      · obtain ⟨t,ht⟩ : ∃ t, n = t+1 := ⟨n-1,by omega⟩\n        '+dec(['ℕ','Tr','Tr'],'t','        ','ins','Sp','sp')
T+='    · by_cases n0 : n = 0\n      · exact ⟨.one .eps,by simp only [wdCode,spCode]; omega⟩\n      obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 11*t+j ∧ j < 11 := ⟨n/11,n%11,by omega,by omega⟩\n'
for i,(c,a) in enumerate(fams['Wd'][1]):
    if i<10: T+=f'      by_cases p{i} : j = {i}\n      · '+dec(a,'t','        ',c,'Wd','wd')
    else: T+='      '+dec(a,'t','      ',c,'Wd','wd')
pos={'tr':'.1','sp':'.2.1','wd':'.2.2'}
for ty,(sh,cs) in fams.items():
    b=f'⟨fun x y h => {sh}_inj x y h,fun n => (tree_all n){pos[sh]}⟩'
    T+=f'noncomputable instance : Primcodable {ty} := ofCode {sh}Code {b}\ninstance : Full {ty} := ofCode_full {b}\n'
for ty,(sh,cs) in fams.items():
    alts=[]
    for i,(c,a) in enumerate(cs):
        ps=[f'({q})' for q in projs('p',len(a))]
        alts.append(f'| {inj(i,len(cs),"p" if a else "_")} => {rhs(ty,c,a,ps,True)}')
    t=gen(ty,sh,cs,kind='match v with '+' '.join(alts))
    i=t.index(f'theorem {sh}_mk_comp'); j=t.index('<;> rfl',i)
    t=t[:j]+f'<;> (show {sh}Code _ = _; simp only [{sh}Mk,{sh}Code]; try rfl)'+t[j+7:]
    T+=('set_option synthInstance.maxSize 2000\nset_option synthInstance.maxHeartbeats 200000\n' if ty=='Wd' else '')+t
T+='''
/-! ### `Mixed`: the children as a list -/
noncomputable def mxCode : Mixed → ℕ
  | .seed => 0
  | .raise t => 2*mxCode t+1
  | .move p q d kids w => 2*Nat.pair (mxCode p) (Nat.pair (mxCode q) (Nat.pair (encode (List.ofFn fun i : Fin d => mxCode (kids i))) (encode (α:=List ℕ) w)))+2
theorem mx_inj : Function.Injective mxCode := by
  intro x
  induction x with
  | seed => intro y h; cases y <;> simp only [mxCode] at h <;> first | rfl | omega
  | raise t ih =>
    intro y h
    cases y with
    | raise u => simp only [mxCode] at h; rw [ih (a₂:=u) (by omega)]
    | _ => simp only [mxCode] at h; omega
  | move p q d kids w ihp ihq ihk =>
    intro y h
    cases y with
    | move p2 q2 d2 kids2 w2 =>
      simp only [mxCode] at h
      have h : Nat.pair (mxCode p) (Nat.pair (mxCode q) (Nat.pair (encode (List.ofFn fun i : Fin d => mxCode (kids i))) (encode (α:=List ℕ) w))) = Nat.pair (mxCode p2) (Nat.pair (mxCode q2) (Nat.pair (encode (List.ofFn fun i : Fin d2 => mxCode (kids2 i))) (encode (α:=List ℕ) w2))) := by omega
      simp only [Nat.pair_eq_pair] at h
      obtain ⟨h1,h2,h3,h4⟩ := h
      have h3 := encode_injective h3
      have hd := congrArg List.length h3
      simp only [List.length_ofFn] at hd
      subst hd
      have h3 := List.ofFn_injective h3
      have hk : kids = kids2 := funext fun i => ihk i (congrFun h3 i)
      rw [ihp h1,ihq h2,hk,encode_injective (α:=List ℕ) h4]
    | _ => simp only [mxCode] at h; omega
theorem list_ex {α : Type} {c : α → ℕ} : ∀ {l : List ℕ}, (∀ n ∈ l, ∃ x, c x = n) → ∃ k : List α, k.map c = l
  | [],_ => ⟨[],rfl⟩
  | n::l,h => by
    obtain ⟨x,hx⟩ := h n (by simp)
    obtain ⟨k,hk⟩ := list_ex (l:=l) fun m h' => h m (by simp [h'])
    exact ⟨x::k,by simp [hx,hk]⟩
theorem mem_code : ∀ {l : List ℕ} {n}, n ∈ l → n < encode l
  | a::l,n,h => by
    have e : encode (a::l) = Nat.pair a (encode l)+1 := rfl
    have := Nat.left_le_pair a (encode l); have := Nat.right_le_pair a (encode l)
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := mem_code h; omega
theorem ofFn_get_map {α β : Type} (l : List α) (f : α → β) : (List.ofFn fun i : Fin l.length => f (l.get i)) = l.map f :=
  List.ext_getElem (by simp) (by simp)
theorem mx_surj : Function.Surjective mxCode := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases q0 : n = 0
    · exact ⟨.seed,q0.symm⟩
    obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 2*t+1+j ∧ j < 2 := ⟨(n-1)/2,(n-1)%2,by omega,by omega⟩
    by_cases p : j = 0
    · obtain ⟨x,h⟩ := ih t (by omega)
      exact ⟨.raise x,by simp only [mxCode,h]; omega⟩
    · obtain ⟨a,r,rfl,h1,h2⟩ := ups t
      obtain ⟨b,s,rfl,h3,h4⟩ := ups r
      obtain ⟨c,w,rfl,h5,h6⟩ := ups s
      obtain ⟨x,rfl⟩ := ih a (by omega)
      obtain ⟨y,rfl⟩ := ih b (by omega)
      obtain ⟨l,rfl⟩ := Full.surj (α:=List ℕ) c
      obtain ⟨v,rfl⟩ := Full.surj (α:=List ℕ) w
      obtain ⟨k,rfl⟩ := list_ex (c:=mxCode) (l:=l) fun n h => ih n (by have := mem_code h; omega)
      refine ⟨.move x y k.length k.get v,?_⟩
      have e : (List.ofFn fun i : Fin k.length => mxCode (k.get i)) = k.map mxCode := by
        exact ofFn_get_map _ _
      simp only [mxCode,e]; omega
noncomputable instance : Primcodable Mixed := ofCode mxCode ⟨mx_inj,mx_surj⟩
instance : Full Mixed := ofCode_full ⟨mx_inj,mx_surj⟩
theorem mx_list : ∀ l : List Mixed, encode (l.map mxCode) = encode l
  | [] => rfl
  | a::l => by
    show Nat.pair _ (encode (l.map mxCode))+1 = Nat.pair (encode a) (encode l)+1
    rw [mx_list l]; rfl
abbrev mxV : Type := Unit ⊕ Mixed ⊕ (Mixed × Mixed × List Mixed × List ℕ)
def mxMk : mxV → Mixed
  | .inl _ => .seed
  | .inr (.inl t) => .raise t
  | .inr (.inr (p,q,l,w)) => .move p q l.length l.get w
def mxView : Mixed → mxV
  | .seed => .inl ()
  | .raise t => .inr (.inl t)
  | .move p q _ kids w => .inr (.inr (p,q,List.ofFn kids,w))
theorem mx_mkview (t) : mxMk (mxView t) = t := by
  cases t with
  | move p q d kids w =>
    simp only [mxView,mxMk]
    congr 1
    · simp
    · apply Function.hfunext (by simp)
      intro a b h
      have : a.1 = b.1 := by
        have e : (List.ofFn kids).length = d := by simp
        exact (Fin.heq_ext_iff e).mp h
      apply heq_of_eq
      simp [List.get_eq_getElem,this]
  | _ => rfl
theorem mx_viewmk (v) : mxView (mxMk v) = v := by
  rcases v with _|_|⟨p,q,l,w⟩
  · rfl
  · rfl
  · simp only [mxView,mxMk,List.ofFn_get]
theorem mx_mk_comp : Computable mxMk := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : mxV => match v with | .inl _ => 0 | .inr (.inl t) => 2*encode t+1 | .inr (.inr p) => 2*Nat.pair (encode p.1) (Nat.pair (encode p.2.1) (Nat.pair (encode p.2.2.1) (encode p.2.2.2)))+2) ?_ fun v _ => ?_
  · rc
  · rcases v with _|_|⟨p,q,k,w⟩
    · rfl
    · rfl
    · show mxCode _ = _
      have e : (List.ofFn fun i : Fin k.length => mxCode (k.get i)) = k.map mxCode := by
        exact ofFn_get_map _ _
      simp only [mxMk,mxCode,e,mx_list]; rfl
theorem mx_view_comp : Computable mxView := inv_comp mx_mk_comp mx_viewmk mx_mkview
@[rcomp] theorem mx_raise : Computable fun p : Mixed => p.raise := mx_mk_comp.comp (by comp : Computable fun p : Mixed => (.inr (.inl p) : mxV))
theorem mx_move : Computable fun p : Mixed × Mixed × List Mixed × List ℕ => Mixed.move p.1 p.2.1 p.2.2.1.length p.2.2.1.get p.2.2.2 :=
  mx_mk_comp.comp (by comp : Computable fun p : Mixed × Mixed × List Mixed × List ℕ => (.inr (.inr p) : mxV))
/-- `move` with the children as a list. -/
def moveL (p q : Mixed) (l : List Mixed) (w : List ℕ) : Mixed := .move p q l.length l.get w
@[rcomp] theorem c_moveL : Computable fun p : Mixed × Mixed × List Mixed × List ℕ => moveL p.1 p.2.1 p.2.2.1 p.2.2.2 := mx_move
theorem moveL_eq (p q d kids w) : Mixed.move p q d kids w = moveL p q (List.ofFn kids) w := (mx_mkview (.move p q d kids w)).symm
def mx_d0 : Mixed → Option Unit
  | .seed => some ()
  | _ => none
def mx_d1 : Mixed → Option Mixed
  | .raise t => some t
  | _ => none
def mx_d2 : Mixed → Option (Mixed × Mixed × List Mixed × List ℕ)
  | .move p q _ kids w => some (p,q,List.ofFn kids,w)
  | _ => none
theorem mx_d0_comp : Computable mx_d0 := ((by comp : Computable fun v : mxV => v.casesOn (fun _ => some ()) fun _ => (none : Option Unit)).comp mx_view_comp).of_eq fun t => by cases t <;> rfl
theorem mx_d1_comp : Computable mx_d1 := ((by comp : Computable fun v : mxV => (v.casesOn (fun _ => none) fun v => v.casesOn some fun _ => none : Option Mixed)).comp mx_view_comp).of_eq fun t => by cases t <;> rfl
theorem mx_d2_comp : Computable mx_d2 := ((by comp : Computable fun v : mxV => (v.casesOn (fun _ => none) fun v => v.casesOn (fun _ => none) some : Option (Mixed × Mixed × List Mixed × List ℕ))).comp mx_view_comp).of_eq fun t => by cases t <;> rfl
theorem mx_d2_eq {t x} (e : mx_d2 t = some x) : t = moveL x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  cases t with
  | move p q d kids w => cases e; exact moveL_eq _ _ _ _ _
  | _ => cases e
@[rcomb] theorem RC.mxCases {t : γ → Mixed} {f0 : γ → σ} {f1 : γ → Mixed → σ} {f2 : γ → Mixed → Mixed → (d : ℕ) → (Fin d → Mixed) → List ℕ → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .seed) R f0) (h1 : RC F (fun p : γ × Mixed => I p.1 ∧ t p.1 = .raise p.2) (fun p => R p.1) fun p => f1 p.1 p.2)
    (h2 : RC F (fun p : γ × (Mixed × Mixed × List Mixed × List ℕ) => I p.1 ∧ t p.1 = moveL p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun p => R p.1)
      fun p => f2 p.1 p.2.1 p.2.2.1 p.2.2.2.1.length p.2.2.2.1.get p.2.2.2.2) :
    RC F I R fun c => Mixed.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) := by
  have q2 (c x) (e : mx_d2 (t c) = some x) : t c = moveL x.1 x.2.1 x.2.2.1 x.2.2.2 := mx_d2_eq e
  have q1 (c x) (e : mx_d1 (t c) = some x) : t c = .raise x := by revert e; cases t c <;> simp [mx_d1]
  have q0 (c x) (e : mx_d0 (t c) = some x) : t c = .seed := by revert e; cases t c <;> simp [mx_d0]
  refine RC.stepU (o:=fun c => mx_d0 (t c)) (h.app mx_d0_comp) (h0.mono fun c h => ⟨h.1,q0 _ _ h.2⟩) ?_ fun c _ e => by rw [q0 _ _ e]
  refine RC.step (o:=fun c => mx_d1 (t c)) (f:=f1) ((h.app mx_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,q1 _ _ h.2⟩) ?_ fun c x _ e => by rw [q1 _ _ e]
  refine RC.step (o:=fun c => mx_d2 (t c)) (f:=fun c p => f2 c p.1 p.2.1 p.2.2.1.length p.2.2.1.get p.2.2.2) ((h.app mx_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,q2 _ _ h.2⟩) ?_ fun c x _ e => by rw [q2 _ _ e]; rfl
  exact RC.absurd fun c h => by revert h; cases t c <;> simp [mx_d0,mx_d1,mx_d2]
'''
T+='''
/-! ### Sizes, for the measures of recursions -/
class Sz (α : Type) where
  tsz : α → ℕ
export Sz (tsz)
'''
def sizes(items,mutual=False):
    # items: (type, fn, ctors) ; ctor args: (name, type or None); recursion on types in the family
    fam={ty:fn for ty,fn,_ in items}
    o='mutual\n' if mutual else ''
    for ty,fn,cs in items:
        o+=f'def {fn} : {ty} → ℕ\n'
        for c,a in cs:
            v=[f'x{i}' for i in range(len(a))]
            r='+'.join([f'{fam[t]} {x}' for t,x in zip(a,v) if t in fam]+['1'])
            o+=f'  | .{c}{"".join(" "+x for x in v)} => {r}\n'
    if mutual: o+='end\n'
    for ty,fn,cs in items: o+=f'instance : Sz ({ty}) := ⟨{fn}⟩\n'
    for ty,fn,cs in items:
        for c,a in cs:
            v=[f'x{i}' for i in range(len(a))]
            r='+'.join([f'tsz {x}' for t,x in zip(a,v) if t in fam]+['1'])
            bs=''.join(f' ({x} : {t})' for t,x in zip(a,v))
            pf='rfl' if not mutual else f'by show {fn} _ = _; rw [{fn}] <;> rfl'
            o+=f'@[simp] theorem {fn}_{c.replace(".","_")}{bs} : tsz ({ty.split()[0]}.{c}{"".join(" "+x for x in v)} : {ty}) = {r} := {pf}\n'
    return o
T+=sizes([('ONote','onSz',[('zero',[]),('oadd',['ONote','ℕ+','ONote'])])])
T+=sizes([('Compose.Tm','tmSz',[('z',[]),('pw',['Compose.Tm','Compose.Tm']),('ep',['NONote','Compose.Tm'])])])
T+=sizes([('Compose.Te ℕ','teSz',[('z',[]),('pw',['Compose.Te ℕ','Compose.Te ℕ']),('ep',['ℕ','Compose.Te ℕ'])])])
T+=sizes([('PointerCover.Stack.Script','scrSz',[('nil',[]),('say',['ℕ']),('seq',['PointerCover.Stack.Script','PointerCover.Stack.Script']),('loop',['PointerCover.Stack.Script','PointerCover.Stack.Script'])])])
T+=sizes([('Calc.Src','srcSz',[('seed',[]),('mv',['Calc.Src','Calc.Src'])])])
T+=sizes([(ty,sh+'Sz',cs) for ty,(sh,cs) in fams.items()],True)
T+='''
mutual
def exSz : Expr → ℕ
  | .seed => 1
  | .move _ p q c => exSz p+exSz q+cnfSz c+1
def cnfSz : List (Option Expr × NONote) → ℕ
  | [] => 1
  | d::c => digSz d+cnfSz c+1
def digSz : Option Expr × NONote → ℕ
  | (o,_) => oexSz o+1
def oexSz : Option Expr → ℕ
  | none => 1
  | some e => exSz e+1
end
instance : Sz Expr := ⟨exSz⟩
instance : Sz (List (Option Expr × NONote)) := ⟨cnfSz⟩
instance : Sz (Option Expr) := ⟨oexSz⟩
instance : Sz (Option Expr × NONote) := ⟨digSz⟩
@[simp] theorem exSz_seed : tsz Expr.seed = 1 := by show exSz _ = _; rw [exSz]
@[simp] theorem exSz_move (s p q) (c : List (Option Expr × NONote)) : tsz (Expr.move s p q c) = tsz p+tsz q+tsz c+1 := by show exSz _ = _; rw [exSz] <;> rfl
@[simp] theorem cnfSz_nil : tsz ([] : List (Option Expr × NONote)) = 1 := by show cnfSz _ = _; rw [cnfSz]
@[simp] theorem cnfSz_cons (d) (c : List (Option Expr × NONote)) : tsz (d::c) = tsz d+tsz c+1 := by show cnfSz _ = _; rw [cnfSz] <;> rfl
@[simp] theorem digSz_mk (o : Option Expr) (f : NONote) : tsz (o,f) = tsz o+1 := by show digSz _ = _; rw [digSz] <;> rfl
@[simp] theorem digSz_eta (d : Option Expr × NONote) : tsz d = tsz d.1+1 := digSz_mk d.1 d.2
@[simp] theorem oexSz_none : tsz (none : Option Expr) = 1 := by show oexSz _ = _; rw [oexSz]
@[simp] theorem oexSz_some (e : Expr) : tsz (some e) = tsz e+1 := by show oexSz _ = _; rw [oexSz] <;> rfl
def mxSz : Mixed → ℕ
  | .seed => 1
  | .raise t => mxSz t+1
  | .move p q d kids _ => mxSz p+mxSz q+(List.ofFn fun i : Fin d => mxSz (kids i)).sum+1
instance : Sz Mixed := ⟨mxSz⟩
@[simp] theorem mxSz_seed : tsz Mixed.seed = 1 := rfl
@[simp] theorem mxSz_raise (t : Mixed) : tsz t.raise = tsz t+1 := rfl
@[simp] theorem mxSz_moveL (p q l w) : tsz (moveL p q l w) = tsz p+tsz q+(l.map tsz).sum+1 := by
  show mxSz p+mxSz q+(List.ofFn fun i : Fin l.length => mxSz (l.get i)).sum+1 = _
  rw [ofFn_get_map]; rfl
theorem mxSz_mem : ∀ {l : List Mixed} {k}, k ∈ l → tsz k ≤ (l.map tsz).sum
  | a::l,k,h => by
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · have := mxSz_mem h; simp only [List.map_cons,List.sum_cons]; omega
instance : Sz Desc := ⟨fun d => match d with | .low _ => 1 | .idx c => tsz c+1⟩
@[simp] theorem descSz_low (f) : tsz (Desc.low f) = 1 := rfl
@[simp] theorem descSz_idx (c : List (Option Expr × NONote)) : tsz (Desc.idx c) = tsz c+1 := rfl
'''
T+='end LogicUnity.CrossRepo.RoadCrossRoot.Comp\n'
open(L+'RoadCrossRootMainCompTree.lean','w').write(T)

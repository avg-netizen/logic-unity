NEST={'Expr':'motive_1','Tr':'motive_1','Sp':'motive_2','Wd':'motive_3'}
# generates, for a data type, the layer V, the maps mk and view, their computability and the case rule
def esc(n): return n
def prod(ts): return ' × '.join(('('+t+')' if ' ' in t else t) for t in ts) if ts else 'Unit'
def sumt(vs): return ' ⊕ '.join('('+v+')' if ('×' in v) else v for v in vs)
def inj(i,k,x):
    if k==1: return x
    if i==k-1: s=x
    else: s='.inl '+x if not x.startswith('.') else '.inl ('+x+')'
    for _ in range(i if i<k-1 else i): s='.inr ('+s+')'
    return s
def tup(vs): return '('+','.join(vs)+')' if len(vs)>1 else (vs[0] if vs else '()')
def projs(p,n):
    if n==0: return []
    if n==1: return [p]
    return [p+'.1']+projs(p+'.2',n-1) if n>2 else [p+'.1',p+'.2']
def gen(T,short,ctors,kind='equiv',params='',pvars='',univ=''):
    """ctors: list of (name, [argument types]); kind 'equiv' (not recursive) or 'code' (instance exists already, with `short_code_comp`)"""
    k=len(ctors); o=[]
    V=sumt([prod(a) for _,a in ctors])
    P=params
    o.append(f'/-! ### `{T}` -/')
    o.append(f'abbrev {short}V {P}: Type := {V}'.replace('  ',' '))
    TV=f'{short}V' + (' '+pvars if pvars else '')
    def names(i): return [f'x{j}' for j in range(len(ctors[i][1]))]
    o.append(f'def {short}Mk {P}: {TV} → {T}')
    for i,(c,a) in enumerate(ctors): o.append(f'  | {inj(i,k,tup(names(i)))} => .{c} {" ".join(names(i))}'.rstrip())
    o.append(f'def {short}View {P}: {T} → {TV}')
    for i,(c,a) in enumerate(ctors): o.append(f'  | .{c} {" ".join(names(i))} => {inj(i,k,tup(names(i)))}'.replace(' =>',' =>'))
    o.append(f'theorem {short}_mkview {P}(t : {T}) : {short}Mk ({short}View t) = t := by cases t <;> rfl')
    o.append(f'theorem {short}_viewmk {P}(v : {TV}) : {short}View ({short}Mk v) = v := by')
    o.append(f'  rcases v with {" | ".join("⟨"+",".join(["_"]*max(1,len(a)))+"⟩" if len(a)!=1 else "_" for _,a in ctors)} <;> rfl')
    if kind=='equiv':
        o.append(f'def {short}Equiv {P}: {T} ≃ {TV} := ⟨{short}View,{short}Mk,{short}_mkview,{short}_viewmk⟩')
        o.append(f'noncomputable instance {P}: Primcodable ({T}) := Primcodable.ofEquiv _ {short}Equiv'.replace(f'({T})',f'({T})'))
        o.append(f'theorem {short}_view_comp {P}: Computable ({short}View : {T} → {TV}) := (Primrec.of_equiv (e:={short}Equiv)).to_comp')
        o.append(f'theorem {short}_mk_comp {P}: Computable ({short}Mk : {TV} → {T}) := (Primrec.of_equiv_symm (e:={short}Equiv)).to_comp')
    else:
        o.append(f'theorem {short}_mk_comp {P}: Computable ({short}Mk : {TV} → {T}) := by')
        o.append(f'  refine Computable.encode_iff.mp (RC.plain ?_)')
        o.append(f'  refine RC.congr (e\':=fun v : {TV} => {kind}) ?_ fun v _ => ?_')
        o.append(f'  · rc')
        o.append(f'  · rcases v with {" | ".join("⟨"+",".join(["_"]*max(1,len(a)))+"⟩" if len(a)!=1 else "_" for _,a in ctors)} <;> rfl')
        o.append(f'theorem {short}_view_comp {P}: Computable ({short}View : {T} → {TV}) := inv_comp {short}_mk_comp {short}_viewmk {short}_mkview')
    for i,(c,a) in enumerate(ctors):
        if not a: continue
        n=len(a); ps=projs('p',n)
        o.append(f'@[rcomp] theorem {short}_{c} {P}: Computable fun p : {prod(a)} => ({T}.{c} {" ".join(ps)} : {T}) := by'.replace(f'({T}.{c}',f'(.{c}'))
        o.append(f'  have h : Computable fun p : {prod(a)} => ({inj(i,k,"p")} : {TV}) := by comp')
        o.append(f'  exact {short}_mk_comp.comp h')
    # destructors and the case rule
    lean=[]
    for i,(c,a) in enumerate(ctors):
        n=len(a); us=names(i)
        pat=f'.{c} {" ".join(us)}'.rstrip()
        lean.append(f'def {short}_d{i} {P}: {T} → Option ({prod(a)})\n  | {pat} => some {tup(us)}'+('\n  | _ => none' if k>1 else ''))
        w=inj(i,k,'x')
        lean.append(f'theorem {short}_d{i}_comp {P}: Computable ({short}_d{i} : {T} → Option ({prod(a)})) := by')
        lean.append(f'  have h : Computable fun v : {TV} => (match v with | {w} => some x'+(' | _ => none' if k>1 else '')+f' : Option ({prod(a)})) := by comp')
        lean.append(f'  exact (h.comp {short}_view_comp).of_eq fun t => by cases t <;> rfl')
    sig=[]
    for i,(c,a) in enumerate(ctors):
        ty=' → '.join(['γ']+[('('+x+')' if ' ' in x else x) for x in a]+['σ'])
        sig.append(f'{{f{i} : {ty}}}')
    hy=[]
    for i,(c,a) in enumerate(ctors):
        n=len(a)
        if n==0: hy.append(f'(h{i} : RC F (fun c => I c ∧ t c = .{c}) R f{i})')
        else:
            ps=projs('p.2',n)
            hy.append(f'(h{i} : RC F (fun p : γ × ({prod(a)}) => I p.1 ∧ t p.1 = .{c} {" ".join(ps)}) (fun p => R p.1) fun p => f{i} p.1 {" ".join(ps)})')
    alts=' '.join(f'(f{i} c)' for i in range(k))
    lean.append(f'@[rcomb] theorem RC.{short}Cases {P}{{t : γ → {T}}} {" ".join(sig)} (h : RC F I R t)\n    '+'\n    '.join(hy)+' :')
    lean.append(f'    RC F I R fun c => {T.split()[0]}.casesOn (' + NEST.get(T,'motive') + f':=fun _ => σ) (t c) {alts} := by')
    for i,(c,a) in enumerate(ctors):
        n=len(a)
        if n==0:
            lean.append(f'  refine RC.stepU (o:=fun c => {short}_d{i} (t c)) ((h.app {short}_d{i}_comp).mono fun c h => h{".1"*i}) (h{i}.mono fun c h => ⟨h.1{".1"*i},by have := h.2; revert this; cases t c <;> simp [{short}_d{i}]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [{short}_d{i}])')
        else:
            ps=projs('p',n)
            lean.append(f'  refine RC.step (o:=fun c => {short}_d{i} (t c)) (f:=fun c p => f{i} c {" ".join(ps)}) ((h.app {short}_d{i}_comp).mono fun c h => h{".1"*i}) (h{i}.mono fun p h => ⟨h.1{".1"*i},by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [{short}_d{i}] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [{short}_d{i}] <;> rintro rfl <;> rfl)')
    lean.append(f'  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp ['+','.join(f'{short}_d{i}' for i in range(k))+']')
    return '\n'.join(o+lean)+'\n'

import re
def dup(s):
    out=[]; L=s.split("\n"); i=0
    while i<len(L):
        l=L[i]
        if l.startswith("  | .cat _ _, .c::_") or l.startswith("  | .cap _ _, .r::_"):
            blk=[l]; i+=1
            while i<len(L) and L[i].startswith("    "): blk.append(L[i]); i+=1
            out+=blk
            b2=list(blk); b2[0]=b2[0].replace(".c::_",".s::_",1) if ".cat" in l[:9] else b2[0].replace(".r::_",".s::_",1)
            out+=b2
        else: out.append(l); i+=1
    return "\n".join(out)
def load(f): return open(f+'.rep').read()
class E:
    def __init__(s,f): s.f=f; s.t=dup(load(f)) if f.startswith('Tree') else load(f)
    def rep(s,a,b,c=1):
        assert s.t.count(a)==c,(s.f,s.t.count(a),a[:110]); s.t=s.t.replace(a,b)
    def before(s,a,b): s.rep(a,b+a)
    def after(s,a,b): s.rep(a,a+b)
    def done(s): open(s.f+'.lean','w').write(s.t)
NEG=["one _","put _ _","sm _ _ _","inn _ _","ptr _ _ _","ovr _ _ _ _","nst _ _ _ _","hi _ _ _"]
e=E('TreeSyn')
e.rep("import RepLaw\n","import SameLaw\n")
e.rep("  | l | r | c\n","  | l | r | c | s\n")
e.rep("second word, or under a closing row. -/","second word, or under a closing row; last `s`: the\ncut of an earlier marked word. -/")
e.before("/-- The number of pieces after the first, along the right side. -/","""/-- For a cut inside a closed word: the number of enclosing starts, less one, and the number of rows
to the cut that the word already has. -/
def Wd.dS : Wd → List Dir → Option (ℕ × ℕ)
  | .cat a _, .l::p => a.dS p
  | .cap _ a, .c::p => match a.dep p true with
    | some m => some (m,0)
    | none => a.dS p
  | .mk _ w p v, [.s] => (w.dS p).map fun t => (t.1,t.2+v+1)
  | _, _ => none

""")
e.rep("  | .mk _ w p v => if (w.depT p).isSome = true then","  | .mk _ w p v => if (w.dS p).isSome = true then")
e.after("  | .cap _ a, .c::p, j => a.mkpos p j\n","  | .mk _ w p _, .s::_, j => w.mkpos p j\n")
e.rep("theorem Wd.mk_den {s : Sp} {w : Wd} {p : List Dir} {v m : ℕ} (h : w.depT p = some m)","theorem Wd.mk_den {s : Sp} {w : Wd} {p : List Dir} {v : ℕ} {m : ℕ × ℕ} (h : w.dS p = some m)")
e.rep("  by_cases h : (w.depT p).isSome = true","  by_cases h : (w.dS p).isSome = true")
e.before("/-- `dep` with the start of the word old, new or not enclosed (`none`). -/","""theorem Wd.dS_dep : ∀ (e : Wd) (p : List Dir) {t : ℕ × ℕ} {m : ℕ}, e.dS p = some t →
    e.dep p true = some m → t = (m,0)
  | .cat a b, .l::p, t, m, h, h' => by
    rw [Wd.dS] at h; rw [Wd.dep] at h'; exact a.dS_dep p h h'
  | .cap s a, .c::p, t, m, h, h' => by
    rw [Wd.dep] at h'
    obtain ⟨d,hd,e⟩ := Option.map_eq_some_iff.mp h'
    rw [if_pos rfl] at e
    subst e
    rw [Wd.dS,hd] at h
    exact (Option.some.inj h).symm
  | .mk _ _ _ _, _, _, _, _, h' => by simp [Wd.dep] at h'
  | .cat _ _, [], _, _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, .r::_, _, _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, .c::_, _, _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, .s::_, _, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, [], _, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, .l::_, _, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, .r::_, _, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, .s::_, _, _, h, _ => by simp [Wd.dS] at h
"""+"".join("  | .%s, _, _, _, h, _ => by simp [Wd.dS] at h\n"%q for q in NEG)+"""
/-- Under a closing row the cut is new to the class or has rows already. -/
theorem Wd.dS_cap {s : Sp} {a : Wd} {p : List Dir} {t : ℕ × ℕ} : (Wd.cap s a).dS (.c::p) = some t ↔
    (a.dep p true = some t.1 ∧ t.2 = 0) ∨ a.dS p = some t := by
  rw [Wd.dS]
  cases h : a.dep p true with
  | none => simp
  | some m =>
    constructor
    · intro q; obtain rfl := Option.some.inj q; exact .inl ⟨rfl,rfl⟩
    · rintro (⟨q,z⟩|q)
      · obtain rfl := Option.some.inj q; rw [← z]
      · rw [a.dS_dep p q h]

""")
e.rep("  | .mk s w p v, D, k => (w.depT p).bind fun m => ","  | .mk s w p v, D, k => (w.dS p).bind fun m => ")
e.rep("absorbS D k k' (cnfMulPow c (rpN m v))","absorbS D k k' (cnfMulPow c (rpN m.1 (m.2+v)))")
e.rep("""    obtain ⟨L',b,de,pe,cl,rg⟩ := Wd.markT w p hn hc
    obtain ⟨f,mS,mV,le⟩ := Moves.cuts n v L' b cl
    rw [← (funext de : w.den = _)] at mS
    have mV := Eq.mp (congrArg (fun f => Moves f _) (funext fun j => by
      rw [Wd.mk_den hn,de,pe] : _ = (Wd.mk s w p v).den)) mV
""","""    obtain ⟨L',b,l,de,pe,cl,lt,zl,rg⟩ := Wd.markS w p hn hc
    obtain ⟨f,mS,mV,le⟩ := Moves.same n.1 L' b cl l lt v de
    have mV := Eq.mp (congrArg (fun f => Moves f _) (funext fun j => by
      rw [Wd.mk_den hn,pe,z] : _ = (Wd.mk s w p v).den)) mV
    rw [zl] at mV
""",3)
e.t=e.t.replace("(funext fun j => by\n      rw [Wd.mk_den hn,pe,z] :","(funext fun j => by\n      rw [Wd.mk_den hn,pe] :")
e.t=e.t.replace("rpN n v)","rpN n.1 (n.2+v))").replace("rpN_ne n v","rpN_ne n.1 (n.2+v)")
i=e.t.index("/-- The pieces of a described word act, and together reach every part and letter. -/\n")
e.t=e.t[:i]+"""/-- A word with a cut inside a closed word and earlier rows to it, as levels and posts. -/
theorem Wd.markS : ∀ (e : Wd) (p : List Dir) {n : ℕ × ℕ} {D : Desc} {k : SKey} {c : Cnf},
    e.dS p = some n → e.inc D k = some c → ∃ (L : ℕ → Lvl) (b : Mw) (l : List Post),
      (∀ j, e.den j = fr (n.1+1) L b.1.1 j ++ poR (opens n.1 L j) l (j+(fr (n.1+1) L b.1.1 j).length)) ∧
      (∀ j, e.mkpos p j = ct (n.1+1) L j) ∧ (∀ i, i < n.1+1 → none ∈ (L i).2) ∧
      (∀ t, .inl t ∈ l → t ≤ n.1+1) ∧ zp l = n.2 ∧
      ∀ ⦃X : Pat⦄ ⦃ρ : O⦄, Block X ρ → e.has X = true → ∀ r, (ω:O)^r = r →
        ∃ c : Mw, (InL (n.1+1) L b c ∨ .inr c ∈ l) ∧ ρ ≤ c.1.2 r
  | .cat x y, .l::p, n, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.dS] at hd
    obtain ⟨L,b,l,de,pe,cl,lt,z,rg⟩ := Wd.markS x p hd hu
    obtain ⟨g,mg,rg'⟩ := Wd.moves y hv
    refine ⟨L,b,l ++ [.inr ⟨(y.den,g),mg⟩],fun j => ?_,fun j => by rw [Wd.mkpos,pe],cl,fun t m => ?_,by
      rw [zp_append,z]; rfl,fun X ρ hX hs r er => ?_⟩
    · rw [Wd.den,two,de,poR_append,poR,poR]
      simp only [List.length_append,List.append_assoc,Nat.add_assoc,List.append_nil]
    · rcases List.mem_append.mp m with m|m
      · exact lt t m
      · cases List.mem_singleton.mp m
    · rcases Bool.or_eq_true_iff.mp hs with hs|hs
      · obtain ⟨c,m,q⟩ := rg hX hs r er
        exact ⟨c,m.imp id fun m => List.mem_append_left _ m,q⟩
      · exact ⟨_,.inr (List.mem_append_right _ (List.mem_singleton_self _)),rg' hX hs r er⟩
  | .cap s a, .c::p, n, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    rcases Wd.dS_cap.mp hd with ⟨hd,z⟩|hd
    · obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Wd.mark a p true hd hc
      cases W with
      | none => exact absurd rfl (wo rfl)
      | some A =>
      refine ⟨consL (A,Is ++ [none]) L,b,[],fun j => ?_,fun j => by rw [Wd.mkpos,pe]; rfl,fun i l => ?_,
        fun _ m => absurd m List.not_mem_nil,z.symm,fun X ρ hX hs r er => ?_⟩
      · have q := de j j (fun _ => rfl)
        have t := lvl_cap (s:=s) (s0:=j) q
        rw [poR,List.append_nil]
        simpa only [wr0,List.nil_append,itR,List.append_nil,List.length_nil,Nat.add_zero] using t
      · cases i with
        | zero => exact List.mem_append_right _ (List.mem_singleton_self _)
        | succ i => exact cl i (Nat.lt_of_succ_lt_succ l)
      · obtain ⟨c,m,l⟩ := rg hX hs r er
        exact ⟨c,.inl (inL_cons m),l⟩
    · obtain ⟨L,b,l,de,pe,cl,lt,z,rg⟩ := Wd.markS a p hd hc
      refine ⟨L,b,l ++ [.inl (n.1+1)],fun j => ?_,fun j => by rw [Wd.mkpos,pe],cl,fun t m => ?_,by
        rw [zp_append,z]; rfl,fun X ρ hX hs r er => ?_⟩
      · rw [Wd.den,capStep,de,poR_append,poR,poR,opens_last]
        simp only [List.length_append,List.append_assoc,Nat.add_assoc]
      · rcases List.mem_append.mp m with m|m
        · exact lt t m
        · exact (Sum.inl.inj (List.mem_singleton.mp m)).le
      · obtain ⟨c,m,q⟩ := rg hX hs r er
        exact ⟨c,m.imp id fun m => List.mem_append_left _ m,q⟩
  | .mk s w p v, [.s], n, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨n',hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.dS,hn] at hd
    obtain rfl := Option.some.inj hd
    obtain ⟨L,b,l,de,pe,cl,lt,z,rg⟩ := Wd.markS w p hn hc
    refine ⟨L,b,l ++ List.replicate (v+1) (.inl 0),fun j => ?_,fun j => by rw [Wd.mkpos,pe],cl,
      fun t m => ?_,by rw [zp_append,z,zp_rows]; rfl,fun X ρ hX hs r er => ?_⟩
    · rw [Wd.mk_den hn,pe,de,poR_append]
      conv_rhs => rw [opens,poR_rows]
      simp only [opens,List.length_append,List.append_assoc,Nat.add_assoc]
    · rcases List.mem_append.mp m with m|m
      · exact lt t m
      · obtain rfl := Sum.inl.inj (List.eq_of_mem_replicate m); exact Nat.zero_le _
    · obtain ⟨c,m,q⟩ := rg hX hs r er
      exact ⟨c,m.imp id fun m => List.mem_append_left _ m,q⟩
"""+"".join("  | .%s, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd\n"%q for q in NEG+["cat _ _@[]","cat _ _@.r::_","cat _ _@.c::_","cat _ _@.s::_","cap _ _@[]","cap _ _@.l::_","cap _ _@.r::_","cap _ _@.s::_","mk _ _ _ _@[]","mk _ _ _ _@.l::_","mk _ _ _ _@.r::_","mk _ _ _ _@.c::_","mk _ _ _ _@.s::_::_"])+e.t[i:]
e.t=re.sub(r"\.(\w+(?: _)+)@([^,]+), _, _, _, _, _, hd",r".\1, \2, _, _, _, _, hd",e.t)
e.done()

e=E('TreeRead')
e.rep("  | .mk _ _ _ _, _, j => by simp [Wd.mkpos]\n","  | .mk _ w p _, .s::_, j => by rw [Wd.mkpos]; exact w.mkpos_ge p j\n"+"".join("  | .mk _ _ _ _, %s, j => by simp [Wd.mkpos]\n"%q for q in ["[]",".l::_",".r::_",".c::_"]))
e.before("/-- A closed row, with or without an interior pointer; `rec` reads the word inside. -/","""/-- Read a word with a cut at the slot `a`, of depth `d` and with `z` rows to it already. -/
def rdT (rec : Option Pat → SKey → ℕ → Pat → Option Cnf) (cs : List SCand) (D : Desc) :
    ℕ → ℕ → ℕ → Option Pat → SKey → ℕ → Pat → ℕ → Option Cnf
  | 0, _, _, _, _, _, _, _ => none
  | f+1, d, z, h, k, j, S, a =>
    ((List.range S.length).findSome? fun m => (splits h).findSome? fun u =>
      (rdT rec cs D f d z u.1 k j (S.take m) a).bind fun x =>
        (rec u.2 k (j+m) (S.drop m)).map fun y => cnfAdd x y).orElse fun _ =>
    (if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then
      cs.findSome? fun x => ((if z = 0 then rdA rec cs D (f+1) d (some true) h x.key j S.dropLast a
        else none).orElse fun _ => rdT rec cs D f d z h x.key j S.dropLast a).bind fun c =>
        if c.isEmpty = true then none else absorbS D k x.key (cnfMulPow c nOne)
      else none).orElse fun _ =>
    (List.range S.length).findSome? fun q =>
      if S = S.take q ++ rowsTo a (j+q) (S.length-q-1+1) ∧ S.length-q-1+1 ≤ z then
        cs.findSome? fun x => (rdT rec cs D f d (z-(S.length-q-1+1)) h x.key j (S.take q) a).bind fun c =>
          if c.isEmpty = true then none else
            absorbS D k x.key (cnfMulPow c (rpN d (z-(S.length-q-1+1)+(S.length-q-1))))
      else none

""")
e.rep("""      if S = V ++ rowsTo a (j+q) (v+1) then (List.range S.length).findSome? fun d =>
        (rdA (rec false) cs D (q+1) d none h x.key j V a).bind fun c => fin c (rpN d v)
      else none
""","""      if S = V ++ rowsTo a (j+q) (v+1) then (List.range S.length).findSome? fun d =>
        (List.range S.length).findSome? fun z =>
          (rdT (rec false) cs D (q+1) d z h x.key j V a).bind fun c => fin c (rpN d (z+v))
      else none
""")
e.before("theorem cut3 ","""theorem rdT_tree {rec : Option Pat → SKey → ℕ → Pat → Option Cnf} {cs : List SCand}
    (hc : ∀ x ∈ cs, StepOK n x) (hr : ∀ q k j S {c : Cnf}, rec q k j S = some c →
      ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧ wants q (fun X => e.has X) = true) :
    ∀ (f d z : ℕ) (q : Option Pat) (k : SKey) (j : ℕ) (S : Pat) (a : ℕ) {c : Cnf},
      rdT rec cs D f d z q k j S a = some c → ∃ (e : Wd) (p : List Dir), e.At n ∧ e.den j = S ∧
        e.inc D k = some c ∧ wants q (fun X => e.has X) = true ∧ e.dS p = some (d,z) ∧ e.mkpos p j = a
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | f+1, d, z, q, k, j, S, a, c, h => by
    rw [rdT] at h
    rcases orElse_split h with h|h
    · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,p,ax,dx,ix,wx,px,sx⟩ := rdT_tree hc hr f _ _ _ _ _ _ _ h1
      obtain ⟨y,ay,dy,iy,wy⟩ := hr _ _ _ _ h2
      exact ⟨.cat x y,.l::p,by rw [Wd.At]; exact ⟨ax,ay⟩,by
        rw [Wd.den,two,dx,take_len hm,dy,List.take_append_drop],by rw [Wd.inc,ix,iy]; rfl,
        by simp only [Wd.has]; exact wants_split hu wx wy,by rw [Wd.dS]; exact px,by
          rw [Wd.mkpos]; exact sx⟩
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next er =>
      obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s,as,es,ks,_⟩ := hc x hx
      have r : ∃ (w : Wd) (p : List Dir), w.At n ∧ w.den j = S.dropLast ∧ w.inc D x.key = some c1 ∧
          wants q (fun X => w.has X) = true ∧ (Wd.cap s w).dS (.c::p) = some (d,z) ∧ w.mkpos p j = a := by
        rcases orElse_split h1 with h1|h1
        · split at h1
          swap
          · cases h1
          next z0 =>
          obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := rdA_tree hc hr _ _ _ _ _ _ _ _ h1
          exact ⟨w,p,aw,dw,iw,ww,Wd.dS_cap.mpr (.inl ⟨pw,z0⟩),sw⟩
        · obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := rdT_tree hc hr f _ _ _ _ _ _ _ h1
          exact ⟨w,p,aw,dw,iw,ww,Wd.dS_cap.mpr (.inr pw),sw⟩
      obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := r
      exact ⟨.cap s w,.c::p,by rw [Wd.At]; exact ⟨as,aw⟩,by rw [Wd.den,capStep,dw]; exact er.symm,by
        rw [Wd.inc,ks,Option.bind_some,iw]; exact h,by simp only [Wd.has]; exact ww,pw,by
          rw [Wd.mkpos]; exact sw⟩
    · obtain ⟨y,hy,h⟩ := List.exists_of_findSome?_eq_some h
      split at h
      swap
      · cases h
      next er =>
      obtain ⟨er,zl⟩ := er
      obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s,as,es,ks,_⟩ := hc x hx
      obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := rdT_tree hc hr f _ _ _ _ _ _ _ h1
      refine ⟨.mk s w p (S.length-y-1),[.s],by rw [Wd.At]; exact ⟨as,aw⟩,by
        rw [Wd.mk_den pw,dw,sw,take_len hy]; exact er.symm,?_,by simp only [Wd.has]; exact ww,by
          rw [Wd.dS,pw]
          simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
          omega,by rw [Wd.mkpos]; exact sw⟩
      rw [Wd.inc,pw,Option.bind_some,ks,Option.bind_some,iw]
      exact h

""")
e.rep("""    obtain ⟨d,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := rdA_tree hc (fun q k j S {c} h => hr q k j S h) _ _ _ _ _ _ _ _ hw
    have pw : w.depT p = some d := pw
""","""    obtain ⟨d,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨z,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := rdT_tree hc (fun q k j S {c} h => hr q k j S h) _ _ _ _ _ _ _ _ hw
""")
neg2=NEG+["cat _ _@[]","cat _ _@.r::_","cat _ _@.c::_","cat _ _@.s::_","cap _ _@[]","cap _ _@.l::_","cap _ _@.r::_","cap _ _@.s::_","mk _ _ _ _@[]","mk _ _ _ _@.l::_","mk _ _ _ _@.r::_","mk _ _ _ _@.c::_","mk _ _ _ _@.s::_::_"]
def two(q): 
    a=q.split("@"); return "."+a[0]+", "+(a[1] if len(a)>1 else "_")
i=e.t.index("theorem shutT_complete ")
e.t=e.t[:i]+"""theorem Wd.dS_lt : ∀ (e : Wd) (p : List Dir) (j : ℕ) {t : ℕ × ℕ}, e.dS p = some t →
    t.1 < (e.den j).length ∧ t.2 < (e.den j).length
  | .cat a b, .l::p, j, t, h => by
    rw [Wd.dS] at h
    rw [Wd.den,two,List.length_append]
    have := a.dS_lt p j h
    omega
  | .cap s a, .c::p, j, t, h => by
    rw [Wd.den,capStep,List.length_append,List.length_singleton]
    rcases Wd.dS_cap.mp h with ⟨h,z⟩|h
    · have := a.dG_lt p (some true) j h
      omega
    · have := a.dS_lt p j h
      omega
  | .mk s w p v, [.s], j, t, h => by
    rw [Wd.dS] at h
    obtain ⟨t',h',rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.mk_den h',List.length_append,rowsTo_length]
    have := w.dS_lt p j h'
    dsimp only
    omega
"""+"".join("  | %s, _, _, h => by simp [Wd.dS] at h\n"%two(q) for q in neg2)+"""
theorem rdT_complete {cs : List SCand} (tg : TreesT n g) (hc : ∀ x ∈ cs, StepOK n x) (ok : D.Ok)
    (H : CompAt n g cs D K f) : ∀ (e : Wd) (p : List Dir) (F d z : ℕ) (q : Option Pat)
      (k : SKey) (L : ℕ → Pat) (j : ℕ) {c : Cnf}, KGoodS k → Jumps L (fnS k) → e.dS p = some (d,z) →
      AtT D.rank j → e.At n → e.In cs → wants q (fun X => e.has X) = true → e.inc D k = some c →
      (e.den j).length < f → (e.den j).length ≤ K → (e.den j).length < F →
      (rdT (wordT n g cs D f false) cs D F d z q k j (e.den j) (e.mkpos p j)).isSome = true
  | e, p, 0, d, z, q, k, L, j, c, _, _, _, _, _, _, _, _, _, _, lF => absurd lF (Nat.not_lt_zero _)
  | .cat x y, .l::p, F+1, d, z, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,_⟩ := Option.map_eq_some_iff.mp he
    rw [Wd.At] at a
    simp only [Wd.has] at wa
    obtain ⟨t,ht,w1,w2⟩ := splits_of wa
    have e1 : (Wd.cat x y).den j = x.den j ++ y.den (j+(x.den j).length) := by rw [Wd.den]; rfl
    rw [e1] at l lK lF ⊢
    rw [List.length_append] at l lK lF
    have px := x.pos j
    have py := y.pos (j+(x.den j).length)
    rw [Wd.dS] at hd
    have ih := rdT_complete tg hc ok H x p F d z t.1 k L j gk jl hd h a.1
      (fun z hz => mem z (List.mem_append_left _ hz)) w1 h1 (by omega) (by omega) (by omega)
    obtain ⟨c1,ih⟩ := Option.isSome_iff_exists.mp ih
    rw [rdT]
    refine isSome_orElse' (range_hit (m:=(x.den j).length) (by rw [List.length_append]; omega) ?_)
    rw [List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [Wd.mkpos,List.take_left,List.drop_left,ih,Option.bind_some,Option.isSome_map,
      H y false t.2 k L _ gk jl (h.next jl fun r a b => (x.spec ok gk jl a b h1).pass) a.2
        (fun z hz => mem z (List.mem_append_right _ hz)) (fun q => by cases q) w2 h2 (by omega) (by omega)]
    rfl
  | .cap s x, .c::p, F+1, d, z, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := x.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have e1 : (Wd.cap s x).den j = x.den j ++ [nodeRow j (j+(x.den j).length)] := by
      rw [Wd.den]; rfl
    rw [e1] at l lK lF ⊢
    rw [List.length_append,List.length_singleton] at l lK lF
    have hr : ∀ (q : Option Pat) (k : SKey) (j : ℕ) (S : Pat) {c : Cnf},
        wordT n g cs D f false q k j S = some c → ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧
          wants q (fun X => e.has X) = true := fun q k j S {c} h => by
      obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tg hc f _ _ _ _ _ h
      exact ⟨e,a,d,i,w⟩
    have r : ∃ c2, ((if z = 0 then rdA (wordT n g cs D f false) cs D (F+1) d (some true) q k' j (x.den j)
        (x.mkpos p j) else none).orElse fun _ => rdT (wordT n g cs D f false) cs D F d z q k' j (x.den j)
          (x.mkpos p j)) = some c2 := by
      refine Option.isSome_iff_exists.mp ?_
      rcases Wd.dS_cap.mp hd with ⟨hd,z0⟩|hd
      · have z0 : z = 0 := z0
        refine isSome_orElse' ?_
        rw [if_pos z0]
        exact rdA_complete tg hc ok H x p (some true) (F+1) d q k' _ j g' j' hd h a.2 mem wa hc'
          (by omega) (by omega) (by omega)
      · exact isSome_orElse (rdT_complete tg hc ok H x p F d z q k' _ j g' j' hd h a.2 mem wa hc'
          (by omega) (by omega) (by omega))
    obtain ⟨c2,h2⟩ := r
    have r2 : ∃ e2 : Wd, e2.den j = x.den j ∧ e2.inc D k' = some c2 := by
      rcases orElse_split h2 with h2|h2
      · split at h2
        swap
        · cases h2
        obtain ⟨e2,_,_,d2,i2,_⟩ := rdA_tree hc hr _ _ _ _ _ _ _ _ h2
        exact ⟨e2,d2,i2⟩
      · obtain ⟨e2,_,_,d2,i2,_⟩ := rdT_tree hc hr _ _ _ _ _ _ _ _ h2
        exact ⟨e2,d2,i2⟩
    obtain ⟨e2,d2,i2⟩ := r2
    obtain rfl := Wd.inc_unique ok g' j' h hc' i2 d2
    rw [rdT]
    refine isSome_orElse (isSome_orElse' ?_)
    rw [List.dropLast_concat,if_pos rfl,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [kt,Wd.mkpos,h2,Option.bind_some,if_neg ne,he]
    rfl
  | .mk s w p v, [.s], F+1, d, z, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨m,hm,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := w.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have e1 := Wd.mk_den (s:=s) (v:=v) hm j
    rw [e1] at l lK lF ⊢
    rw [List.length_append,rowsTo_length] at l lK lF
    have py := w.pos j
    rw [Wd.dS,hm] at hd
    have hd := Prod.mk.inj (Option.some.inj hd)
    obtain ⟨m1,m2⟩ := m
    obtain ⟨rfl,rfl⟩ := hd
    have ih := rdT_complete tg hc ok H w p F m1 m2 q k' _ j g' j' hm h a.2 mem wa hc'
      (by omega) (by omega) (by omega)
    obtain ⟨c2,h2⟩ := Option.isSome_iff_exists.mp ih
    obtain ⟨e2,_,_,d2,i2,_⟩ := rdT_tree hc (fun q k j S {c} h => by
      obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tg hc f _ _ _ _ _ h
      exact ⟨e,a,d,i,w⟩) _ _ _ _ _ _ _ _ h2
    obtain rfl := Wd.inc_unique ok g' j' h hc' i2 d2
    have ln : (w.den j ++ rowsTo (w.mkpos p j) (j+(w.den j).length) (v+1)).length-(w.den j).length-1 = v := by
      rw [List.length_append,rowsTo_length]; omega
    rw [rdT]
    refine isSome_orElse (isSome_orElse (range_hit (m:=(w.den j).length)
      (by rw [List.length_append,rowsTo_length]; omega) ?_))
    rw [ln,List.take_left,Wd.mkpos,if_pos ⟨rfl,by omega⟩,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [kt,show m2+v+1-(v+1) = m2 by omega,h2,Option.bind_some,if_neg ne]
    erw [he]
    rfl
"""+"".join("  | %s, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h\n"%two(q) for q in neg2)+"\n"+e.t[i:]
e.rep("""    have hd : w.dG p none = some m := hm
    have ih := rdA_complete tg hc ok H w p none ((w.den j).length+1) m q k' _ j g' j' hd h a.2 mem wa hc'
      (by omega) (by omega) (Nat.lt_succ_self _)
    obtain ⟨c2,h2⟩ := Option.isSome_iff_exists.mp ih
    obtain ⟨e2,_,_,d2,i2,_⟩ := rdA_tree hc""","""    obtain ⟨m,z⟩ := m
    have ih := rdT_complete tg hc ok H w p ((w.den j).length+1) m z q k' _ j g' j' hm h a.2 mem wa hc'
      (by omega) (by omega) (Nat.lt_succ_self _)
    obtain ⟨c2,h2⟩ := Option.isSome_iff_exists.mp ih
    obtain ⟨e2,_,_,d2,i2,_⟩ := rdT_tree hc""")
e.rep("""    refine range_hit (m:=m) (by
      have := Wd.dG_lt w p none j hd
      rw [List.length_append]; omega) ?_
    rw [kt]
""","""    have lt := Wd.dS_lt w p j hm
    refine range_hit (m:=m) (by rw [List.length_append]; dsimp only at lt; omega) ?_
    refine range_hit (m:=z) (by rw [List.length_append]; dsimp only at lt; omega) ?_
    rw [kt]
""")
e.done()

e=E('TreeFast')
e.rep("bind fun p => if (w.depT p).isSome then","bind fun p => if (w.dS p).isSome then")
e.after("  | .cap _ x, j => (findCut a x j).map (Dir.c :: ·)\n","  | .mk _ w p _, j => if w.mkpos p j = a then some [.s] else none\n")
e.before("/-- A row to a cut inside a closed word on the stack. -/","""/-- One more row to the cut of the marked word on top of the stack. -/
def markA (a : ℕ) : List (ℕ × Wd) → Option (List (ℕ × Wd))
  | (x,.mk s w p v)::st' => if x < a ∧ w.mkpos p x = a then some ((x,.mk s w p (v+1))::st') else none
  | _ => none

""")
e.rep("""  | (x,.mk s w p v)::st' => if w.mkpos p x = a ∧ st.length = st'.length+1 then
      some ((x,.mk s w p (v+1))::st') else none
  | [] => none
  | x::st' => (catT""","""  | [] => none
  | x::st' => (catT""")
e.rep("(if r = nodeRow a pos then markS a st else none)","(if r = nodeRow a pos then (markA a st).orElse fun _ => markS a st else none)")
e.done()

e=E('TreeAll')
e.rep("  | .mk _ w p v => (w.depT p).isSome = true ∧ w.Small D\n","  | .mk _ w p _ => (w.dS p).isSome = true ∧ w.Small D\n")
e.rep("  | .mk _ w p v => (w.depT p).isSome = true ∧ w.FineW\n","  | .mk _ w p _ => (w.dS p).isSome = true ∧ w.FineW\n")
old="""    obtain ⟨w',s2,k2,c2,t2,hd,hp⟩ := small_mark w p none hm h.2
    have hd : w'.depT p = some m := hd
"""
e.rep(old,"    obtain ⟨w',s2,k2,c2,t2,hd,hp⟩ := small_same w p hm h.2\n")
i=e.t.index("  | .mk s w p v, h => by\n    rw [Wd.Small] at h\n"); j=e.t.index("  | .hi s w N, h => by",i)
b=e.t[i:j].replace("rpN m v","rpN m.1 (m.2+v)").replace("rpN_ne m v","rpN_ne m.1 (m.2+v)")
e.t=e.t[:i]+b+e.t[j:]
body=b.split("\n",1)[1]
b2=body.replace("    refine ⟨.mk s2 w' p v,s2,k2,cnfMulPow c2 (rpN m.1 (m.2+v)),?_,fun X","    refine ⟨.mk s2 w' p v,s2,k2,cnfMulPow c2 (rpN m.1 (m.2+v)),⟨?_,fun X").replace("(small_pos (rpN_ne m.1 (m.2+v))) c2⟩⟩\n","(small_pos (rpN_ne m.1 (m.2+v))) c2⟩⟩,by\n        rw [Wd.dS,hd]; rw [Wd.dS,hm] at hq; exact hq,fun j => by rw [Wd.mkpos,Wd.mkpos,hp]⟩\n")
assert b2!=body
e.before("theorem small_mark : ","""theorem small_same : ∀ (e : Wd) (p : List Dir) {t : ℕ × ℕ}, e.dS p = some t → e.Small D →
    ∃ e' s k c, Top D e e' s k c ∧ e'.dS p = some t ∧ ∀ j, e'.mkpos p j = e.mkpos p j
  | .cat a b, .l::p, t, hm, h => by
    rw [Wd.Small] at h
    rw [Wd.dS] at hm
    obtain ⟨a',s,k,c,t,hd,hp⟩ := small_same a p hm h.1
    obtain ⟨b',s1,k1,c1,t1⟩ := small_top b h.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dS]; exact hd,fun j => by rw [Wd.mkpos,Wd.mkpos,hp]⟩
  | .cap s0 a, .c::p, u, hm, h => by
    rw [Wd.Small] at h
    have r : ∃ a' s k c, Top D a a' s k c ∧ (∀ s, (Wd.cap s a').dS (.c::p) = some u) ∧
        ∀ j, a'.mkpos p j = a.mkpos p j := by
      rcases Wd.dS_cap.mp hm with ⟨hm,z⟩|hm
      · obtain ⟨a',s,k,c,t,hd,hp⟩ := small_mark a p (some true) hm h
        exact ⟨a',s,k,c,t,fun _ => Wd.dS_cap.mpr (.inl ⟨hd,z⟩),hp⟩
      · obtain ⟨a',s,k,c,t,hd,hp⟩ := small_same a p hm h
        exact ⟨a',s,k,c,t,fun _ => Wd.dS_cap.mpr (.inr hd),hp⟩
    obtain ⟨a',s,k,c,t,hd,hp⟩ := r
    have g := (s.jumps t.key).1
    refine ⟨.cap s a',s,k,cnfMulPow c nOne,⟨by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,
      t.sum.mul _,fun k' g' lt => ?_,rfl,fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],
        opAmt_mul nOne_pos c⟩⟩,hd s,fun j => by rw [Wd.mkpos,Wd.mkpos,hp]⟩
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,absorbS_same g]
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,
        absorbS_low g' g t.small (t.sum.mul _).lead lt]
  | .mk s w p v, [.s], u, hq, h => by
"""+b2+"".join("  | %s, _, h, _ => by simp [Wd.dS] at h\n"%two(q) for q in neg2))
e.done()
e=E('AnyEx')
e.rep("(h : (w.depT p).isSome = true)","(h : (w.dS p).isSome = true)")
e.rep("{c : Cnf} {m v : ℕ}","{c : Cnf} {m : ℕ × ℕ} {v : ℕ}")
e.rep("(hm : w.depT p = some m)","(hm : w.dS p = some m)")
e.t=e.t.replace("rpN m v","rpN m.1 (m.2+v)")
e.done()
e=E('RepEx')
e.rep("rw [Wd.mk_den (m:=0) (by simp [Wd.depT,Wd.dep])]","rw [Wd.mk_den (m:=(0,0)) (by simp [Wd.dS,Wd.dep])]")
e.done()

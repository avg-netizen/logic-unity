s=open('WqoKruskal.lean').read()
s=s.replace("trans _ _ _ := GEmb.trans fun _ _ _ => le_trans","trans _ _ _ := GEmb.trans (R:=fun a b : ℕ => a ≤ b) fun _ _ _ => le_trans")
s=s.replace("GEmb.trans (fun _ _ _ => le_trans) h.2.2.1","GEmb.trans (R:=fun a b : ℕ => a ≤ b) (fun _ _ _ => le_trans) h.2.2.1")
s=s.replace("GEmb.refl (fun _ => le_rfl) _","GEmb.refl (R:=fun a b : ℕ => a ≤ b) (fun _ => le_rfl) _")
for q in ["basQ","smQ","cutQ"]:
    a=s.index("theorem %s_le"%q); 
    b=s.index("first | exact absurd t (by decide : ¬ ((_ : Fin 8) = _)) | skip",a)
    s=s[:b]+"first | (exfalso; revert t; simp [%s]; done) | skip"%q+s[b+len("first | exact absurd t (by decide : ¬ ((_ : Fin 8) = _)) | skip"):]
s=s.replace("by rintro (p|_|A) <;> decide","by\n    rintro (p|_|A)\n    exacts [(by decide : (0:Fin 8) < 3),(by decide : (2:Fin 8) < 3),(by decide : (1:Fin 8) < 3)]")
s=s.replace("3 ≤ (smQ a).1 := by cases a <;> decide","3 ≤ (smQ a).1 := by\n  cases a\n  exacts [(by decide : (3:Fin 8) ≤ 4),(by decide : (3:Fin 8) ≤ 3)]")
s=s.replace("3 ≤ (cutQ m v).1 := by cases m <;> decide","3 ≤ (cutQ m v).1 := by\n  cases m\n  exacts [(by decide : (3:Fin 8) ≤ 7),(by decide : (3:Fin 8) ≤ 6)]")
s=s.replace("(tr_no_leaf s (by decide))","(tr_no_leaf s (q:=natQ i) (by decide : (3:Fin 8) ≤ 5))")
i=s.index("theorem Tr.inW_of"); j=s.index("end\n",i)
def T(con,args,label,kids):
    # inW case
    out=f"  | .{con} {args}, s, h => by\n    rw [Tr.inW]\n    rw [encW] at h\n    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩\n"
    n=len(kids)
    if n==1: out+="    · obtain rfl := List.mem_singleton.mp m\n"
    else:
        out+="    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m\n      rcases m with "+"|".join(["rfl"]*n)+"\n"
    for k,x in kids:
        pre="      · " 
        if k=='W': out+=pre+f"simp [Tr.inW_of {x} h]\n"
        if k=='S': out+=pre+f"simp [Tr.inS_of {x} h]\n"
        if k=='T': out+=pre+f"simp [Tr.le_of {x} h]\n"
        if k=='L': out+=pre+f"exact absurd h (tr_no_leaf s ({x}))\n"
    out+="    · exact absurd e (tr_no_wd s (by decide))\n"
    return out
cases=[("one","t",4,[('S','t')]),("put","t X",5,[('S','t'),('T','X')]),("sm","t X n",6,[('S','t'),('L','smQ_tag _')]),
("cat","a b",7,[('W','a'),('W','b')]),("cap","_ a",8,[('W','a')]),("inn","_ a",9,[('W','a')]),("ptr","_ a b",10,[('W','a'),('W','b')]),
("ovr","_ a X n",11,[('W','a'),('L','smQ_tag _')]),("nst","_ a b d",12,[('W','a'),('W','b'),('W','d')]),
("hi","_ a N",13,[('L','(by decide : (3:Fin 8) ≤ 5)'),('W','a')]),("mk","_ a p v",14,[('L','cutQ_tag _ _'),('W','a')])]
new="theorem Tr.inW_of : ∀ (e : Wd) {s : Tr}, GR (encT s) (encW e) → s.inW e = true\n"+"".join(T(*c) for c in cases)
new+='''theorem Sp.le_of : ∀ (t : Sp) {s : Sp}, GR (encS s) (encS t) → s.le t = true
  | .eps, s, h => by
    cases s with
    | eps => rfl
    | ins i p q =>
      rw [encS,encS] at h
      rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
      · cases m
      · lab e
  | .ins i' p' q', s, h => by
    rw [Sp.le.eq_def]; dsimp only
    cases s with
    | eps => rfl
    | ins i p q =>
      rw [encS,encS] at h
      rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl
        · exact absurd h node_leaf
        · exact absurd h (no_tr (by decide) _)
        · exact absurd h (no_tr (by decide) _)
      · obtain ⟨_,rfl⟩ := GTree.node.inj e
        obtain ⟨h1,h2,h3⟩ := subl3 h
        have h1 : i ≤ i' := by cases h1 with | leaf h => exact h.2.2.2.1
        simp [h1,Tr.le_of p' h2,Tr.le_of q' h3]
theorem Wd.le_of : ∀ (e : Wd) {d : Wd}, GR (encW d) (encW e) → d.le e = true
'''
def dive(kids):
    n=len(kids); out=""
    if n==1: out+="    · obtain rfl := List.mem_singleton.mp m\n"
    else: out+="    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m\n      rcases m with "+"|".join(["rfl"]*n)+"\n"
    for k,x in kids:
        if k=='W': out+=f"      · simp [Wd.le_of {x}' h]\n"
        if k=='S': out+=f"      · exact absurd h (wd_no_sp d _)\n"
        if k=='T': out+=f"      · exact absurd h (wd_no_tr d _)\n"
        if k=='L': out+=f"      · exact absurd h (wd_no_leaf d _)\n"
    return out
def pr(a): return " ".join(x if x=="_" else x+"'" for x in a.split())
for con,args,l,kids in cases:
    a=args.replace(" d"," c") if con=="nst" else args
    ks=[(k,'c' if (con=="nst" and x=='d') else x) for k,x in kids]
    out=f"  | .{con} {pr(a)}, d, h => by\n    rw [Wd.le.eq_def]; dsimp only\n    rw [encW.eq_def (.{con} {pr(a.replace('_','t') if False else a)})] at h; dsimp only at h\n".replace("_ a'","t₀ a'")
    out+="    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩\n"+dive(ks).replace("Wd.le_of c'","Wd.le_of c'")
    out+="    · cases d with\n"
    out+=f"      | {con} {a} =>\n        rw [encW] at e\n        obtain ⟨_,rfl⟩ := GTree.node.inj e\n"
    names=["h1","h2","h3"][:len(ks)]
    if len(ks)==1: out+="        have h1 := subl1 h\n"
    else: out+=f"        obtain ⟨{','.join(names)}⟩ := subl{len(ks)} h\n"
    sims=[]
    for nm,(k,x) in zip(names,ks):
        if k=='W': sims.append(f"Wd.le_of {x}' {nm}")
        if k=='S': sims.append(f"Sp.le_of {x}' {nm}")
        if k=='T': sims.append(f"Tr.le_of {x}' {nm}")
        if k=='L':
            if con in("sm","ovr"): t="smLe (smTm n X) (smTm n' X') = true"; p="smQ_le h"
            if con=="hi": t="N ≤ N'"; p="h.2.2.2.1"
            if con=="mk": t="cutLe (a.dS p) v (a'.dS p') v' = true"; p="cutQ_le h"
            out+=f"        have {nm} : {t} := by cases {nm} with | leaf h => exact {p}\n"; sims.append(nm)
    out+=f"        simp [{','.join(sims)}]\n"
    out+="      | _ => rw [encW] at e; lab e\n"
    new+=out
s=s[:i]+new+s[j:]
s=s.replace("theorem smQ_tag",'''/-- A tree is no node with a word label. -/
theorem tr_no_wd (s : Tr) {l : Fin 17} {ds : List GT} (hl : 4 ≤ l) : encT s ≠ .node l ds := by
  intro e
  cases s with
  | leaf _ _ => rw [encT] at e; cases e
  | src _ => rw [encT] at e; cases e
  | stub _ => rw [encT] at e; exact absurd ((GTree.node.inj e).1 ▸ hl) (by decide)
  | row o _ _ _ => rw [encT] at e; exact absurd ((GTree.node.inj e).1 ▸ hl) (not_le.mpr (opLab_lt o))
  | big o _ _ _ _ => rw [encT] at e; exact absurd ((GTree.node.inj e).1 ▸ hl) (not_le.mpr (opLab_lt o))

theorem smQ_tag''',1)
j=s.rindex("end LogicUnity")
s=s[:j]+'''/-- **The embedding is a well-quasi-order on all trees.** -/
theorem Tr.le_wqo : WellQuasiOrdered fun s t : Tr => s.le t = true := by
  intro f
  obtain ⟨i,j,l,h⟩ := gTree_wqo 17 LfR.wqo LfR.refl LfR.trans fun n => encT (f n)
  exact ⟨i,j,l,Tr.le_of _ h⟩
/-- The same for words. -/
theorem Wd.le_wqo : WellQuasiOrdered fun d e : Wd => d.le e = true := by
  intro f
  obtain ⟨i,j,l,h⟩ := gTree_wqo 17 LfR.wqo LfR.refl LfR.trans fun n => encW (f n)
  exact ⟨i,j,l,Wd.le_of _ h⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le_wqo
'''
open('WqoKruskal.lean','w').write(s)

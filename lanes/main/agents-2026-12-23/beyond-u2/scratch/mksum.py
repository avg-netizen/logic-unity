import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseGtsSum.lean').read()
s=s[s.index("/-! ### Notations -/"):s.index("end LogicUnity.CrossRepo.WeakBase")]
# blocks: a doc comment or decl start
lines=s.split('\n'); blocks=[]; cur=[]
start=re.compile(r'^(theorem|def|noncomputable def|@\[simp\]|open Classical in|/--|/-!|abbrev)')
prevpref=False
for l in lines:
    if start.match(l) and not prevpref:
        blocks.append(cur); cur=[]
    cur.append(l)
    prevpref = bool(re.match(r'^(/--.*-/\s*$|open Classical in)',l)) or (l.startswith('/--') and '-/' not in l)
blocks.append(cur)
drop=set("lt_cons_r vs_ex vs fn_vs vs_zl vs_zr vs_left vs_right_lt one' vS vw ve fn_vS fn_vw fn_ve tv_same tv_less tv_more pos_vw pos_ve vk_ex vk fn_vk vk_zero vk_succ vk_lt_succ vk_lt vom".split())
repl={}
repl['Vn']="""/-- **x is a notation**: a normal form of `RoadWeakBaseLopNot`; the first arguments need not be 0. -/
abbrev Vn (x : 𝔐.N) : Prop := NFV x"""
repl['sig_vn']="theorem sig_vn : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Vn (v 0) := sig_nfv"
repl['vn_zero']="theorem vn_zero : Vn (0 : 𝔐.N) := nfv_zero"
repl['vn_tv']="""theorem vn_tv {d : 𝔐.N} : Vn (tv d b c r) ↔ (Vn d ∧ vLt d (tv d b c 0)) ∧ Vn b ∧ Vn c ∧ Vn r ∧ vLt b (tv d b c 0) ∧ vLt c (tv d b c 0) ∧ Hle r (cons d (cons b c)) := by
  have e : pt r = cons (hd r) 0 := rfl
  rw [Vn, nfv_tv, e]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, ⟨h7, h4, h5⟩, h6⟩; exact ⟨⟨h0, h7⟩, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨⟨h0, h7⟩, h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨h0, h1, h2, h3⟩, ⟨h7, h4, h5⟩, h6⟩
theorem vn_tv0 : Vn (tv 0 b c r) ↔ Vn b ∧ Vn c ∧ Vn r ∧ vLt b (tv 0 b c 0) ∧ vLt c (tv 0 b c 0) ∧ Hle r (cons 0 (cons b c)) := vn_tv.trans (and_iff_right ⟨vn_zero, zero_vLt⟩)"""
repl['vn_out']="""theorem vn_out (h : Vn x) : x = 0 ∨ ∃ d b c r, x = tv d b c r := (nfv_iff.mp h).imp id fun h => ⟨_, _, _, _, h.1⟩"""
repl['vn_cases']="""/-- A notation is 0 or `cons p r`. -/
theorem vn_cases (h : Vn x) : x = 0 ∨ ∃ p r, x = cons p r ∧ Vn (cons p 0) ∧ Vn r ∧ Hle r p := by
  rcases vn_out h with e | ⟨d, b, c, r, rfl⟩
  · exact .inl e
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := vn_tv.mp h
    exact .inr ⟨_, r, rfl, vn_tv.mpr ⟨h0, h1, h2, vn_zero, h4, h5, .inl rfl⟩, h3, h6⟩"""
repl['vn_cons']="""theorem vn_cons (h : Vn (cons p 0)) (k : Vn r) (l : Hle r p) : Vn (cons p r) := by
  rcases vn_out h with e | ⟨d, b, c, r', e⟩
  · exact absurd e (cons_ne _ _)
  · obtain ⟨rfl, rfl⟩ := cons_inj.mp e
    obtain ⟨h0, h1, h2, -, h4, h5, -⟩ := vn_tv.mp h
    exact vn_tv.mpr ⟨h0, h1, h2, k, h4, h5, l⟩"""
out=[]
for b in blocks:
    t='\n'.join(b)
    m=re.search(r'^(?:@\[simp\] )?(?:noncomputable )?(?:theorem|def|abbrev) (\S+)',t,re.M)
    n=m.group(1) if m else None
    if n in drop: continue
    if n in repl: t=repl[n]
    # Vn-free duplicates of the parent namespace
    out.append(t)
print('\n'.join(out))

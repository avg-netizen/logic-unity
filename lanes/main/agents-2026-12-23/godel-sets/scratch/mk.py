import re
t=open('/tmp/claude-1002/s/862958720427/scratchpad/drv.txt').read()
def rep(a,b,n=1):
    global t
    assert t.count(a)>=1,(a,t.count(a))
    if n==1: assert t.count(a)==1,(a,t.count(a))
    t=t.replace(a,b)
rep("variable {n k : ℕ} {c c' : Fin n → 𝔐.N}\n","variable {n k : ℕ} {c c' : Fin n → 𝔐.N} {C : Fin k → 𝔐.N}\n")
i=t.index("theorem fo_gd"); j=t.index("theorem _root_",i)
t=t[:i]+"theorem fo_gd (h : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm n k) : Fo (gC C c φ) := .mk' (fm_gC h H φ)\n"+t[j:]
# lt lemmas: number variables only
rep("have a := hs.tm 1; have b := ht.tm 1\n  rw [show (L 1 : 𝔐.N) = 1 by simp [L]] at a b\n  have z : (0 : 𝔐.N) < 1 := by have := lt_succ_self (0 : 𝔐.N); rwa [zero_add] at this\n  simp [a, b, z]",
"have a := hs.tm 1; have b := ht.tm 1\n  rw [show (L 1 : 𝔐.N) = 1 by simp [L]] at a b\n  have z : (0 : 𝔐.N) < 1 := by have := lt_succ_self (0 : 𝔐.N); rwa [zero_add] at this\n  simp [a, b, z]")
rep("simp only [ins_Eq, ins_Ne, ins_Ad, ins_Sc, hs.ins, ht.ins, ins_bv_same, and_self]","simp only [ins_Eq, ins_Ne, ins_Ad, ins_Sc, insb_cd hs, insb_cd ht, ins_bv, if_true, and_self]")
rep("""  obtain ⟨a, n⟩ := (b.ins F).new
  exact (h a).all f (n F (.inl rfl)) fun X m => n X (.inr m)
""","""  obtain ⟨a, n⟩ := (b.ins F).new
  exact (h a).all f (n F (.inl rfl)).1 fun X m => (n X (.inr m)).1
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.alsn {F : 𝔐.N} (b : Bd Γ) (f : Fm 0 0 (As F)) (h : ∀ a, Dv (insert (ins true (fX a) 0 F) Γ)) : Dv (insert (As F) Γ) := by
  obtain ⟨a, n⟩ := (b.ins F).new
  exact (h a).als f (n F (.inl rfl)).2 fun X m => (n X (.inr m)).2
""")
a=t.index("/-- **Equal terms may be replaced.** -/"); b=t.index("/-! ### The rules -/")
l=t[a:b]
l=l.replace("∀ {c c' : Fin n → 𝔐.N} {Γ : Set 𝔐.N}, ","∀ {C : Fin k → 𝔐.N} {c c' : Fin n → 𝔐.N} {Γ : Set 𝔐.N}, (∀ i, CdX (C i)) → ")
l=l.replace("intro c c' Γ h h' b e","intro C c c' Γ H h h' b e")
l=l.replace("(a h' h b","(a H h' h b").replace("(p h h' b","(p H h h' b").replace("(q h h' b","(q H h h' b").replace("exact p (cd_cons","exact p H (cd_cons")
l=l.replace("Gtz.Tm 0 (Sc (fv a)) := by simp","Gtz.Tm 0 (Sc (fv a)) := tm_Sc.mpr tm_fv")
i=l.index("  | mem t X"); j=l.index("  | not φ a")
l=l[:i]+"""  | mem t X =>
    intro C c c' Γ H h h' b e
    have T := (cd_cT h t).tm0
    have T' := (cd_cT h' t).tm0
    rw [gC_mem, gC_mem, ng_El]
    refine Dv.cut (C := Eq' (cT c t) (cT c' t)) ((Dv.cT_congr h h' e t).mono (by stt)) ?_ (w_Eq.mpr ⟨T, T'⟩)
    rw [ng_Eq]
    exact (Dv.xs T T' ((H X).st 0 0)).mono (by stt)
"""+l[j:]
i=l.index("  | allS φ p")
l=l[:i]+"""  | allS φ p =>
    intro C c c' Γ H h h' b e
    have g := (fo_gd h H φ.allS).g
    have f' := (fo_gd h' H φ.allS).f
    rw [gC_allS, ng_As] at g ⊢
    rw [gC_allS] at f' ⊢
    refine (Dv.alsn (F := gO C c' φ) (b.ins (Es (ng (gO C c φ)))) f' fun a => ?_).mono (by stt)
    rw [(ins_gO h' H φ _).1]
    refine (Dv.exs (T := fX a) (F := ng (gO C c φ)) (Γ := insert (gC (Fin.cons (fX a) C) c' φ) Γ) ?_ g ((cdX_fX a).st 0 0)).mono (by stt)
    rw [(ins_gO h H φ _).2]
    exact p (cdX_cons H (cdX_fX a)) h h' b e

"""
t=t[:a]+l+t[b:]
a=t.index("/-! ### The rules -/"); b=t.index("theorem gC_imp")
l=t[a:b]
l=l.replace("def Ng (c :","def Ng (C : Fin k → 𝔐.N) (c :")
l=l.replace("(hc : ∀ i, Cd (c i))","(hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i))")
l=l.replace("∀ {c : Fin n → 𝔐.N}, (∀ i, Cd (c i)) →","∀ {C : Fin k → 𝔐.N} {c : Fin n → 𝔐.N}, (∀ i, CdX (C i)) → (∀ i, Cd (c i)) →")
l=l.replace("intro c h","intro C c H h").replace("(a h)","(a H h)").replace("(b h)","(b H h)").replace("a := a h;","a := a H h;").replace("b := b h\n","b := b H h\n").replace("(a (cd_cons h hx))","(a H (cd_cons h hx))")
l=l.replace("Dv.gen h (bd","Dv.gen h H (bd").replace(".inst h _",".inst h H _").replace("leib φ hs","leib φ H hs")
l=l.replace("""    refine (a H h).mono (Set.insert_subset_insert ?_)
""","""    refine Dv.genS h H (bd_Ng _) φ fun Y hY => (a (cdX_cons H hY) h).mono (Set.insert_subset_insert ?_)
""")
l=l.replace("rw [gC_atS]; exact a h","rw [gC_atS]; exact (a H h).instS h H _ (H X)")
l=l.replace("/-- **Each rule of the calculus, on codes.** -/","""/-- ∀E for sets. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.instS {Y : 𝔐.N} (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm n (k+1)) (hY : CdX Y) (h : Dv (insert (gC C c φ.allS) Γ)) : Dv (insert (gC (Fin.cons Y C) c φ) Γ) := by
  have F := fo_gd hc H φ.allS
  refine Dv.cut (C := gC C c φ.allS) (h.mono (by stt)) ?_ F.f
  have g := F.g
  rw [gC_allS, ng_As] at g ⊢
  refine Dv.exs (T := Y) ?_ g (hY.st 0 0)
  rw [(ins_gO hc H φ _).2]
  exact Dv.idm (fo_gd hc (cdX_cons H hY) φ) (by simp) (by simp)
/-- ∀I for sets. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.genS (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (b : Bd Γ) (φ : Fml Syn.Tm n (k+1)) (h : ∀ Y, CdX Y → Dv (insert (gC (Fin.cons Y C) c φ) Γ)) : Dv (insert (gC C c φ.allS) Γ) := by
  have f := (fo_gd hc H φ.allS).f
  rw [gC_allS] at f ⊢
  exact Dv.alsn b f fun a => by rw [(ins_gO hc H φ _).1]; exact h _ (cdX_fX a)

/-- **Each rule of the calculus, on codes.** -/""")
t=t[:a]+l+t[b:]
a=t.index("theorem gC_imp"); l=t[a:]
l=l.replace("{c : Fin n → 𝔐.N}","{c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N}")
l=l.replace("(∀ c : Fin n → 𝔐.N, (∀ i, Cd (c i)) →","(H : ∀ i, CdX (C i)) → (∀ c : Fin n → 𝔐.N, (∀ i, Cd (c i)) →")
l=l.replace("(φ : Fml Syn.Tm n k), (H :","(φ : Fml Syn.Tm n k), (H :")
l=l.replace("| 0, φ, h, c =>","| 0, φ, H, h, c =>").replace("| n+1, φ, h, c => dv_clN φ.all (","| n+1, φ, H, h, c => dv_clN φ.all H (").replace("(Γ := ∅) hc bd_empty","(Γ := ∅) hc H bd_empty")
l=l.replace("theorem cxi (hc : ∀ i, Cd (c i))","theorem cxi (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i))").replace("leib (Γ := {ng (gC C (Fin.cons (fv a) c) φ)}) φ hA","leib (Γ := {ng (gC C (Fin.cons (fv a) c) φ)}) φ H hA")
l=l.replace("have H := (fo_gd hc H φ.all).f","have K := (fo_gd hc H φ.all).f").replace("rw [gC_all] at H ⊢","rw [gC_all] at K ⊢").replace("?_ H o1 o2","?_ K o1 o2")
l=l.replace("have o1 := na _ (.inl rfl)","have o1 := (na _ (.inl rfl)).1").replace("fun X m => na X (.inr m)","fun X m => (na X (.inr m)).1")
l=l.replace("(fm_gn hc H φ).1","(fm_gn hc H φ)").replace("⟨fun j => tm_Ad.mpr ⟨tm_fv, c1.tm j⟩, fun s k => by rw [ins_Ad, ins_fv, c1.ins]⟩","⟨fun j => tm_Ad.mpr ⟨tm_fv, c1.tm j⟩, fun s k => by rw [Std.ins_Ad, Std.ins_fv, c1.ins]⟩")
t=t[:a]+l
t=re.sub(r"\bfm_Or\b","w_Or",t); t=re.sub(r"\bfm_An\b","w_An",t); t=re.sub(r"\bfm_Eq\b","w_Eq",t)
t=t.replace("{A B : 𝔐.N}","{A B : 𝔐.N}")
t=t.replace('(a h).gen','(a H h).gen')
head=open('head.txt').read(); tail=open('tail.txt').read()
open('RoadWeakBaseUnpSetDrv.lean','w').write(head+t+tail)

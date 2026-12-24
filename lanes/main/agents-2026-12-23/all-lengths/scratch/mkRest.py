from mk import *
import re
def go(n, fix=lambda m:m):
    s=rd('Cld'+n)
    s=re.sub(r"LogicUnity\.CrossRepo\.RoadCrossRootMainCoitCld(\w+)",r"Ale\1",s)
    s=s.replace("Dir.Cld","Dir.Ale").replace("Cld.","Ale.").replace("CoitCld","CoitAle")
    s=s.replace("Omc.lims ","").replace(".lims","").replace("hE.limit","hE").replace("hE'.limit","hE'").replace("hδ.limit","hδ").replace("hδ'.limit","hδ'")
    s=re.sub(r"\(ampI hE H \((\w+) (\w+)\)\)\.limit",r"(ampI hE H (\1 \2))",s)
    s=re.sub(r"\bOmc ","Order.IsSuccLimit ",s)
    s=re.sub(r"(\bh\w+)\.re hE",r"SFun.re hE \1",s); s=re.sub(r"\((h\w+ i)\)\.re hE",r"SFun.re hE (\1)",s)
    s=re.sub(r"(\bh\w+)\.compl hE",r"RL.compl hE \1",s)
    s=s.replace(" with ω·δ' = δ'"," for a limit δ'").replace("ω·δ' = δ'","δ' is a limit").replace(", for ω·δ = δ",", for each limit δ").replace("ω·δ = δ","δ is a limit").replace("ω·ε = ε","ε is a limit").replace("ω·E = E","E is a limit")
    s=fix(s)
    open('Ale'+n+'.lean','w').write(s)
def stage(m):
    m=rep(m,"h5, h6, h7⟩ := iterate_map","h5, h6, h7, -⟩ := iterate_map")
    m=rep(m,"Nonempty (Iso N (levZ (clubZ θ) E)) :=","Nonempty (Iso N (levZ (clubZ θ) E)) ∧\n      (typeLT A = place c + ω → E = θ.ord + ω) :=")
    return m
def seed(m):
    m=rep(m,"  obtain ⟨d, -, hdA, -, hcd, hd⟩ := fb_all (k := 1) (F := fun _ => g) hL (fun _ => hg) (pos_type c)\n  have hd (s) : g s ∈ Lev V d := (hd 0).1 s\n","  obtain ⟨d, hdA, hd⟩ := sfun_bounded hE hg\n")
    return m
def agree(m):
    m=rep(m,"(hδ : Order.IsSuccLimit δ) (hδ' : Order.IsSuccLimit δ')","(hδ : Order.IsSuccLimit δ) (hδ' : Order.IsSuccLimit δ') (hω : ω < δ) (hω' : ω < δ')")
    m=rep(m,"include hδ hδ' hj hj'","include hδ hδ' hω hω' hj hj'")
    m=rep(m,"image_lev hδ hj bδ","image_lev hδ hω hj bδ"); m=rep(m,"image_lev hδ' hj' bδ'","image_lev hδ' hω' hj' bδ'")
    m=rep(m,"        exact ZFSet.ext fun y => (e2 B₁ kB y).trans (e2' B₂ kB' y).symm","        rw [show B₁ = bxe V hδ bδ from Subtype.ext (bx_eq kB), show B₂ = bxe V' hδ' bδ' from Subtype.ext (bx_eq kB'), e2, e2']")
    m=rep(m,"same_of_maps hE hE' (cst","same_of_maps hE hE' ((omega_lt hE H).trans (typein_lt_type _ c)) ((omega_lt hE' H').trans (typein_lt_type _ d)) (cst")
    return m
def tail(m):
    import re
    m=re.sub(r"⟨(\w+)⟩⟩ := theta_level",r"⟨\1⟩, -⟩ := theta_level",m)
    m=m.replace("ozm.mp","Cld.ozm.mp")
    return m
F=dict(Diag=lambda m: rep(m,"(im c X)","(MainCoitPart.im c X)"),Tail=tail,Stage=stage,Seed=seed,Agree=agree)
for n in ['Stage','Seed','Maps','Tail','Agree','Diag']: go(n,F.get(n,lambda m:m))

from mk import *
from mkStage import sub, H3
s=rd('StepSucc')
a=s.index('/-- **The elements of κ_l are the images'); b=s.index('end Step\n',a)
sd=s[a:b]
i=sd.index('    -- the values below κ\n'); j=sd.index('    obtain ⟨q, hq, kq⟩ := M.press')
sd=sd[:i]+'''    obtain ⟨s₀, hs₀⟩ := lg_ne hE.lims H h
    obtain ⟨g', hg', kg'⟩ := trim hE.lims hf (s₀ l)
'''+sd[j:]
sd=sd.replace('split_last hl cov F hE H','split_last hl cov F hE')
sd=sd.replace("  have hV := ((normalAt_iff hE).mp H).1\n  have m := ((normalAt_iff hE).mp H).2\n  let M := inner (hE.limC (pos_type c)) m\n","  let M := dm hE.lims H\n")
sd=sd.replace("rw [← pos k, kg'] at hs\n      have : g (sn","rw [kg' _ k] at hs\n      have : (g' (sn").replace("(s ∘ σ ∘ b) (s l)) < (s l).1 := place_lt","(s ∘ σ ∘ b) (s l))).1 < (s l).1 := place_lt")
sd=sd.replace("rw [← pos k, kg']\n","rw [kg' _ k]\n").replace('sfun_ord hV hE hq','hq')
sd=sub(sd).replace('cl_eq.mpr','cl_eq.mpr')
t=rd('StepIter')
a=t.index('/-- **The maps are Σ₁-elementary.**'); b=t.index('end Sigma',a)
sg=sub(t[a:b]).replace('cst_cofinal hE H y','cst_cofinal hE H (I := J) y')
print(t[t.rindex('section Sigma',0,a) if 'section Sigma' in t else 0:a][:600])
t=rd('StageMaps')
a=t.index('section Trace'); b=t.index('variable {I : Type u}',a)
tr=sub(t[a:b]).replace("  have hV := ((normalAt_iff hE).mp H).1\n  have m := ((normalAt_iff hE).mp H).2\n","")
tr=tr.replace('have hk := lev_kap (c := c) (V := V) hE','have hL := hE.lims\n  have hk := kap_lev (c := c) (V := V) hL')
tr=tr.replace('sfun_sep (n := 1) (c := c) hE','sep_fun (n := 1) (c := c) hL').replace('sfun_sep (n := 0) (c := c) hE','sep_fun (n := 0) (c := c) hL')
tr=tr.replace('sfun_const hV hE m','sfun_cst hL').replace('sfun_coord hV hE m','sfun_co hL').replace('sfun_const₀ hE','sfun_cst hL')
tr=tr.replace('obtain ⟨d, hd⟩ := hg.bounded hV hE','obtain ⟨d, -, hdA, -, hcd, hd⟩ := fb_all (k := 1) (F := fun _ => g) hL (fun _ => hg) (pos_type c)\n  have hd (s) : g s ∈ Lev V d := (hd 0).1 s')
tr=tr.replace('(a := place d)','(a := d)').replace('(hE.closed (pos_type c)).limit','hE.limit').replace('LE.succ_lt (typein_lt_type _ d)','LE.succ_lt hdA').replace('hu.into _','hu.into _')
tr=tr.replace('(Fin.forall_fin_two.mpr ⟨sfun_cst hL f.2, sfun_co hL 0⟩)','(Fin.forall_fin_two.mpr ⟨sfun_cst hL f.2, sfun_co hL 0⟩)').replace('include H in\n','include hE H in\n').replace('kapL c V hE','Cld.kp V c')
doc='''import CldStage
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageMaps

/-!
# Elements below the points, and traces, for ω·δ = δ

`seed_elements`: the elements of κ_l in M_J, J = I + {l}, are the images of the elements of κ in M_I. `map_sigma`: the maps keep ∃y φ for bounded φ. `trace`: for f in L_δ[V] the set of the q ∈ κ with
{x < κ : q ∈ f(x)} ∈ V is in L_δ[V]. The proofs are those of `CoitStepSucc`, `CoitStepIter` and `CoitStageMaps`.
-/

'''
H4=H3.replace('theta_absorb)','theta_absorb bd_at bd_tr ord_trans)')
v='''section Seed
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I J : Type u} [LinearOrder I] [LinearOrder J]
variable {σ : I → J} (hσ : StrictMono σ)

'''
if __name__=='__main__':
    open('CldSeed.lean','w').write(doc+H4+v+sg+'''/-- The points increase. -/
theorem pt_lt {i j : I} (h : i < j) : mem hE.lims H I (pt hE H i) (pt hE H j) := by
  let M := dm hE.lims H
  refine AE.mono (M.ae_snoc (a := fun _ : Fin 1 => i) (i := j) (fun _ => h) (fun t => Ioi (t 0)) (ae_of_forall _ fun s => M.tail _)) fun s hs => ?_
  exact zmem.mpr (place_lt.mpr hs)

variable {l : J} (hl : ∀ i, σ i < l)
include hl

'''+sd+'end Seed\n\n'+tr+'end Trace\n'+TAIL)

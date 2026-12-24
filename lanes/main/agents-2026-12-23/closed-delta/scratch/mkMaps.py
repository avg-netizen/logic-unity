from mk import *
import re
from mkSeed import H4
def sub2(b):
    b=re.sub(r"SIter\.(mem|big|cl) (hE'?) ", r"\1 \2.lims ", b)
    b=re.sub(r"\bLg (hE'?) ", r"Lg \1.lims ", b)
    b=re.sub(r"\bexists_cl hE'? H'?", "exists_cl", b)
    b=b.replace('(cl_eq hE H)','cl_eq')
    b=re.sub(r"kapL \((cI|cI) (hE'?) (H'?) (\w+)\) \(VI hE'? H'? \w+\) \(ampI hE'? H'? \w+\)", r"Cld.kp (VI \2 \3 \4) (cI \2 \3 \4)", b)
    b=re.sub(r"kapL (c'?) (V'?) hE'?", r"Cld.kp \2 \1", b)
    b=re.sub(r"\bSIter (hE'?) (H'?)", r"DIter \1.lims \2", b)
    b=re.sub(r"\bsiterS (hE'?) (H'?)", r"dS \1.lims \2", b)
    b=re.sub(r"WellFoundedLT \(OI (hE'?) (H'?) ([^()]+|\((?:[^()]|\([^()]*\))*\))\)", r"WfI \1 \2 \3", b)
    b=b.replace('Ample','Omc').replace('SIter.','').replace('siter_succ','iter_succ').replace('siter_isIter','iter_isIter').replace('iterOf_iff','iter_iff')
    b=b.replace('lev_kap (ampI','kap_lev (ampI')
    b=re.sub(r"kap_lev \(ampI (hE'?) (H'?) (\([^()]*\)|\w+)\)", r"kap_lev (Omc.lims (ampI \1 \2 \3))", b)
    return b
s=rd('StageNormal')
n=s[s.index('/-- M_I is extensional. -/'):s.index('/-- **The predicate, read off at the new point.** -/')].replace('omit [WellFoundedLT (OI hE H I)] in\n','')
s=rd('StageMaps')
p=s[s.index('/-! ### Elements below the points -/'):s.index('end Stg\n')]
pre='''section Defs
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

/-- M_I is well-founded. -/
class WfI (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] : Prop where
  wf : WellFounded (mem hE.lims H I)

variable (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] [WfI hE H I]

/-- A choice of the level isomorphic to M_I. By `stage_iso_eq` δ', κ', V' do not depend on it. -/
noncomputable def stg : Cld.Stg hE H I := (exists_stage hE H I WfI.wf).some
noncomputable abbrev OI : Type u := (stg hE H I).B
noncomputable abbrev cI : OI hE H I := (stg hE H I).b
noncomputable abbrev VI : Set ZFSet.{u} := (stg hE H I).V
theorem ampI : Omc (typeLT (OI hE H I)) := (stg hE H I).omc
theorem norI : NormalAt (VI hE H I) (place (cI hE H I)) (typeLT (OI hE H I)) := (stg hE H I).nor
noncomputable def col : Iso (dS hE.lims H I) (levS (OI hE H I) (VI hE H I)) := (stg hE H I).i
theorem col_kap : (col hE H I).e (kap hE H I) = Cld.kp (VI hE H I) (cI hE H I) := (stg hE H I).kap
theorem col_symm_kap : (col hE H I).e.symm (Cld.kp (VI hE H I) (cI hE H I)) = kap hE H I := by
  rw [← col_kap]; exact (col hE H I).e.symm_apply_apply _
theorem stV_lev {y : ZFSet.{u}} (hy : y ∈ VI hE H I) : y ∈ Lev (VI hE H I) (typeLT (OI hE H I)) := (stg hE H I).inn hy

variable {I}

'''
trs='''
/-- The same in a stage. -/
'''+s[s.index('theorem trace_stage'):s.index('end Trace')]+'''
/-- Levels are closed under intersections. -/
theorem lev_inter {V : Set ZFSet.{u}} {δ : Ordinal.{u}} (h : Order.IsSuccLimit δ) {x y : ZFSet.{u}} (hx : x ∈ Lev V δ) (hy : y ∈ Lev V δ) : x ∩ y ∈ Lev V δ := by
  obtain ⟨a, h1, h2⟩ := lev_lt h hx
  obtain ⟨b, h3, h4⟩ := lev_lt h hy
  have hx := lev_mono (V := V) (le_max_left a b) h2
  have hy := lev_mono (V := V) (le_max_right a b) h4
  obtain ⟨z, hz, k⟩ := Dl.cut (V := V) (a := max a b) (Q := fun w => w ∈ x ∧ w ∈ y) ((Dl.memc hx 0).and (Dl.memc hy 0))
  have : x ∩ y = z := ZFSet.ext fun w => ZFSet.mem_inter.trans ((k w).trans (and_iff_right_of_imp fun h => lev_transitive _ _ hx w h.1)).symm
  rw [this]; exact lev_mono (h.succ_lt (max_lt h1 h3)).le hz
end Defs

'''
p=p.replace("lev_inter (ampI hE H (Iio b)) (cI hE H (Iio b))","lev_inter (ampI hE H (Iio b)).limit").replace("lev_inter (ampI hE H (Iio a)) (cI hE H (Iio a))","lev_inter (ampI hE H (Iio a)).limit")
p=p[:p.index('theorem ord_trans')]+p[p.index('theorem pt_trans'):]
p=p.replace('stV_sub _ _ _ y h1','(norI hE H (Iio a)).sub y h1')
doc='''import CldSeed

/-!
# The maps between the stages, for ω·δ = δ

W is a well-order and for a ∈ W the iterate M_a of (L_δ[V], ∈, V) along {i : i < a} is well-founded; N_a = (L_{δ_a}[V_a], ∈, V_a) is its stage, κ_a the image of κ. The results of `CoitStageMaps`:

* `pi a b : N_a → N_b` keeps bounded formulas (`pi_sat`), and ∃y φ (`pi_sigma`), and takes κ_a to κ_b (`pi_kap`);
* `pi_fix`: **the elements of κ_a do not move**; `kap_lt`, `kap_lim`: the κ_a increase and are continuous at limits;
* `sub_iff`: **N_a and N_b have the same subsets of κ_a**; `pred_iff`: **y ∈ V_a iff y ⊆ κ_a, y ∈ N_a and κ_a is in the image of y**; `pred_disj`: no set is in V_a and in V_b.
-/

'''
HM=H4.replace('open MainCoitPart.Stg (','open MainCoitPart.Stg (').replace('Dir.Cld\nopen','Dir.Cld.Stages\nopen',1)
TM=TAIL.replace('Dir.Cld','Dir.Cld.Stages')
if __name__=='__main__':
    print(HM); print(TM)
    open('CldMaps.lean','w').write(doc+HM+pre+sub2(n+trs)+sub2(p)+TM)

from mk import *
from mkMaps import sub2, HM, TM
s=rd('AgreeTail')
def cut(a,b): 
    i=s.index(a); return s[i:s.index(b,i)]
t1=cut('section Tail','/-! ### Isomorphic levels are equal -/')
t2=cut('section Order','/-! ### The length θ -/')
t3=cut('section Theta','/-- The part of θ ∪ {⊤} below')
t4=cut('variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) [wf','/-! ### Common fixed points')
t5=cut('/-! ### Agreement on a club -/','theorem pl_lt')+cut('open Classical in\n/-- The critical points','omit wf wf\' in\n/-- Predicates that agree')+cut('/-- **So the shorter one of the two stages at λ','end Stg\n')
b=sub2((t1+t2+t3+t4+t5).replace("with δ, δ' ample and one","with ω·δ = δ, ω·δ' = δ' and one"))
b=b.replace('WellFoundedLT (OI hE H (Iio (a : WithTop (Stage θ))))','WfI hE H (Iio (a : WithTop (Stage θ)))')
assert 'WellFoundedLT (OI' not in b
b=b.replace('(lev_trans','(lev_trans')
b=re.sub(r"\bwf_ord hE H _ \?_","⟨?_⟩",b) if False else b
b=b.replace("  refine wf_ord hE H _ ?_\n","  refine ⟨?_⟩\n").replace("exact wf_ord hE H J (i.symm.wf (wf_set hE H))","exact ⟨i.symm.wf (wf_set hE H)⟩")
b=b.replace("exact MainCoitPart.jc_kappa _ _ h (inner_size _ _ h hA)","exact place_theta hE H r h hA")
b=b.replace("f1 ▸ stV_sub _ _ _ y k","f1 ▸ (norI hE H (Iio a)).sub y k").replace("f2 ▸ stV_sub _ _ _ y k","f2 ▸ (norI hE' H' (Iio a)).sub y k")
b=b.replace("/-- **M_θ is well-founded if","/-- **M_θ is well-founded if")
b=b.replace("/-- **κ_a < θ for a < θ.** -/",'''omit wf in
/-- The image of κ in M_θ is θ. -/
theorem place_theta (hA : #A < θ) [WfI hE H (Stage θ)] : place (cI hE H (Stage θ)) = θ.ord := by
  obtain ⟨δ', h1, h2, h3, h4, ⟨k⟩⟩ := theta_level hE H r h (dm_size hE H h hA) (WfI.wf (hE := hE) (H := H) (I := Stage θ))
  have full {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (N : NormalAt V κ δ) (l : κ < δ) : κ.toZFSet ∈ V := by
    have h0 : (∅ : ZFSet.{u}) ∈ Lev V δ := by
      have := (ord_mem (V := V) δ 0).mpr (zero_le.trans_lt l)
      rwa [Ordinal.toZFSet_zero] at this
    have := (N.ultra ∅ h0 (ZFSet.empty_subset _)).resolve_left N.empty
    rwa [show κ.toZFSet \\ ∅ = κ.toZFSet from ZFSet.ext fun z => by simp] at this
  let i : Iso (levZ (VI hE H (Stage θ)) (typeLT (OI hE H (Stage θ)))) (levZ (clubZ θ) δ') := (col hE H (Stage θ)).symm.trans k
  have go {V V' : Set ZFSet.{u}} {d d' κ κ' : Ordinal.{u}} (i : Iso (levZ V d) (levZ V' d')) (N : NormalAt V κ d) (l : κ < d) (N' : NormalAt V' κ' d') : κ ≤ κ' := by
    have h5 := (i.big ⟨κ.toZFSet, (ord_mem _ _).mpr l⟩).mp (full N l)
    change (i.e _).1 ∈ V' at h5
    rw [iso_id i] at h5
    exact le_of_forall_lt fun x hx => ozm.mp (N'.sub _ h5 (ozm.mpr hx))
  exact le_antisymm (go i (norI hE H _) (typein_lt_type _ _) h4) (go i.symm h4 h3 (norI hE H _))

/-- **κ_a < θ for a < θ.** -/''')
doc='''import CldMaps
import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeTail

/-!
# Agreement of the stages of two structures on a club, for ω·δ = δ

The results of `CoitAgreeTail`. `tail_iff`: at a limit b the predicate V_b is given by the tails of the points κ_a. `stage_iso_eq`: δ', κ', V' depend on the order type of I only.
`wf_theta`: M_θ is well-founded if all M_a, a < θ, are. `kap_theta`: κ_a < θ for a < θ. `agree_club`: **for two structures and a regular θ > |δ|, |δ'|, ℵ₀ there is a club of λ < θ with
κ_λ = λ = κ'_λ, where V_λ and V'_λ agree on the common sets, so that one of N_λ, N'_λ is an initial part of the other one.**
-/

'''
HT=HM.replace('ord_trans)','ord_trans iso_id iso_len seq_lt cof_theta theta_bound seq_close Norm wt tpI pl_lt pl_onto lev_common)')
if __name__=='__main__': open('CldTail.lean','w').write(doc+HT+b+TM)

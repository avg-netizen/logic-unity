from mk import *
from mkMaps import sub2, TM
from mkTail import HT
s=rd('AgreeDiag')
print(s[:s.index('section Diag')][-3500:][:0])
i=s.index('section Diag'); j=s.index('end Stg\n') if 'end Stg\n' in s else s.index('end LogicUnity')
b=s[i:j]
a=b.index('include hE in\n/-- One level has the given'); e=b.index('include H in\n/-- **The diagonal set.**')
b=b[:a]+'''include hE in
theorem lev_place {k : ℕ} : ∀ (y : Fin k → ZFSet.{u}), (∀ i, y i ∈ Lev V (typeLT A)) → ∀ a : A, ∃ d : A, place a < place d ∧ ∀ i, y i ∈ Lev V (place d) := by
  have LE := hE.limit
  induction k with
  | zero =>
    intro y _ a
    obtain ⟨d, hd⟩ := place_onto (LE.succ_lt (typein_lt_type _ a))
    exact ⟨d, by rw [hd]; exact Order.lt_succ _, fun i => i.elim0⟩
  | succ k ih =>
    intro y hy a
    obtain ⟨d, h1, h2⟩ := ih (fun i => y i.castSucc) (fun i => hy _) a
    obtain ⟨b, h3, h4⟩ := lev_lt LE (hy (Fin.last k))
    obtain ⟨d', hd'⟩ := place_onto (max_lt h3 (typein_lt_type _ d))
    refine ⟨d', h1.trans_le (by rw [hd']; exact le_max_right _ _), Fin.lastCases ?_ fun i => ?_⟩
    · exact lev_mono (by rw [hd']; exact le_max_left _ _) h4
    · exact lev_mono (by rw [hd']; exact le_max_right _ _) (h2 i)

include hE in
/-- One level has the given elements of L_δ[V], as a set that is itself an element. -/
theorem lev_box {k : ℕ} (y : Fin k → ZFSet.{u}) (hy : ∀ i, y i ∈ Lev V (typeLT A)) (a : A) : ∃ d : A, ∃ B ∈ Lev V (typeLT A), place a < place d ∧
    (∀ i, y i ∈ Lev V (place d)) ∧ ∀ z, z ∈ B ↔ z ∈ Lev V (Order.succ (place d)) := by
  obtain ⟨d, h2, h3⟩ := lev_place (V := V) hE y hy a
  have LE := hE.limit
  obtain ⟨B, hB, kB⟩ := Dl.cut (V := V) (a := Order.succ (place d)) (Q := fun _ => True) (Df.false.not.congr fun _ => by simp)
  exact ⟨d, B, lev_mono (LE.succ_lt (LE.succ_lt (typein_lt_type _ d))).le hB, h2, h3, fun z => (kB z).trans ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩⟩

'''+b[e:]
b=b.replace('lev_set hE','lev_box hE').replace('include H in','include hE H in').replace('lev_kap (c := c) (V := V) hE','kap_lev (c := c) (V := V) hE.lims')
b=re.sub(r"sfun_sep \(n := (\d)\) \(c := c\) hE", r"sep_fun (n := \1) (c := c) hE.lims", b)
b=b.replace('sfun_const₀ hE','sfun_cst hE.lims').replace("(hE.closed (pos_type c)).limit","hE.limit")
b=re.sub(r"lev_inter \(ampI hE H \(Iio s\)\) \(cI hE H \(Iio s\)\)","lev_inter (ampI hE H (Iio s)).limit",b)
b=sub2(b)
b=b.replace('kapL (cI hE H (Iio a)) (vv hE H a) (ampI hE H (Iio a))','Cld.kp (vv hE H a) (cI hE H (Iio a))').replace('stV_sub _ _ _','(norI hE H I).sub')
doc='''import CldAgree

/-!
# The measure of a stage is not in a later stage, for ω·δ = δ

The results of `CoitAgreeDiag`. `diag`: V is normal on κ at δ and f ∈ L_δ[V]; it is not true for all y ⊆ κ in L_δ[V] that y ∈ V iff {x < κ : y ∩ x ∈ f(x)} ∈ V. `pred_notin`: **V_a ∉ N_b for a < b.**
`pred_in`: V ∩ L_δ[V] ∈ L_δ[V] if the cofinality of δ is above 2^κ; then V_a ∈ N_a for each stage (`pred_in_stage`).
-/

'''
HD=HT.replace('lev_common)','lev_common Cut bd_cut App bd_rec diag_core cut_zv lev_bd iso_bd)')
print([l for l in s.split('\n') if l.startswith('theorem') or l.startswith('open')])
if __name__=='__main__': open('CldDiag.lean','w').write(doc.replace('import CldAgree\n','import CldAgree\nimport LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeDiag\n')+HD+b+TM)

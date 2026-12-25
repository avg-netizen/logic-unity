"""The Goedel half of separation-full-2 from the modules RoadWeakBaseSepF{Drv,GThy,GPi,GMain}: the order of M in place of the order of the canonical codes."""
import re
C='../../../../../lean/LogicUnity/CrossRepo/RoadWeakBaseSep'
def go(a,b,reps,sent=()):
    s=open(C+a+'.lean').read()
    for x,y in list(reps):
        assert x in s,(a,x); s=s.replace(x,y)
    s=s.replace('LogicUnity.CrossRepo.RoadWeakBaseSepFDrv','RoadWeakBaseSepHDrv').replace('LogicUnity.CrossRepo.RoadWeakBaseSepFG','RoadWeakBaseSepHG')
    s=re.sub(r'Gts\.SepFG\b','Gts.SepHG',s); s=re.sub(r'(?<![\w])SepF\b','SepH',s); s=s.replace('RoadWeakBaseSepFDrv','RoadWeakBaseSepHDrv')
    open('RoadWeakBaseSep'+b+'.lean','w').write(s)
go('FDrv','HDrv',[('import LogicUnity.CrossRepo.RoadWeakBaseSepOrd\n','import LogicUnity.CrossRepo.RoadWeakBaseSepMOrd\n'),
 ('Cod y ∧ Cod x ∧ cLt y x','Swo.Mo y ∧ Swo.Mo x ∧ cE y x = .lt'),
 ('pfr [Sep.pCod.ap1, Sep.pcLt.ap2]','pfr [MSep.pMo.ap1, PfO.app2 Sep.dcE]'),
 ('transfinite induction along the canonical codes','transfinite induction along the system M'),
 ('y and x are canonical codes and y is before x','y and x are in the system M and y is before x')])
go('FGThy','HGThy',[('import LogicUnity.CrossRepo.RoadWeakBaseSocSrc\n','import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdSen\n'),
 ('import LogicUnity.CrossRepo.RoadWeakBaseWoBackIff\n',''),
 ('TCo','TMo'),('tco','tmo'),('along the canonical codes','along the system M'),('s and t are canonical codes','s and t are in the system M'),
 ('A number x that is no code','A number x that is not in M'),
 ('`tmo_nd`**: `TMo` derives `ndSent`, that no sequence of canonical codes descends: take "x is no value of f" for φ. So also `gfSent` and `codSent`.','`tmo_mo`**: `TMo` derives `moSent`, that no sequence in M descends: take "x is no value of f" for φ. So also `foSent` and `swSent` (`tmo_fo`).'),
 ('derives that no sequence of canonical codes descends','derives that no sequence in M descends'),
 ('tmo_nd','tmo_mo'),('Uni.ndSent','Uni.moSent'),('Uni.tru_ndSent','Uni.tru_moSent')])
p='RoadWeakBaseSepHGThy.lean'; s=open(p).read()
i=s.index('    have nd : NoDescent'); j=s.index("\n/-- `TMo` derives what RCA₀ derives")
s=s[:i]+'''    have step (z : ℕ) (hz : ¬ Sat (𝔐 := standard) φ (cns z p) V) : ∃ y : ℕ, Lam (𝔐 := standard) y z ∧ ¬ Sat (𝔐 := standard) φ (cns y p) V := by
      by_contra q; push Not at q; exact hz (h z q)
    choose! g hg using step
    let f : ℕ → ℕ := fun n => g^[n] x
    have bad (n : ℕ) : ¬ Sat (𝔐 := standard) φ (cns (f n) p) V := by
      induction n with
      | zero => exact c
      | succ n ih => simp only [f, Function.iterate_succ_apply']; exact (hg _ ih).2
    have low (n : ℕ) : Lam (𝔐 := standard) (f (n+1)) (f n) := by
      have := (hg _ (bad n)).1; simp only [f, Function.iterate_succ_apply'] at this ⊢; exact this
    let F : Set standard.N := {z | ∃ n : ℕ, z = pair (𝔐 := standard) n (f n)}
    have hF : IsFun (𝔐 := standard) F := ⟨Set.mem_univ _, fun n => ⟨f n, n, rfl⟩, by
      rintro n y z ⟨a, e⟩ ⟨b, e'⟩
      obtain ⟨rfl, rfl⟩ := pair_inj e
      obtain ⟨rfl, rfl⟩ := pair_inj e'
      rfl⟩
    have v (n : ℕ) : hF.val n = f n := hF.val_eq.mpr ⟨n, rfl⟩
    exact (Uni.tru_moSent standard).mp Uni.moSent_nat ⟨F, hF, fun n => by rw [v]; exact (low n).2.1, fun n => (congrArg₂ (cE (𝔐 := standard)) (v (Nat.succ n)) (v n)).trans (low n).2.2⟩
'''+s[j:]
i=s.index('/-- The same for Kruskal'); j=s.index('end\nend LogicUnity')
s=s[:i]+'''/-- From an equivalence that RCA₀ derives. -/
theorem prv_l {α β : Sentence} (i : Prv RCA (α ⟺ β)) : Prv RCA (α ⟹ β) ∧ Prv RCA (β ⟹ α) := let ⟨Γ, m, d⟩ := i; ⟨⟨Γ, m, d.andL⟩, ⟨Γ, m, d.andR⟩⟩
/-- The same for Kruskal's theorem for the terms over c, g, h, f, without and with exchange in h. -/
theorem tmo_fo : Prv TMo Uni.foSent ∧ Prv TMo Uni.swSent := ⟨tmo_mp (prv_l Uni.fo_mo_iff_prv).2 tmo_mo, tmo_mp (prv_l Uni.sw_mo_iff_prv).2 tmo_mo⟩
'''+s[j:]
s=s.rstrip()+'\n#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepHG.tmo_nat\n#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepHG.tmo_fo\n'
open(p,'w').write(s)
go('FGPi','HGPi',[('along the canonical codes','along the system M')])
s=open('RoadWeakBaseSepHGPi.lean').read(); s=s.rstrip()+'\n#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepH.Pit.tru_tcPi1\n'; open('RoadWeakBaseSepHGPi.lean','w').write(s)
s=open(C+'FGMain.lean').read(); i=s.index('/-! ### The implications -/'); 
import os
go('FGMain','HGMain',[('TCo','TMo'),('tco','tmo'),('along the canonical codes','along the system M'),
 ("* **`full_red`**: a statement on the reduction (`ConF`) gives that ACA₀ with induction for all formulas derives none of the implications from `gfSent`, `ndSent`, `codSent` to `moSent`, `swSent`, `foSent`, `covcSent`, `ntSent`, `ktSent`.",
  "* **`full_red`**: if RCA₀ derives `mlSent` ⟹ `tcPi1` and `covcSent` ⟹ `mlSent`, then ACA₀ with induction for all formulas derives none of the implications from `moSent`, `foSent`, `swSent` to `covcSent`, `ntSent`, `ktSent`. Both are hypotheses here.")])
p='RoadWeakBaseSepHGMain.lean'; s=open(p).read(); i=s.index('/-! ### The implications -/')
s=s[:i]+'''/-! ### The implications -/

/-- **ACA₀ with induction for all formulas derives none of these implications**, from two hypotheses: RCA₀ derives, from "no sequence in M_ℓ descends", that no derivation of the system has the empty end sequent; and RCA₀ derives the well-order of M_ℓ from the covering of the canonical codes. -/
theorem full_red (h : Prv RCA (Uni.mlSent ⟹ tcPi1)) (k : Prv RCA (Uni.covcSent ⟹ Uni.mlSent)) {φ ψ : Sentence} (hφ : φ = Uni.moSent ∨ φ = Uni.foSent ∨ φ = Uni.swSent)
    (hψ : ψ = Uni.covcSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (φ ⟹ ψ) := fun p => by
  have a : Prv TMo φ := by rcases hφ with rfl | rfl | rfl; exacts [tmo_mo, tmo_fo.1, tmo_fo.2]
  have b : Prv TMo ψ := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tmo p).sound 𝔐 M) (a.sound 𝔐 M)
  have cv (q : Prv TMo Uni.covcSent) : Prv TMo Uni.mlSent := tmo_mp k q
  refine tmo_not h ?_
  rcases hψ with rfl | rfl | rfl
  exacts [cv b, cv (tmo_mp Uni.nt_covc_prv b), cv (tmo_mp Uni.kt_covc_prv b)]
end LogicUnity.CrossRepo.WeakBase.Gts.SepHG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepHG.condTC
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepHG.full_red
'''
s=s.replace('import LogicUnity.CrossRepo.RoadWeakBaseSocTree\n','import LogicUnity.CrossRepo.RoadWeakBaseSocTree\nimport LogicUnity.CrossRepo.RoadWeakBaseCovLowSysSen\n')
open(p,'w').write(s)

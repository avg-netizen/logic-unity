"""The reduction of separation-full-2 from lane F's modules RoadWeakBaseSepF{Sum,Tre,Fal,Red}: heights in M_l, the order of M for the rule. Usage: portred.py [folder of the sources]"""
import re,sys,os
D=(sys.argv[1] if len(sys.argv)>1 else '../../separation-full/scratch')+'/RoadWeakBaseSep'
def base(s):
    s=re.sub(r'(LogicUnity\.CrossRepo\.)?RoadWeakBaseSepF(Drv|Sum|Tre|Fal|Red)\b',r'RoadWeakBaseSepH\2',s)
    return re.sub(r'(?<!\w)SepF\b','SepH',s).replace('all canonical codes','the system M')
def r(s,*ps):
    for a,b in ps:
        assert a in s,a
        s=s.replace(a,b)
    return s
s=open(D+'FSum.lean').read(); s=base(s)
s=re.sub(r'import (LogicUnity\.CrossRepo\.)?RoadWeakBaseSepFMap\n','import LogicUnity.CrossRepo.RoadWeakBaseRasSum\nimport LogicUnity.CrossRepo.RoadWeakBaseCovLowSysSen\n',s)
s=r(s,('open LogicUnity.CrossRepo.WeakBase.Swo (Mo Ms mo_mv ms_iff mo_seed ms_nil sig_mo sig_ms)','open LogicUnity.CrossRepo.WeakBase.Swo (Mo sig_mo)\nopen LogicUnity.CrossRepo.WeakBase.Cml (Ml Mls Om ell ml_mv mls_iff ml_seed mls_nil sig_mls mo_ml mo_top)'))
i=s.index('abbrev Vn'); j=s.index('/-! ### Two bounds')
h,m,t=s[:i],s[i:j],s[j:]
for a,b in [('ms_sg','mls_sg'),('ms_nil','mls_nil'),('ms_iff','mls_iff'),('sig_ms','sig_mls'),('mo_mv','ml_mv'),('mo_seed','ml_seed'),('Ms','Mls'),('Mo','Ml')]: m=re.sub(r'(?<!\w)'+a+r'\b',b,m)
h=r(h,('# WEAK BASE: the heights of the reduction in M,','# WEAK BASE: the heights of the reduction in M_ℓ,'),('a sorted sum of atoms of M** (`Ms`)','a sorted sum of atoms of M_ℓ** (`Cml.Mls`)'),
 ('since a height in M is not a height there: in M the stages may go down','since a height in M_ℓ is not a height there: in M_ℓ the stages may go down'),
 ('`KK`: above all images of canonical codes','`KK`: the atom ⟨2; 0, G([]); 0⟩, above all of M (`Cml.mo_top`)'),
 ('**`pos n`**: the canonical code n as a height.','**`pos n`**: the member n of M as a height; no map is needed, since M is a part of M_ℓ.'),
 ('a sorted sum of atoms of M. -/','a sorted sum of atoms of M_ℓ. -/'),
 ('/-! ### The sums -/','''/-! ### Expressions with one part -/

theorem mls_sg {x : 𝔐.N} : Mls (sg x) ↔ Ml x := by rw [mls_iff]; simp [sg, one_ne]
/-- ⟨0; 0, 0; s⟩ for a sum s. -/
def uS (s : 𝔐.N) : 𝔐.N := mv 0 0 0 s
theorem cE_uS (s t : 𝔐.N) : cE (uS s) (uS t) = cC s t := by rw [uS, uS, cE_def]; simp [SE, cE_refl]
theorem ml_uS {s : 𝔐.N} : Ml (uS s) ↔ Mls s := by rw [uS, ml_mv]; simp

/-! ### The sums -/'''))
t=r(t,('and the canonical codes as heights','and the members of M as heights'),('A height above all images of canonical codes.','A height above all of M.'),
 ('def KK : 𝔐.N := sg KM\n','noncomputable def KK : 𝔐.N := sg (mv (1 + 1) 0 (mv 0 0 0 0) 0)\n'),
 ('theorem vn_KK : Vn (KK : 𝔐.N) := vn_sg mo_KM\n','''theorem g_ell : cE (mv 0 0 0 0) (ell : 𝔐.N) = .lt := by
  have e : S3 cE (mv 0 0 0 0) (mv 0 0 Om 0 : 𝔐.N) = .lt := by have := s3_eq (mv 0 0 0 0) (mv 0 0 Om 0 : 𝔐.N); rw [t3_mv] at this; exact this.trans zero_sg
  rw [Cml.ell_eq, cE_def]; simp [SE, cE_refl, e, show cE 0 (Om : 𝔐.N) = .lt from seed_mv _ _ _ _]
theorem vn_KK : Vn (KK : 𝔐.N) := vn_sg (ml_mv.mpr ⟨.inr (.inr ⟨rfl, rfl, by rw [g_ell]; simp⟩), ml_seed, ml_mv.mpr ⟨.inl rfl, ml_seed, ml_seed, mls_nil⟩, mls_nil⟩)
'''),
 ('**The canonical code n as a height.**','**The member n of M as a height**; 0 if n is not in M.'))
i=t.index('noncomputable def pos '); j=t.index('/-- **The order of the codes is kept.**'); k=t.index('theorem sig_Lam'); l=t.index('\n',k)
t=t[:i]+'''noncomputable def pos (n : 𝔐.N) : 𝔐.N := open Classical in sg (if Mo n then n else 0)
theorem fn_pos : Fn fun v : Fin 1 → 𝔐.N => pos (v 0) := by classical unfold pos sg; simp only [tm]; rdd [Fn.ite (sig_mo.ap1 (.var 0)) (.var 0) (.const (0 : 𝔐.N))]
theorem pos_mo {n : 𝔐.N} (h : Mo n) : pos n = sg n := by rw [pos, if_pos h]
theorem vn_pos (n : 𝔐.N) : Vn (pos n) := by unfold pos; split_ifs with h; exacts [vn_sg (mo_ml h), vn_sg ml_seed]
/-- **The order is kept.** -/
theorem pos_lt {m n : 𝔐.N} (h : Lam m n) : vLt (pos m) (pos n) := by rw [vLt, pos_mo h.1, pos_mo h.2.1, cC_sg]; exact h.2.2
theorem pos_KK (n : 𝔐.N) : vLt (pos n) KK := by
  unfold pos; rw [vLt, KK, cC_sg]; split_ifs with h; exacts [mo_top h (mv_ne _ _ _ _), seed_mv _ _ _ _]
theorem sig_Lam : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Lam (v 0) (v 1) := by unfold Lam; odd [sig_mo.ap1, OFn.sig, ofn_cE.app2]
'''+t[l+1:]
open('RoadWeakBaseSepHSum.lean','w').write(h+m+t)
s=open(D+'FTre.lean').read(); s=base(s); s=r(s,('where m is not a canonical code before the canonical code n','where m is not a member of M before the member n'),('a sorted sum in M,','a sorted sum in M_ℓ,'))
open('RoadWeakBaseSepHTre.lean','w').write(s)
s=open(D+'FFal.lean').read(); s=base(s); s=r(s,('If m is not a canonical code before the canonical code n','If m is not a member of M before the member n'))
open('RoadWeakBaseSepHFal.lean','w').write(s)
if os.path.exists(D+'FRed.lean'):
    s=open(D+'FRed.lean').read(); s=base(s)
    s=r(s,('con_of_mo','con_of_ml'),('Swo.Mo','Cml.Ml'),('mo_uS','ml_uS'),('no sequence in M descends','no sequence in M_ℓ descends'),('sums in M.','sums in M_ℓ.'),('Uni.tru_moSent','Uni.tru_mlSent'),('⟨0; 0, 0; s⟩ of M ','⟨0; 0, 0; s⟩ of M_ℓ ') if '⟨0; 0, 0; s⟩ of M ' in s else ('⟨0; 0, 0; s⟩ of M\n','⟨0; 0, 0; s⟩ of M_ℓ\n'))
    open('RoadWeakBaseSepHRed.lean','w').write(s)

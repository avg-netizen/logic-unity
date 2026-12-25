"""RoadWeakBaseKtOrdA*, B*: the modules RoadWeakBaseSepK* one and two steps higher. A: M_Gamma in the rule, F in the heights. B: F in the rule, K in the heights."""
import re,sys
C='lean/LogicUnity/CrossRepo/RoadWeakBaseSepK';O='lanes/main/agents-2026-12-23/kt-order/scratch/RoadWeakBaseKtOrd'
P={'A':dict(rule=('Mg','mg','Ntg','M_Γ'),hts=('Ft','ft','Fto','F'),kap='kapF',low='mg_kapF',top='ft_kapF',sub='mg_ft',down=('mlSent','ml','mg_ml_prv'),kt='κ₁ = ⟨2; 0, G([Γ,0]); 0⟩'),
   'B':dict(rule=('Ft','ft','Fto','F'),hts=('Kk','kk','Kto','K'),kap='kapK',low='ft_kapK',top='kk_kapK',sub='ft_kk',down=('mgSent','mg','ft_mg_prv'),kt='κ₂ = ⟨3; 0, G([]); 0⟩')}
def rep(s,a,b,n=1):
    assert s.count(a)==n,(s.count(a),a); return s.replace(a,b)
def port(T,n,s):
    d=P[T]; R,r,RN,Rt=d['rule']; H,h,HN,Ht=d['hts']
    w=lambda s,a,b:re.sub(r'(?<![A-Za-z0-9_])'+re.escape(a)+r'(?![A-Za-z0-9])',lambda m:b,s)
    tw=lambda s,a,b:re.sub(r'(?<![A-Za-z0-9_‹])'+re.escape(a)+r'(?![A-Za-z0-9_])',lambda m:b,s)
    s=s.replace('RoadWeakBaseSepK','RoadWeakBaseKtOrd@').replace('SepKG','Ord@G').replace('SepK','Ord@')
    # names from the module of bounds
    s=s.replace('(`Ntg.kap`)','(`Fto.%s`)'%d['kap']).replace('`Ntg.ml_kap`','`Fto.%s`'%d['low']).replace('κ = ⟨2; 0, G([ℓ,0]); 0⟩',d['kt'])
    for a,b in [('ml_kap',d['low']),('mg_kap',d['top']),('ml_mg',d['sub']),('kap',d['kap'])]: s=tw(s,a,'‹'+b+'›')
    # heights
    for a,b in [('Mgs',H+'s'),('Mg',H),('mg_iff',h+'_iff'),('mgs_iff',h+'s_iff'),('mg_mv',h+'_mv'),('mg_seed',h+'_seed'),('mgs_nil',h+'s_nil'),('sig_mgs','sig_'+h+'s'),('sig_mg','sig_'+h),('mg_uS',h+'_uS'),('mgs_sg',h+'s_sg'),('con_of_mg','con_of_'+h),('mgSent',h+'Sent'),('tru_mgSent','tru_'+h+'Sent')]: s=tw(s,a,'‹'+b+'›')
    s=tw(s,'Ntg','‹'+HN+'›').replace('M_Γ','‹'+Ht+'›')
    # rule
    if n=='GThy':
        s=rep(s,'`moSent` (`tml_mo`)','`‹%s›` (`tml_‹%s›`)'%d['down'][:2]); s=rep(s,'theorem tml_mo : Prv TMl Uni.moSent := tml_mp Uni.ml_mo_prv tml_ml','theorem tml_‹%s› : Prv TMl Uni.‹%s› := tml_mp Uni.‹%s› tml_ml'%(d['down'][1],d['down'][0],d['down'][2]))
        s=rep(s,'no sequence in M descends','no sequence in ‹%s› descends'%{'A':'M_ℓ','B':'M_Γ'}[T])
    if n=='Ord':
        if T=='A': s=s.replace('t1 u = 0 ∧ ¬ cE (t2 u) ell = .gt','t1 u = 0 ∧ ¬ cE (t2 u) gam = .gt'); s=rep(s,'simp only [ell]','simp only [gam]')
        else:
            s=rep(s,'(hd u = 0 ∨ (hd u = 1 ∧ t1 u = 0) ∨ (hd u = 1 + 1 ∧ t1 u = 0 ∧ ¬ cE (t2 u) ell = .gt))','(hd u = 0 ∨ ((hd u = 1 ∨ hd u = 1 + 1) ∧ t1 u = 0) ∨ (hd u = 1 + 1 + 1 ∧ t1 u = 0 ∧ t2 u = 0))'); s=rep(s,'simp only [ell]; ','')
        s=rep(s,'`MSep.pMo`','`SepK.pMl`').replace('SepK.pMl','SepK.‹pMl›')
    for a,b in [('Mls',R+'s'),('Ml',R),('mls_iff',r+'s_iff'),('ml_iff',r+'_iff'),('sig_mls','sig_'+r+'s'),('sig_ml','sig_'+r),('pMl','p'+R),('dMls','d'+R+'s'),('pos_ml','pos_'+r),('mlSent',r+'Sent'),('tru_mlSent','tru_'+r+'Sent'),('mlSent_nat',r+'Sent_nat')]: s=tw(s,a,'‹'+b+'›')
    s=tw(s,'Cml','‹'+RN+'›').replace('M_ℓ','‹'+Rt+'›') if n!='GThy' or T!='A' else tw(s,'Cml','‹'+RN+'›').replace('‹M_ℓ›','‹M_l›').replace('M_ℓ','‹'+Rt+'›').replace('M_l','M_ℓ')
    s=s.replace('TMl','T'+R).replace('sox_tml','sox_t'+r).replace('tml_ml','t'+r+'_'+r).replace('tml_','t'+r+'_')
    s=s.replace('‹','').replace('›','').replace('Ord@','Ord'+T)
    if n=='Sum':
        m='open LogicUnity.CrossRepo.WeakBase.%s (%s sig_%s)'%(RN,R,r); i=s.index('open LogicUnity.CrossRepo.WeakBase.%s (%s %ss'%(HN,H,H)); j=s.index('\n',i)
        assert m in s
        s=s.replace(m,'open LogicUnity.CrossRepo.WeakBase.%s (%s sig_%s)'%(RN,R,r))
        s=s[:i]+'open LogicUnity.CrossRepo.WeakBase.%s (%s %ss %s%ss_iff %s_seed %ss_nil sig_%ss)\nopen LogicUnity.CrossRepo.WeakBase.Fto (%s %s %s %s)'%(HN,H,H,'' if T=='B' else 'ft_mv ',h,h,h,h,d['kap'],d['top'],d['low'],d['sub'])+s[s.index('\n',s.index('open LogicUnity.CrossRepo.WeakBase.%s (%s %ss'%(HN,H,H))):]
        if T=='B':
            i=s.index('theorem kk_uS'); 
            k=s.rfind('\n/--',0,i); k=k if '\n\n' not in s[k+1:i] and k>s.rfind('\ntheorem',0,i) else i-1
            s=s[:k+1]+'/-- `Kto.kk_mv` at stage 0. -/\ntheorem kk_mv {𝔐 : Model.{0}} [RCA0 𝔐] {p q s : 𝔐.N} : Kk (mv 0 p q s) ↔ ((0 : 𝔐.N) = 0 ∨ False) ∧ Kk p ∧ Kk q ∧ Kks s := by\n  rw [Kto.kk_mv]; simp [(lt_sig4 (𝔐 := 𝔐)).1]\n'+s[k+1:]
    s=s.replace('import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysDef','import LogicUnity.CrossRepo.RoadWeakBaseKtOrdTop').replace('import LogicUnity.CrossRepo.RoadWeakBaseNtOrdSys','import LogicUnity.CrossRepo.RoadWeakBaseKtOrdTop').replace('import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysSen','import LogicUnity.CrossRepo.RoadWeakBaseKtOrdTop')
    return s
END='''import LogicUnity.CrossRepo.RoadWeakBaseKtOrd{T}GMain
import LogicUnity.CrossRepo.RoadWeakBaseKtOrd{T}Red

/-!
# WEAK BASE: {title}, in ACA₀ with induction for all formulas

* **`con_{h}_prv`**: RCA₀ derives: if no sequence in {Ht} descends, then S with transfinite induction along the system {Rt} has no derivation of the empty sequent.
* **`t{r}_{h}`**: `T{R}` (ACA₀, induction for all formulas, transfinite induction along {Rt} for all formulas) derives `{r}Sent` and not `{h}Sent`.
* **`full`**: ACA₀ with induction for all formulas derives none of the implications from `{r}Sent` to {list}. No hypothesis.

The premise is the well-order of {Rt}, not {not_}: that {conv} is not proved here. "Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.Ord{T}G
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

/-- **RCA₀ derives the consistency of the coded system from the well-order of {Ht}.** -/
theorem con_{h}_prv : Prv RCA (Uni.{h}Sent ⟹ Ord{T}.Pit.tcPi1) :=
  rca_prv.{{0}} fun 𝔐 _ => sat_imp.mpr fun w => (Ord{T}.Pit.tru_tcPi1 𝔐).mpr (Ord{T}.con_of_{h} ((Uni.tru_{h}Sent 𝔐).mp w))
/-- **Transfinite induction along {Rt} for all formulas gives its well-order, and not that of {Ht}.** -/
theorem t{r}_{h} : Prv T{R} Uni.{r}Sent ∧ ¬ Prv T{R} Uni.{h}Sent := ⟨t{r}_{r}, t{r}_not con_{h}_prv⟩
/-- `T{R}` derives none of the sentences above `{h}Sent`. -/
theorem t{r}_none {{ψ : Sentence}} (hψ : {disj}) : ¬ Prv T{R} ψ := fun p => by
  rcases hψ with {pat}
{cases}/-- **ACA₀ with induction for all formulas derives none of these implications from the well-order of {Rt}.** -/
theorem full {{ψ : Sentence}} (hψ : {disj}) : ¬ Prv SOx (Uni.{r}Sent ⟹ ψ) := fun p =>
  t{r}_none hψ (prv_iff.{{0}}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_t{r} p).sound 𝔐 M) (t{r}_{r}.sound 𝔐 M))
end LogicUnity.CrossRepo.WeakBase.Gts.Ord{T}G
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Ord{T}G.con_{h}_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Ord{T}G.t{r}_{h}
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Ord{T}G.full
'''
E={'A':dict(title='Kruskal\'s theorem for all terms over c, g, h, k, f is not derivable from the well-order of M_Γ',list='`ftSent`, `fuSent`, `kkSent`, `ktSent`',not_='`ntSent`',conv='`mgSent` implies `ntSent`',
  names=['ftSent','fuSent','kkSent','ktSent'],cases='  · exact tmg_ft.2 p\n  · exact tmg_ft.2 (tmg_mp Uni.fu_ft_prv p)\n  · exact tmg_ft.2 (tmg_mp Uni.kk_ft_prv p)\n  · exact tmg_ft.2 (tmg_mp Uni.kk_ft_prv (tmg_mp Uni.kt_kk_prv p))\n'),
 'B':dict(title='Kruskal\'s theorem for the trees over Σ, KT(Σ), is not derivable from the well-order of F',list='`kkSent`, `ktSent`',not_='`fuSent`',conv='`ftSent` implies `fuSent`',
  names=['kkSent','ktSent'],cases='  · exact tft_kk.2 p\n  · exact tft_kk.2 (tft_mp Uni.kt_kk_prv p)\n')}
for T in 'AB':
    for n in ['Ord','Drv','Sum','Tre','Fal','Red','GThy','GPi','GMain']: open(O+T+n+'.lean','w').write(port(T,n,open(C+n+'.lean').read()))
    d=P[T];e=E[T]
    open(O+T+'End.lean','w').write(END.format(T=T,R=d['rule'][0],r=d['rule'][1],Rt=d['rule'][3],h=d['hts'][1],Ht=d['hts'][3],disj=' ∨ '.join('ψ = Uni.'+x for x in e['names']),pat=' | '.join(['rfl']*len(e['names'])),**{k:e[k] for k in ('title','list','not_','conv','cases')}))

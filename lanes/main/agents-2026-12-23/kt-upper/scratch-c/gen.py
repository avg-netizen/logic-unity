# makes RoadWeakBaseKtUpC* (S with transfinite induction along K, heights in K+) from RoadWeakBaseKtOrdB* (along F, heights in K)
import re
X='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
D='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/kt-upper/scratch-c/'
W=[('Kks','Kps'),('Kk','Kp'),('kks_iff','kps_iff'),('kks_nil','kps_nil'),('kks_sg','kps_sg'),('kk_seed','kp_seed'),('sig_kks','sig_kps'),('kk_uS','kp_uS'),('kk_mv','kp_mv'),
 ('kapK','w0'),('kk_kapK','kp_w0'),('ft_kapK','kk_w0'),('ft_kk','kk_kp'),('con_of_kk','con_of_kp'),('con_kk_prv','con_kp_prv'),
 ('tru_kkSent','tru_kpSent'),('kkSent','kpSent'),('kt_kk_prv','kt_kp_prv'),
 ('tru_ftSent','tru_kkSent'),('ftSent_nat','kkSent_nat'),('ftSent','kkSent'),('mgSent','ftSent'),('ft_mg_prv','kk_ft_prv'),
 ('Fts','Kks'),('Ft','Kk'),('ft_iff','kk_iff'),('fts_iff','kks_iff'),('sig_ft','sig_kk'),('sig_fts','sig_kks'),('pFt','pKk'),('dFts','dKks'),('pos_ft','pos_kk'),
 ('tft_mg','tkk_ft'),('tft_ft','tkk_kk'),('tft_kk','tkk_kp'),('TFt','TKk'),('sox_tft','sox_tkk'),('tft_mp','tkk_mp'),('tft_nat','tkk_nat'),('tft_not','tkk_not'),('tft_con','tkk_con'),('tft_none','tkk_none')]
m=dict(W)
for f in ['Ord','Fal','Tre','Drv','Red','Sum','End','GPi','GThy','GMain']:
    t=open(X+'RoadWeakBaseKtOrdB'+f+'.lean').read()
    t=t.replace('RoadWeakBaseKtOrdB','RoadWeakBaseKtUpC').replace('OrdBG','OrdCG').replace('OrdB','OrdC').replace('RoadWeakBaseKtOrdTop','RoadWeakBaseKtUpCTop')
    # texts: K -> K+, then F -> K, M_Gamma -> F
    for a in ['atoms of K','atom of K','in K','of K','system K','along K','element ⟨0; 0, 0; s⟩ of K']:
        t=re.sub(re.escape(a)+r'(?![\w⁺ₖ])(?! [A-Z] )',a+'⁺',t)
    for a in ['in F','of F','system F','along F']:
        t=re.sub(r'\b'+re.escape(a)+r'(?!\w)',a[:-1]+'K',t)
    for a in ['in M_Γ','of M_Γ']: t=t.replace(a,a[:-3]+'F')
    q={'Kto':'Ktp','Fto':'Kto'}
    t=re.sub(r"(?<![\w'])(?:"+'|'.join(sorted(map(re.escape,list(m)+list(q)),key=len,reverse=True))+r")(?![\w'])",lambda k:{**m,**q}[k.group(0)],t)
    if f=='Ord':
        a="(hd u = 0 ∨ ((hd u = 1 ∨ hd u = 1 + 1) ∧ t1 u = 0) ∨ (hd u = 1 + 1 + 1 ∧ t1 u = 0 ∧ t2 u = 0))"
        assert a in t; t=t.replace(a,'hd u < 1 + 1 + 1 + 1')
    if f=='Sum':
        i=t.index('open LogicUnity.CrossRepo.WeakBase.Kto (Kk sig_kk)'); j=t.index('export LogicUnity')
        t=t[:i]+'''open LogicUnity.CrossRepo.WeakBase.Kto (Kk sig_kk)
open LogicUnity.CrossRepo.WeakBase.Ktp (Kp Kps kps_iff kp_seed kps_nil sig_kps w0 kp_w0 kk_w0 kk_kp)
'''+t[j:]
        a='rw [Ktp.kp_mv]; simp [(lt_sig4 (𝔐 := 𝔐)).1]'
        assert a in t; t=t.replace(a,'rw [Ktp.kp_mv_iff (lt_sig4 (𝔐 := 𝔐)).1]; simp').replace('`Ktp.kp_mv` at stage 0','`Ktp.kp_mv_iff` at stage 0')
        t=t.replace('the atom κ₂ = ⟨3; 0, G([]); 0⟩ (`Ktp.w0`)','the atom w₀ = ⟨4; seed, seed; []⟩ (`Ktp.w0`)').replace('the atom κ₂ = ⟨3; 0, G([]); 0⟩ (`Kto.w0`)','the atom w₀ = ⟨4; seed, seed; []⟩ (`Ktp.w0`)').replace('`Kto.kk_w0`','`Ktp.kk_w0`')
    t=t.replace('occurs neither in K nor','occurs neither in F nor').replace('since F is a part of K⁺','since K is a part of K⁺')
    t=t.replace('The premise is the well-order of K, not `fuSent`: that `kkSent` implies `fuSent` is not proved here.','So the three members w₀, w₁, w₂ cannot be left out in `kt-upper/PROOF.md`: over this theory the well-order of K alone does not give KT(Σ).')
    t=re.sub(r'\n#print[^\n]*','',t).rstrip()+'\n'
    open(D+'RoadWeakBaseKtUpC'+f+'.lean','w').write(t)

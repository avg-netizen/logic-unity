import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadWeakBaseSklSkel.lean'
T=open(L).read()
def cut(a,b):
    i=T.index(a);return T[i:T.index(b,i)]
body=cut('include hf in\ntheorem sk_ex','/-- The sum depends only on the skeleton. -/')
body+=cut('theorem sk_sl ','/-! ### Words -/').replace('\nend\n','\n')
rd=cut('/-- **(REN)**','end\n\nend LogicUnity')
def conv(s):
    s=re.sub(r'\bsk_','sx_',s);s=re.sub(r'\bsk\b','sx',s);s=re.sub(r'\bfn_sk\b','fn_sx',s)
    s=s.replace('fn_cf','fn_er').replace('cf_sk','er_sx').replace('lv_sk','lv_sx')
    s=re.sub(r'\bcf_(nil|say|seq|loop)\b',r'er_\1',s);s=re.sub(r'\bcf\b','er',s)
    s=s.replace('cnf depends','er depends').replace('skeleton','form')
    return s
body=conv(body);rd=conv(rd)
print(body.count('cf_live_ws'))
body=body.replace('← cf_live_ws w, ← cf_live_ws w\'','← lv_er w, ← lv_er w\'').replace('← cf_live_ws vr, ← cf_live_ws wr','← lv_er vr, ← lv_er wr')
head=open('head1.txt').read()
tail=open('tail1.txt').read()
open('RoadWeakBaseRcoForm.lean','w').write(head+body+'end\n\n/-! ### Words -/\n\n'+rd+tail)

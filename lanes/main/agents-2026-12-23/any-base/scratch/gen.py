"""gen.py: first version of RoadWeakBaseBasRow / BasRead from the modules for the base eps (TapRow, UrdRow, UrdRead): the lemmas in which the base step occurs, with the step S as an argument. The files were then edited by hand."""
import re,os
X='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/';H=os.path.dirname(os.path.abspath(__file__))+'/'
def items(f):
    """split a file into its top-level items (a doc comment, 'open .. in' and attributes go with the next item)"""
    t=open(X+f).read().split('\n');out=[];cur=[]
    st=re.compile(r'(/--|open Classical in|@\[|theorem |def |noncomputable def |attribute |section|end|variable|/-!|namespace|set_option|universe|import)')
    pre=re.compile(r'(/--|open Classical in|@\[simp\]$|@\[simp\] *$)')
    for l in t:
        if st.match(l) and cur and not (all(pre.match(c) or not c.strip() for c in cur)): out.append('\n'.join(cur));cur=[]
        cur.append(l)
    out.append('\n'.join(cur));return out
def name(i):
    m=re.search(r'^(?:@\[simp\] )?(?:noncomputable )?(?:theorem|def) (\S+)',i,re.M);return m and m[1]
def pick(f,names):
    d={name(i):i.rstrip() for i in items(f) if name(i)};return '\n'.join(d[n] for n in names)
def sub(t):
    t=re.sub(r'(?<![\w.])(Tb|Lb|frs|RR|Rl|blk|P1|P2|Bk|Beg|mvR|tbl|prt)(?= [\w(_])',r'\1 S',t)
    t=re.sub(r'(theorem \w+_ex|theorem fn_\w+)( :)',r'\1 (S : Stp 𝔐)\2',t)
    t=re.sub(r'(def (?:Tb|Lb|frs|mvR|RR|Rl|prt|tbl|blk|P1|P2|Bk|Beg)) S \(',r'\1 (S : Stp 𝔐) (',t)
    t=re.sub(r'(def (?:Tb|Lb|frs|mvR|RR|Rl|prt|tbl|blk|P1|P2|Bk|Beg)) \(',r'\1 (S : Stp 𝔐) (',t)
    t=re.sub(r'\b(fn_(?:Tb|Lb|frs|mvR|RR|Rl|prt|tbl|blk))\b(?! \()',r'(\1 S)',t)
    t=re.sub(r'theorem \((fn_\w+) S\)',r'theorem \1',t)
    t=re.sub(r'\b(Tb_ex|RR_ex)\b(?! \()',r'(\1 S)',t); t=t.replace('T0 j','S.T j').replace('fn_T0','S.fn')
    t=re.sub(r'\bMo\.(rows|fr1|fr2|ks|ba|cs)\b',r'mo_\1',t)
    return t
row=pick('RoadWeakBaseTapRow.lean','Tb_ex Tb fn_Tb Tb_zero Tb_succ Lb fn_Lb frs fn_frs mvR fn_mvR RR_ex RR Rl fn_RR fn_Rl RR_seed RR_rai RR_mov Rl_nil Rl_cons prt fn_prt prt_congr'.split())
row2=pick('RoadWeakBaseUrdRow.lean','tbl fn_tbl tbl_succ tbl_zero leng_Tb tbl_mono tbl_lt leng_Lb gd_Tb gd_Lb Tb_first Tb_low lt_Lb Lb_first Lb_low Lb_fst Lb_snd leng_Rl nth_Rl Lb_ne0 blk fn_blk RR_blk fr_RR'.split())
rd=pick('RoadWeakBaseUrdRead.lean','lev bas cs_Lb big piece_eq strip P1 P2 Bk Mo.rows Mo.fr1 Mo.fr2 Mo.ks Mo.ba Mo.cs move_eq Beg no_other_n no_other base_eq unique_reading'.split())
open(H+'gen_row.txt','w').write(sub(row)+'\n\n-- ROW2\n'+sub(row2));open(H+'gen_read.txt','w').write(sub(rd))

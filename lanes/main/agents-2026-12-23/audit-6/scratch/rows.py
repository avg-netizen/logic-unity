import fcntl
p='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/cross-root/README.md'
def one(s,a,b):
    assert s.count(a)==1,(s.count(a),a); return s.replace(a,b)
with open('/home/other/.cache/logic-unity-commit.lock','w') as k:
    fcntl.flock(k,fcntl.LOCK_EX); s=open(p).read()
    s=one(s,"and the modules on `OrdP` and `OrdC`, `Ops{Block,Class,Closed,Place,Tab,Facts,Cone,Unique,Names,Meet,New}`.",
     "`Plain`, `PlainRank`, the modules on wider letters `WqoW{tm,ar,ix,sy,bl,new,att,wri,dec,rd,ex}`, and the modules on `OrdP`, `OrdC` and canonical names, `Ops{Block,Class,Closed,Place,Tab,Facts,Cone,Unique,Names,Meet,New,Nam,Law,NamTape}`.")
    a="| Which trees can be written without `ptr`, `nst`, `hi`? |"; i=s.index(a); j=s.index('\n',i)+1
    s=s[:j]+"""| What if the letters of a word may be blocks of other ranks? | A wider class, for one block over the stem: syntax `WqoWsy`, ranks `WqoWbl` (`Bl.reads`), terms `WqoWtm`, `WqoWar`, `WqoWix`. Some of its ranks are ranks neither of the recursive class nor of `OrdP`: `WqoWnew` (`not_closed`, `letter_new`), `WqoWex`; `OrdK` has every ordinal below the height, `ordK_ranks`. Its ranks exactly: `WqoWatt`, `WqoWwri` (`image_iff`, `wide_ranks`), as values of normal terms with a test. Unique reading: `WqoWrd`. Decidable by a finite search that is not usable in practice: `WqoWdec` (`rdX_iff`) | |
"""+s[j:]
    a="| Is there one canonical name for each ordinal below the height, and one canonical tape for each rank of `OrdK`? |"; i=s.index(a); j=s.index('\n',i)+1
    s=s[:j]+"""| Sum, x·n, x·ω, left subtraction, predecessor, and the test zero/successor/limit, on canonical names and on tapes of `OrdK` | `OpsNam` (`ordIso`, `ord_add`, `ord_mulW`, `ord_sub`, `kindC_spec`), laws in `OpsLaw`, on tapes with a proof of `OrdK P`: `OpsNamTape` (`sumK_spec`, `omegaK_spec`, `subK_spec`, `kindK_spec`). They always answer; no bound on time | |
"""+s[j:]
    a="## The recursive class\n"
    s=one(s,a,"""## Tapes and ranks

| Question | Module | In Main |
|---|---|---|
| Do the definitions in words in section 1 of `EXPOSITION.md` give the rank of the library? | `Plain` (the definitions, without those of the library), `PlainRank` (`valid_iff` on all tapes; `call_eq`, `plainRank_iff` on valid tapes; `invalid_differs`: not on all tapes) | |

"""+a)
    open(p,'w').write(s)

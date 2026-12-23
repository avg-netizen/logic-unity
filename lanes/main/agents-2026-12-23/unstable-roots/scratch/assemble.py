def doc(name,imp,d,*parts,var=''):
    hdr=open('../../coefficients/scratch/hdr.txt').read().rstrip()+'\n'
    ops="open Count\nopen Order (IsSuccLimit)\nopen Function (iterate_succ_apply iterate_succ_apply')\nnamespace Unst\n"
    body=var+'\n'.join(open(p).read() for p in parts).strip()
    open(name+'.lean','w').write(''.join('import LogicUnity.CrossRepo.RoadCrossRoot%s\n'%i for i in imp)+'\n/-!\n'+d.strip()+'\n-/\n\n'+hdr+ops+'\n'+body+'\n\nend Unst\nend LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen\n')
v=open('b1.lean').read().split('\n')[0]+'\n\n'
doc('BasesUnst',['OpsCountForm'],'''
# A valid ranked root at which the comparison by rows fails

* `limR`: six rows, valid, rank `ω` (`limR_rank`), not stable. Its calls are `rawT (2^(m+1))` (`limR_call`), with rank `2^(m+2)`, none of them stable.
* **`stable_needed`**: at `limR` the scan of A-R2022 gives a wrong answer for names of 2 and 3, and says "earlier" for two addresses of the same tape.
* `rows_not_rank`: two tapes of this cone, the shorter one with the greater rank.
* `completed_blocks`, `rawT_rank`, `comT_rank`: the completed form and the ranks of the two families of tapes.
''','b1.lean','b2.lean','b3.lean','b4.lean')
doc('BasesUnstCone',['BasesUnst'],'''
# Cones of roots that are not stable, and what remains of the comparison

* `stable_or_early`: a tape of the cone of a valid root is stable, or no call by rule 2 leads to it.
* **`tame_iff`**: the cone has finitely many unstable tapes if and only if no unstable limit tape is reached (`Tame`); then they are prefixes of the root (`Tame.prefix`). `tameB`: the test, `tameB_spec`.
* **`tame_compare`**: for a valid ranked root that passes the test the scan of A-R2022 is right, stable or not.
* **`common_compare`**: for every valid ranked root it is right for two names whose common beginning reaches a stable tape.
* **`earlier_free`**: what the scan says for a valid stable root without any rank. `free_needs_stable`: false at `limR`.
* `completed_lower`, `completed_higher`: completing the rows can lower and raise the rank; a longer valid tape can have a smaller rank.
''','c1.lean','c2.lean',var=v)

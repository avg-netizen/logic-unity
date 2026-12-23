def doc(name,imp,d,*parts,var=''):
    hdr=open('../../coefficients/scratch/hdr.txt').read().rstrip()+'\n'
    ops="open Count\nopen Order (IsSuccLimit)\nopen Function (iterate_succ_apply iterate_succ_apply')\nopen Notation (pathOf number path_number number_path)\nnamespace Unst\n"
    body=var+'\n'.join(open(p).read() for p in parts).strip()
    open(name+'.lean','w').write(''.join('import LogicUnity.CrossRepo.RoadCrossRoot%s\n'%i for i in imp)+'\n/-!\n'+d.strip()+'\n-/\n\n'+hdr+ops+'\n'+body+'\n\nend Unst\nend LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen\n')
v=open('a1.lean').read().split('\n')[0]+'\n\n'
doc('BasesTame',['BasesUnstCone'],'''
# The canonical names of A-R2022 for roots with finitely many unstable tapes

* `Fit P`: ranked, and the scan orders the names of `P` as their ranks. All statements of A-R2022 on `good`, `canon` and the order of the accepted names follow from this alone (`Fit.exact`, `Fit.iso`, `Fit.exact_type`, `Fit.exact_pos`).
* `Tried P`: valid, ranked, `tameB P.length P = true`. **`Tried.iso`**, `Tried.exact`, `Tried.exact_type`: the same programs, the same statements. `Tried.stable`: the stable roots are an instance, with the same values (`Tried.val_stable`).
* **`tameP_pr`**: the test is primitive recursive; `canonical_uniform`: test, names and scan together.
* `limR_not_fit`: the root of `stable_needed` is not `Fit`.
''','a1.lean','a2.lean','a3.lean')
doc('BasesTameFive',['BasesTame'],'''
# All roots with at most five rows

* **`five_iff`**: for a valid ranked root with at most five rows the comparison by rows is right if and only if the root is not `rootF 3` or `rootF 4`; `four_fit`: with four rows it always is.
* `eight_iff`: the test of `BasesUnstCone` fails on eight of the valid tapes with at most five rows. **`six_free`**: six of these reach no successor tape, so they have no names.
* **`five_wrong`**: the other two, if ranked, have two addresses of one tape that the scan calls earlier. `five_not_fit`: so they are not `Fit`, without a decision on their rank. `least_rows`: what the least number of rows depends on.
* The general parts: `hi_prefix`, `scan_high`, `Clash.wrong` (a wrong answer from two children of one limit tape); `noFive_free` (a tape without a row of five entries reaches no successor tape); `limit_free`.
''','b1.lean','b2.lean','c1.lean','c2.lean','c3.lean','d1.lean',var='variable {i j k l m n N : ℕ} {us vs : List ℕ}\n')
doc('BasesTameCount',['BasesTame'],'''
# The comparison at the root `limR`

* `Below`: the seven families of tapes below `limR`; `limR_below`: there are no others.
* **`below_rank`**: the rank of such a tape is the number of its rows of the forms `(0,1,2,n,n+1)/2` and `(n,n+1,n+2)/1` (`marks`).
* **`limR_compare`**: counting these rows at the two ends orders all names of `limR` as their ranks. `marks_not_rank`: this is not so for all tapes.
''','e1.lean',var=v)

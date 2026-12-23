def doc(name,imp,d,*parts,var=''):
    hdr=open('../../coefficients/scratch/hdr.txt').read().rstrip()+'\n'
    ops="open Count\nopen Order (IsSuccLimit)\nopen Function (iterate_succ_apply iterate_succ_apply')\nopen Notation (pathOf number path_number number_path)\nnamespace Unst\n"
    body=var+'\n'.join(open(p).read() for p in parts).strip()
    open(name+'.lean','w').write(''.join('import LogicUnity.CrossRepo.RoadCrossRoot%s\n'%i for i in imp)+'\n/-!\n'+d.strip()+'\n-/\n\n'+hdr+ops+'\n'+body+'\n\nend Unst\nend LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen\n')
v=open('a1.lean').read().split('\n')[0]+'\n\n'
doc('BasesExact',['WqoFit'],'''
# When the scan of A-R2022 is right: the exact condition at a root

* **`fit_iff`**: for a valid ranked root the scan is right if and only if it is right between any two children of each unstable limit tape that is reached (`Cross`).
* **`cross_iff`**: for a tape `E` with `c` rows and a longer tape `F` that always gets down to one tape `V` with `c` rows (`Gate c F V`): right between `E` and `F` if and only if one of the two ranks is at most that of `V`, and right between `E` and `V`.
* **`gate_two`**: two children of an unstable limit tape, no unstable limit tape below them: the longer one gets down to the shorter one, or to the first rows of its completed form (`cut`). `simple_limit`: the condition with these data; `limit_unfit`: how a wrong answer arises.
* **`harmless`**: a root with six rows and rank `ω` that fails `tameB`, and the scan is right for all its names. `least_harmless`: with five rows no root with names is so.
* **`sound_not_needed`**: the condition `Sound` of `RoadCrossRootWqoFit` is not necessary, for six explicit roots with a name, if ranked.

The conditions speak of ranks. No decision procedure for them is given.
''','a1.lean','a2.lean','a3.lean','a3b.lean','a4.lean')
doc('BasesExactNew',['BasesExact'],'''
# A comparison of two addresses from one root that does not need stability

* `sameB`: a finite certificate for equal ranks: calls by rules 1 and 3 on either side, and predecessors of two successor tapes together. `carry`, `shift`: an address is carried over.
* `ncmp`: at a stable tape the old scan; elsewhere equal calls are made together, and where the addresses part a certificate between the two children is searched for.
  **`ncmp_sound`**: every answer is right, at every valid ranked root. **`ncmp_total`**: it answers if for any two children of an unstable limit tape a certificate exists in one direction (`Law`).
* `Right P cmp`: canonical names from any comparison that is right (`Right.exact`, `Right.iso`); the accepted names do not depend on the comparison (`Right.same`). **`Law.exact`**, **`Law.order`**: the canonical names under the law.
* The law holds for `Tame` roots (`law_tame`), for `harmR`, and for `limR`, where the scan is wrong (**`limR_law`**, `limR_exact`).
''','b1.lean','c1.lean',var=v)
doc('BasesExactFive',['BasesExactNew'],'''
# How far the new comparison goes

* **`law_noLim`**: the law holds for every valid ranked root in which no further limit tape is below an unstable limit tape.
* **`four_no_answer`**: at `rootF 4` (five rows), if ranked, the new comparison gives no answer for two names, with any fuel: over a common beginning of five rows, the forced calls from one child keep a row that never stands there below the other child (`level`, `no_hit`).
* `five_answers`: with at most five rows it answers for all valid ranked roots, except possibly `rootF 3` and `rootF 4`; `least_no_answer`: five is the least number of rows without an answer, if every valid tape has a rank. `rootF 3` is not decided.
''','d1.lean','e1.lean',var=v)

def doc(name,imp,d,*parts):
    hdr=open('../../coefficients/scratch/hdr.txt').read().rstrip()+'\n'
    ops="open Order (IsSuccLimit)\nopen Function (iterate_succ_apply iterate_succ_apply')\nopen CNam\n"
    v="variable {u v w x y a b p : CNam} {i j k m n : ℕ} {s t : Multiset CNam} {P Q : Pat} {f : CNam → ℕ → ℕ}\n\n"
    body='\n'.join(open(p).read() for p in parts).strip()
    if not body.startswith('variable'): body=v+body
    open(name+'.lean','w').write(''.join('import LogicUnity.CrossRepo.RoadCrossRoot%s\n'%i for i in imp)+'\n/-!\n'+d.strip()+'\n-/\n\n'+hdr+ops+'\n'+body+'\n\nend LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen\n')
doc('BasesCopy',['BasesHydra'],'''
# Runs with `k+1` copies: the greatest final counter for every name

* Convention A (`PlayH`): a successor puts back `k+1` copies and raises the counter, a limit one tape and the counter stays. Convention B (`PlayA`): every name except 0 puts back `k+1` copies of `u[k]` and raises the counter.
* **`copy_list`**, **`all_list`**: for finitely many names, any, the greatest final counter over all strategies is the one of finishing the smallest name first: `chainV hyd l k` and `chainV hydA l k` for the increasing list `l`.
* **`copy_greatest`**, **`all_greatest`**: for one name `u` it is `hyd u k` and `hydA u k`. **`copy_fast`**, **`all_fast`**: both lie between `F_u(k)` and `F_u(k+1)`.
* `GoodV`: what is used of these functions. `rows`: the final counter of a name bounds its number of rows, so after a smaller name is finished the counter is large enough for the next one.
* `down_gap`: `u[n]+1` lies on the way down from `u[n+1]`.
''','a1.lean','a2.lean')
doc('BasesCopyList',['BasesCopy','OpsNoteRun','OpsFundEx'],'''
# Runs with `k+1` copies: lists, orders, Hardy functions, tapes

* `chain_fast`, `chainA_fast`: for lists the greatest value lies between the values of `F` one after the other from `k` and from `k+1`.
* **`order_only`**: among all orders of the names only the increasing one gives the greatest value. `order_strict`, `orderA_strict`: two names.
* **`copy_hardy`**: below `ε₀`, every play ends at most at `H_s(k)`, `s` the natural sum of the `ω^u`; under convention B before `H_s(k+1)`.
* **`tapes_greatest`**, **`tape_greatest`**: the same on tapes of the chain cones.
* `copies_omega`, `omega_zero`, `order_ex`: values at rank `ω`.
''','a3.lean')

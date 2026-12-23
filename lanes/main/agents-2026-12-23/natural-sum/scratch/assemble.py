import re
hdr=open('../../coefficients/scratch/hdr.txt').read().rstrip()+'\n'
end='\nend LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen\n'
s=open('S3.lean').read(); run=open('run.lean').read(); play=open('play.lean').read(); ex=open('ex.lean').read()
i=s.index('variable {x y z'); g=s.index('/-! ## Ranks of relations'); t=s.index('/-! ## Tapes -/')
s=s.rsplit('end LogicUnity',1)[0]
def mod(name,imps,doc,body,ops=''):
    txt=''.join('import LogicUnity.CrossRepo.RoadCrossRoot%s\n'%x for x in imps)+'\n/-!\n'+doc.strip()+'\n-/\n\n'+hdr+ops+'\n'+body.strip()+'\n'+end
    open('%s.lean'%name,'w').write(txt)
mod('BasesHsum',['OpsNsum'],'''
# Laws of the natural sum on ordinals

`hsum` (`RoadCrossRootOpsNsum`) is the recursion of the natural sum on all ordinals. Here, for all ordinals:
* strictly monotone in both arguments, commutative, associative, `hsum x 0 = x`, `hsum x 1 = x+1`; `lt_hsum`: what lies below a natural sum;
* **`hsum_pow`**: the ordinals below `ω^e` are closed under `hsum`;
* **`msum`**: the natural sum of a finite multiset; `msum_lt_pow`: finitely many ordinals below `ω^e` have a natural sum below `ω^e`.
''',s[i:g])
mod('BasesDuoRank',['BasesHsum','OpsRunName','OpsHardy'],'''
# Finitely many tapes: ranks

* **`rank_of`**: a function that falls at every step, and below which every ordinal is reached by one step, is the rank (supremum of the successors).
* **`IsRk.pair`**, **`IsRk.list`**: one step of one component; the rank is the natural sum of the ranks. For any relations.
* **`IsRk.cut`**: a point is replaced by finitely many points one step below it; the rank is the natural sum of the powers `ω^rank`.
* On tapes, three kinds of steps: `StepR rawStep` (all five rules, rule 4 with every `n`; for all ranked tapes, with the rank `accR` counted by the same steps);
  `CallS` (rules 2 and 5 as long as they apply, then rule 3 or rule 4 with any `n`; for tapes in cones of roots); `DropS` (any walk to a tape of smaller rank; all ranked tapes).
  With `CallS` and `DropS` the rank of one tape is `HasRankRaw`.
* **`pair_call`**, `pair_drop`, `pair_all`, `list_…`, **`cut_call`**, `cut_…`; in names `pair_name`, `cut_name` (existence), `cut_powW` (finite ranks).
''','variable {P Q : Pat} {i j : ℕ} {x y z u v w a b : O}\n\n'+s[g:])
k=play.index('/-! ## Plays on tapes -/'); j=play.index('namespace CNam')
mod('BasesNsumRun',['OpsNsum','OpsNormLt'],'''
# Hardy functions at natural sums

* **`fs_indec`**: the entries of the sequence of a power `r` of ω are powers of ω, unless `r = q·ω`. `fs_twice`: `r[n] ⊕ r[n] ≤ r[n+1]`.
* **`down_nsum`**: if the descent from a power `p` of ω passes `a` and `b` with index `j`, it passes `a ⊕ b` with index `j+1`.
* `rows_hardy`: `rowsC u + n ≤ H_u(n) + 2`.
* **`step_hardy`**: `H_(a[k] ⊕ b)(k) ≤ H_(a ⊕ b)(k)` for every limit `a`, every `b` and every `k`; equality exactly if the last part of `a` is at most every part of `b`.
* **`left_first`**: `H_(b+a) ≤ H_b ∘ H_a ≤ H_(a ⊕ b)`; at every argument both are equalities if no part of `b` is below the first part of `a`, and both are strict otherwise.
''',run.strip()+'\n\n'+play[j:k])
mod('BasesPlay',['BasesDuoRank','BasesNsumRun','OpsLongest'],'''
# Finitely many tapes with one counter

`PlayT t d l k n`: some order of steps on the tapes `l` with one common counter, starting at `k`, ends with the counter `n`. Rule 3 adds 1, rule 4 adds `d`, rules 2 and 5 add `t`.
* **`play_greatest`**: for tapes of the chain cones and `t = d = 0` the greatest final counter is `H_s(k)`, `s` the natural sum of the ranks. For every `k`, with no condition on the start.
* `play_ge`: no play ends before the run of one of its tapes alone.
* **`duo_ends`**, `duoK`: two ranked tapes and any strategy; `duo_le`: the bounds for it.
* **`duo_left`**: left first is the run of the left tape followed by the run of the right one, for every way of counting; `duo_left_sum`: this is the run of the literal sum;
  **`duo_left_iff`**: when it is the longest play, and when it is the run of a tape of the ordinal sum.
* Examples: `alt_ww`, `alt_or_left`, `left_two`, `pair_ww`, `cut_ex`, `all_not_rank`.
''','variable {u v w a b c p q r x y s : CNam} {i j k m n : ℕ} {l l\' : List CNam}\nvariable {P Q : Pat} {us : List CNam} {t d : ℕ}\nopen CNam\n\n'+play[k:]+ex,
"open Order (IsSuccLimit)\nopen Function (iterate_succ_apply iterate_succ_apply')\nopen RawFrozenSuffixCopy RawIsolatedProduct\n")

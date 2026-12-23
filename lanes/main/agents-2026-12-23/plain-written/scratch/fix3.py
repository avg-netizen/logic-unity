R='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/cross-root/README.md'
s=open(R).read()
for a,b in [
 ('Leaves,Read,Classes,Answers}`','Leaves,Read,Written,Classes,Answers}`'),
 ('| What are the rows and amounts of the trees and words of section 2? |','| What are the rows and amounts of the trees and words of appendix B? |'),
 ('| What are the leaves of section 2 that `describe` reads, and the leaves `src`, in rows? |','| What are the leaves of appendix B that `describe` reads, and the leaves `src`, in rows? |'),
 ('these are all leaves; `computed_rank`) | |\n','these are all leaves; `computed_rank`) | |\n| What is the rank of a block that `describe` reads, by a rule on its rows? | `PlainWritten` (`Adds`, `WRank`: the rules; `written_rank`: the value that `describe` computes; `wrank_iff`: the rank of section 1; `adds_closed`, `adds_first`, `adds_example`) | |\n'),
 ("**An account in words, with examples and all definitions needed: [`EXPOSITION.md`](EXPOSITION.md).**","**An account in words, with examples: [`EXPOSITION.md`](EXPOSITION.md), a main text of seven sections and appendices A to E with the long definitions and tables.**"),
]:
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
open(R,'w').write(s)

"""Proposed texts (ladder-use). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only.
The log paragraph is LOGTEXT; --apply does not write it."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[
('ROADMAP-DETAILS.md',
 'it contains a chain of type H, `long_chain`, `no_exact_map` [Lean, no second reader yet; strength by hand: N:cover-orda]',
 'it contains a chain of type H, `long_chain`, `no_exact_map` [Lean, no second reader yet; strength by hand: N:cover-orda]; H is larger than every number of the ladder, and no map from a class with the chain cones to the trees over Σ, or to the recognized tapes, turns embedding or covering of the images into "rank ≤" (`kt_low`, `no_reading`, `no_reading_rec`) [Lean, no second reader yet; N:ladder-use]'),
('ROADMAP-DETAILS.md',
 'the greatest order type of a linear order that extends the embedding (`kt_max`) [Lean, no second reader yet; N:kt-upper, N:ladder-ordinals, N:max-types].',
 'the greatest order type of a linear order that extends the embedding (`kt_max`) [Lean, no second reader yet; N:kt-upper, N:ladder-ordinals, N:max-types]. A transitive well-founded relation on the recognized tapes that never puts V below U when U is covered by V has a height of at most φ(1,1,Γ₀+1,0) (`rec_height`); the ranks of these tapes themselves have the type φ(1,0,1,0) (`rec_ranks`) [Lean, no second reader yet; N:ladder-use].'),
]
LOGTEXT='**ladder-use** (25 December 2026, Claude Opus 5.6; components 5 and 8) [Lean, no second reader yet; N:ladder-use]. What the maximal order types say about tapes. On the recognized tapes each transitive well-founded relation that respects covering has a height of at most φ(1,1,Γ₀+1,0), and the values of each function to the ordinals that is monotone for covering are ordered like ordinals below it (`rec_height`, `rec_values`; canonical codes: `cod_height`, `cod_values`). For the ranks this is not sharp: their type is φ(1,0,1,0) over each supported base (`rec_ranks`). Outside Mixed the ladder bounds nothing on `OrdK` to `OrdE`: φ(4,0,0,3) < H (`kt_low`), and no map from a class with the chain cones to the trees over Σ turns embedding into "rank ≤" (`no_reading`). A table of the coverings and orders, true, false, open, is in the note; blocked rows 18 and 19 are named and left. `ladder-use/TEXT.md`: a text for a logician outside the project on the whole ladder; not sent. Modules `RoadWeakBaseLadUseGen`, `LadUseTape`, `LadUseCone`.'
bad=0; B={}
for f,a,b in T:
    t=B.setdefault(f,open(R+f).read())
    if t.count(a)!=1: bad+=1; print('NOT ONCE',f,t.count(a),a[:70])
    B[f]=t.replace(a,b)
    if '--show' in sys.argv: print(f,'\n OLD',a,'\n NEW',b,'\n')
print(len(T),'texts,',bad,'bad')
if '--apply' in sys.argv and not bad:
    for f,t in B.items(): open(R+f,'w').write(t)

# Working notes, RANK, Claude (Opus 5.6), started 2026-12-21 18:34 CST

Plan (18:55): prove the closure conjecture of round2/rank-forest/NOTE.md in general form:
for EVERY linked, stable, deletion-free tape P over the base (all rows nodes or high rows), of rank rho,
the move of P under the first tail row is a sound tail change with function `iter rho`.
Dot has this for N/C/T terms only (rank < phi(omega,0)). Consequence: the supremum of ranks of such tapes, and its
version at each row length n >= 6, is closed under rho |-> nextOf (iter rho eps) C.

Hand remarks, not proved:
- (W): cones of narrow tapes cannot contain displays that are one point larger (cert argument), but this says nothing on ranks.
- R = U: replacing internal limit rows by their expansions is NOT rank monotone in general: a later row with head 0
  sends a limit row to a non-limit row, whose expansion count is no longer free. So the obvious domination proof fails.

19:05 CST: DONE [Lean] OpusRankWidthMove.lean (3-5 s per check once oleans are cached; first load 3.5 min).
move_law for any sound tail change and any block; closure of the block ranks at every row length >= 6; ladder.
Next: Lambda-map. For any valid P let Λ(P) = stem ++ λ(rows of P), λ = shift by 3, except (x,j,j+1)/1 ↦ link (0,1,2,x+3,j+3,j+4)/3.
Claims to prove: Λ(P) valid, linked, same width (max 6); copied/completion commute; rank P <= rank Λ(P) if Λ(P) ranked, P stable.
Gives: (W) and upper bounds only have to be settled for linked tapes.
19:10 CST: DONE [Lean, work/L3.lean] le_lam: valid stable P, HasRankRaw (lam P) c -> P ranked with rank <= c. To add: linked/width facts + corollaries for U and narrowSup n.
Hand remark: a tape D ++ [t] whose only wide row is the last one has the rank of a narrow tape (M replaces t by copies of rows of D). So one wide row on
top never beats narrowSup; any separation for (W) needs links or copies over a wide row.
19:12 CST: stopped by an automated safety check. See NOTE.md for what passed and what did not. Not resumed.

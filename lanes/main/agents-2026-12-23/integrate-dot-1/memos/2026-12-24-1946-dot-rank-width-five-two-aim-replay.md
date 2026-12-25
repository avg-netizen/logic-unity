# RANK W / two-aim replay for arbitrary root depth

Claim 2026-12-24-1936-dot-rank-width-five-replay.md. **Lean-checked.** This proves the unproved Point 1 of the 24 Dec Claude second-floor note, previously tested with 20,791 calls. Stronger: arbitrary actual valid stable support-fit tail W, not just the sampled two kinds of units.

Let H end before address c, N the j+2 older names below b<c, B the native root block (N,b,c,j), W any RowsFit tail, a=c+j+1+|W|. Let Z=H++B++W++[(b,c,a,a+1)/1]. Then the raw call of Z++[(b,c,a,a+1,a+2)/2] is M, and its exact result is Z++root(N++[b,c],a,a+1,j+2)++raise2(W), where x<b fixed, b→a, c→a+1, and old tail addresses from c+j+1 shift by a+1-c+2. Only validity of source and stability of Z are assumed. No finite enumeration. The cap plan follows the literal predecessor chain a→c→b→(≤old gap low); the two inserted labels are sorted [b,c]. Every other copied suitable row has gap high past the root, so no additional insertion occurs there.

The proof computes the actual raw call, not rank existence. D₂ and W are still open; the next major issue is the portable/ranked replay of the intermediate singleton pair across rooted history, so that the two new aims can be used by the old excess-return interpreter.

Delivered:
- DotRankWidthFiveReplayCopy.lean
- DotRankWidthFiveReplayPlan.lean
- DotRankWidthFiveReplayGrow.lean

All checks using /srv/vault/projects/gemini-mcp/bin/lean -j2 on absolute inbox-workspace paths with scratch overlay; exit 0; only propext, Classical.choice, Quot.sound, no sorry/native_decide. No repo edits.

### copy
```
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.apEntry_close2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.move2_root' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.close2_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT:0
```

### plan
```
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.close2_cap_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.close2_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT:0
EXIT:0
```

### grow
```
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.close2_grow' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT:0
EXIT:0
```

import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaFlatAny
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion RawRankCutCertificates
open DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootLowCut DotCrossRootWideSeam DotCrossRootUnstableOmegaMoves
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem FlatAny.leaf {P : Pat} {k : ℕ} (f : FlatAny P k) (s : Stable P) :
    FlatAny (leaf P) (k+1) :=
  .node ((canon_fixed s).symm ▸ f) f.valid (leaf_valid f.valid)

theorem flatAny_shadow {P : Pat} {k : ℕ} (f : FlatAny P k)
    {H : Pat} {n : ℕ} (h : Valid H) (g : FlatAny (canonical H) n) :
    FlatAny (shadow H P) (n+k+3) := by
  induction f generalizing H with
  | root =>
    obtain ⟨m,c⟩ := base_shadow_M_any h
    have v := shadow_valid h (valid_iff_syntax.mpr (by decide) : Valid base)
    rw [shadow_base_eq] at m c v ⊢
    have s := canonical_stable h
    have t := ((g.leaf s).leaf (leaf_stable g.valid s)).leaf (leaf_stable (leaf_valid g.valid) (leaf_stable g.valid s))
    apply FlatAny.move t (leaf_valid (leaf_valid h)) v _ m c
    change 2≤off H+1
    have :=h.base_len
    unfold off;omega
  | @node P p k fp vp v ih =>
    obtain ⟨m,c⟩ := shadow_node_M_any h vp v
    have vs := shadow_valid h v
    rw [shadow_snoc vp] at m c vs ⊢
    have t := ih (canon_valid h) ((canon_idem h).symm ▸ g)
    have s := shadow_stable (canon_valid h) (canonical_stable h) (canon_valid vp) (canonical_stable vp)
    rw [show n+(k+1)+3=(n+k+3)+1 by omega]
    apply FlatAny.move (t.leaf s) (shadow_valid h vp) vs _ m c
    rw [tr_cutLo (rowAt_last v)]
    have :=h.base_len
    unfold off;omega
  | @move P Q r k fq vp v lo m c ih =>
    obtain ⟨X,e⟩ := M_gives_copy c
    have cs : copied (shadow H (P++[r]))=some (shadow H X) := by rw [shadow_copied h vp v lo,e];rfl
    have ms := shadow_is_M h vp v cs
    have step := shadow_M_any h vp v lo
    rw [c] at step
    have vs := shadow_valid h v
    rw [shadow_snoc vp] at ms step vs ⊢
    apply FlatAny.move (ih (canon_valid h) ((canon_idem h).symm ▸ g)) (shadow_valid h vp) vs _ ms step
    rw [tr_cutLo (rowAt_last v)]
    omega
  | @del P r k fp vp v lo c ih =>
    have cs : copied (shadow H (P++[r]))=none := by rw [shadow_copied h vp v lo,c];rfl
    have vs := shadow_valid h v
    rw [shadow_snoc vp] at cs vs ⊢
    apply FlatAny.del (ih h g) (shadow_valid h vp) vs _ cs
    rw [tr_cutLo (rowAt_last v)]
    omega

theorem flatAny_close {H : Pat} {k : ℕ} (h : Valid H) (f : FlatAny (canonical H) k) :
    FlatAny (close H) (k+k+3) :=
  .move (flatAny_shadow f (canon_valid h) ((canon_idem h).symm ▸ f))
    (leaf_valid (leaf_valid h)) (close_valid h) (by change 2≤2;omega) (close_case h) (close_M_any h)

theorem close_inflate {H : Pat} (h : Valid H) : close H=inflate H (block 3) := by
  rw [close_block]
  unfold inflate Lift
  rw [block_shift (show 3≤3 from le_rfl),show 3+(H.length-2)=off H by have :=h.base_len;unfold off;omega]

theorem close_canonical {H : Pat} (h : Valid H) : canonical (close H)=close (canonical H) := by
  have vb : Valid (base++block 3) := valid_iff_syntax.mpr (by decide)
  obtain ⟨D,e,f⟩ := canonical_inflate_any h vb
  have c : canonical (base++block 3)=base++block 3 := by decide
  have eq := List.append_cancel_left (e.symm.trans c)
  rw [close_inflate h,f,eq,←close_inflate (canon_valid h)]

theorem iter_canonical {H : Pat} (h : Valid H) (n : ℕ) :
    canonical (iter H n)=iter (canonical H) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have v : Valid (iter H n) := by
      clear ih
      induction n with
      | zero => exact h
      | succ n ih => exact close_valid ih
    rw [iter,iter,close_canonical v,ih]

theorem iter_valid {H : Pat} (h : Valid H) : ∀ n,Valid (iter H n)
  | 0=>h
  | n+1=>close_valid (iter_valid h n)
theorem iter_stable {H : Pat} (h : Valid H) (s : Stable H) : ∀ n,Stable (iter H n)
  | 0=>s
  | n+1=>close_stable (iter_valid h n) (iter_stable h s n)

theorem iter_flatAny_stable {H : Pat} {k : ℕ} (h : Valid H) (s : Stable H) (f : FlatAny H k) :
    ∀ n,FlatAny (iter H n) (count k n)
  | 0=>by simpa [iter,count_zero] using f
  | n+1=>by
    rw [iter,count_succ]
    exact flatAny_close (iter_valid h n) ((canon_fixed (iter_stable h s n)).symm ▸ iter_flatAny_stable h s f n)

theorem iter_rank_stable_any {H : Pat} {k : ℕ} (f : FlatAny H k) (s : Stable H)
    {x : O} (r : HasRankRaw H x) : ∀ n,HasRankRaw (iter H n) (x+(gain k n:O))
  | 0=>by simpa [iter,gain_zero] using r
  | n+1=>by
    rw [iter,gain_succ,show gain k n+count k n+3=gain k n+(count k n+3) by omega,Nat.cast_add,←add_assoc]
    have vf := iter_valid f.valid n
    have sf := iter_stable f.valid s n
    exact close_rank_any vf ((canon_fixed sf).symm ▸ iter_flatAny_stable f.valid s f n) ((canon_fixed sf).symm ▸ iter_rank_stable_any f s r n)

theorem iter_rank_any {H : Pat} {k : ℕ} (h : Valid H) (f : FlatAny (canonical H) k)
    {x : O} (r : HasRankRaw (canonical H) x) (n : ℕ) :
    HasRankRaw (iter H (n+1)) (x+(gain k (n+1):O)) := by
  rw [iter,gain_succ,show gain k n+count k n+3=gain k n+(count k n+3) by omega,Nat.cast_add,←add_assoc]
  have fc : FlatAny (canonical (iter H n)) (count k n) :=
    (iter_canonical h n).symm ▸ iter_flatAny_stable (canon_valid h) (canonical_stable h) f n
  have rc : HasRankRaw (canonical (iter H n)) (x+(gain k n:O)) :=
    (iter_canonical h n).symm ▸ iter_rank_stable_any f (canonical_stable h) r n
  exact close_rank_any (iter_valid h n) fc rc

theorem crossingOmega_rank_any {H : Pat} {k : ℕ} (h : Valid H) (f : FlatAny (canonical H) k)
    {x : O} (r : HasRankRaw (canonical H) x) :
    HasRankRaw (crossingOmega H) (x+ω) := by
  have eq : (⨆ n:ℕ,x+(gain k (2^(n+1)):O))=x+ω := by
    rw [←Ordinal.iSup_add_natCast]
    apply le_antisymm
    · exact Ordinal.iSup_le fun n => Ordinal.le_iSup (fun m:ℕ=>x+(m:O)) (gain k (2^(n+1)))
    · apply Ordinal.iSup_le
      intro n
      have q : (n:O)≤(gain k (2^(n+1)):O) := by exact_mod_cast gain_unbounded k n
      exact (add_le_add_right q x).trans (Ordinal.le_iSup _ n)
  rw [←eq]
  refine .lim _ _ (crossingOmega_case h) (crossingOmega_child h) (fun n=>?_)
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (by exact Nat.ne_of_gt (Nat.one_le_two_pow (n:=n+1)))
  rw [e]
  exact iter_rank_any h f r j

theorem crossingOmega_reaches_any {H : Pat} {k : ℕ} (h : Valid H) (f : FlatAny (canonical H) k) :
    Reaches (crossingOmega H) (canonical H) := by
  have first := Reaches.openAt (crossingOmega_case h) (crossingOmega_child h 0)
  change Reaches (crossingOmega H) (close (iter H 1)) at first
  have fc := (iter_canonical h 1).symm ▸ iter_flatAny_stable (canon_valid h) (canonical_stable h) f 1
  have p := M_reaches (close_case (iter_valid h 1)) (close_M_any (iter_valid h 1))
  have t := shadow_reaches_any fc (canon_valid (iter_valid h 1))
  rw [canon_idem (iter_valid h 1)] at t
  have w : canonical (iter H 1)=close (canonical H) := iter_canonical h 1
  have m := M_reaches (close_case (canon_valid h)) (close_M_any (canon_valid h))
  have g := shadow_reaches_any f (canon_valid h)
  rw [canon_idem h] at g
  rw [canon_idem h] at m
  exact first.trans (p.trans (t.trans (w.symm ▸ (m.trans g))))

theorem crossingOmega_ranked_any_iff {H : Pat} {k : ℕ} (h : Valid H) (f : FlatAny (canonical H) k) :
    Ranked (crossingOmega H) ↔ Ranked (canonical H) :=
  ⟨fun r=>(crossingOmega_reaches_any h f).ranked r,fun ⟨_,r⟩=>⟨_,crossingOmega_rank_any h f r⟩⟩

#print axioms flatAny_shadow
#print axioms close_canonical
#print axioms iter_rank_any
#print axioms crossingOmega_rank_any
#print axioms crossingOmega_ranked_any_iff
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega

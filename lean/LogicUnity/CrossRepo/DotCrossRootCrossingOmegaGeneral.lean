import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaHighRank
import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaIterAny
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion RawRankCutCertificates RawStablePrefixAccess
open DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem raw_rank_M_iff {P Q : Pat} {x : O} (cl : Raw.case P=.M) (m : M P=some Q) :
    HasRankRaw P x ↔ HasRankRaw Q x := by
  constructor
  · intro r
    cases r with
    | zero c=>rw [cl] at c;contradiction
    | del c _=>rw [cl] at c;contradiction
    | succ c _=>rw [cl] at c;contradiction
    | trans c e rr=>exact Option.some.inj (e.symm.trans m) ▸ rr
    | lim _ _ c _ _=>rw [cl] at c;contradiction
  · exact HasRankRaw.trans cl m

theorem shadow_base_prefix {H P : Pat} (v : Valid P) : shadow H base<+:shadow H P := by
  obtain ⟨D,e⟩ := v.starts
  rw [←e,shadow_append (valid_iff_syntax.mpr (by decide) : Valid base)]
  exact List.prefix_append ..

theorem shadow_gain_ge_three {H P : Pat} (h : Valid H) (sh : Stable H) (v : Valid P) (sp : Stable P)
    {b : O} {n : ℕ} (hb : HasRankRaw H b) (r : HasRankRaw (shadow H P) (b+(n:O))) :
    3≤n := by
  have pre := shadow_base_prefix (H:=H) v
  have vb : Valid (shadow H base) := shadow_valid h (valid_iff_syntax.mpr (by decide))
  have p := complete_prefix_reached (shadow_valid h v) (shadow_stable h sh v sp)
      ⟨_,r⟩ vb.base_len pre.length_le
  rw [←List.prefix_iff_eq_take.mp pre] at p
  obtain ⟨c,le,hc⟩ := rank_below_reaches r p
  have q := shadow_rank Flat.root h sh hb
  have eq := hasRankRaw_unique hc q
  rw [eq] at le
  by_contra! bad
  have z : (n:O)<((0+3:ℕ):O) := by exact_mod_cast (show n<0+3 by omega)
  exact (not_lt_of_ge le) (add_lt_add_right z b)

/-- Every ranked genuine crossing close over ANY valid host has
a finite, positive (at least three) gain over the COMPLETED host.
There is no shadow certificate or original source rank hypothesis. -/
theorem close_rank_finite {H : Pat} (h : Valid H) {x : O} (r : HasRankRaw (close H) x) :
    ∃ (b : O) (k : ℕ),HasRankRaw (canonical H) b ∧ 3≤k ∧ x=b+(k:O) := by
  have rr := (raw_rank_M_iff (close_case h) (close_M_any h)).mp r
  have v := canon_valid h
  have s := canonical_stable h
  obtain ⟨b,k,hb,_,eq⟩ := shadow_rank_finite v s v rr
  exact ⟨b,k,hb,shadow_gain_ge_three v s v s hb (eq ▸ rr),eq⟩

theorem close_rank_canon_iff {H : Pat} (h : Valid H) {x : O} :
    HasRankRaw (close H) x ↔ HasRankRaw (close (canonical H)) x := by
  rw [raw_rank_M_iff (close_case h) (close_M_any h),
      raw_rank_M_iff (close_case (canon_valid h)) (close_M_any (canon_valid h)),
      canon_idem h]

theorem iter_rank_canon_iff {H : Pat} (h : Valid H) {x : O} (n : ℕ) :
    HasRankRaw (iter H (n+1)) x ↔ HasRankRaw (iter (canonical H) (n+1)) x := by
  rw [iter,iter,close_rank_canon_iff (iter_valid h n),iter_canonical h n]

theorem iter_rank_finite_stable {H : Pat} (h : Valid H) (sh : Stable H) (n : ℕ) {x : O}
    (r : HasRankRaw (iter H n) x) :
    ∃ (b : O) (k : ℕ),HasRankRaw H b ∧ 3*n≤k ∧ x=b+(k:O) := by
  induction n generalizing x with
  | zero=>exact ⟨x,0,r,by simp,by simp⟩
  | succ n ih=>
    obtain ⟨y,k,ry,lk,eq⟩ := close_rank_finite (iter_valid h n) r
    rw [canon_fixed (iter_stable h sh n)] at ry
    obtain ⟨b,j,rb,lj,ej⟩ := ih ry
    refine ⟨b,j+k,rb,by omega,?_⟩
    rw [eq,ej,Nat.cast_add,add_assoc]

theorem iter_rank_finite_any {H : Pat} (h : Valid H) (n : ℕ) {x : O}
    (r : HasRankRaw (iter H (n+1)) x) :
    ∃ (b : O) (k : ℕ),HasRankRaw (canonical H) b ∧ 3*(n+1)≤k ∧ x=b+(k:O) :=
  iter_rank_finite_stable (canon_valid h) (canonical_stable h) (n+1) ((iter_rank_canon_iff h n).mp r)

/-- This is the entire ranked crossing-omega constructor, with an
arbitrary valid (even unstable) host and NO flat certificate.
Rankedness itself forces the rank to be exactly completed-host
rank plus omega. In particular a raw reader needs only the host
shape and its canonical completion, not a stream of E-child names. -/
theorem crossingOmega_ranked_exact {H : Pat} (h : Valid H) {x : O}
    (r : HasRankRaw (crossingOmega H) x) :
    ∃ b,HasRankRaw (canonical H) b ∧ x=b+ω := by
  have cl := crossingOmega_case h
  cases r with
  | zero c=>rw [cl] at c;contradiction
  | del c _=>rw [cl] at c;contradiction
  | succ c _=>rw [cl] at c;contradiction
  | trans c _ _=>rw [cl] at c;contradiction
  | lim f q c e rs=>
    have rankEach (n : ℕ) :
        ∃ (b : O) (k : ℕ),HasRankRaw (canonical H) b ∧ 3*2^(n+1)≤k ∧ f n=b+(k:O) := by
      have eq := Option.some.inj ((e n).symm.trans (crossingOmega_child h n))
      have z := eq ▸ rs n
      obtain ⟨m,em⟩ := Nat.exists_eq_succ_of_ne_zero (by exact Nat.ne_of_gt (Nat.one_le_two_pow (n:=n+1)))
      rw [em] at z ⊢
      exact iter_rank_finite_any h m z
    obtain ⟨b,k,rb,_,_⟩ := rankEach 0
    have each (n : ℕ) : ∃ k:ℕ,3*2^(n+1)≤k ∧ f n=b+(k:O) := by
      obtain ⟨c,k,rc,l,eq⟩ := rankEach n
      exact ⟨k,l,hasRankRaw_unique rc rb ▸ eq⟩
    choose K hK eK using each
    refine ⟨b,rb,?_⟩
    simp_rw [eK]
    rw [←Ordinal.iSup_add_natCast]
    apply le_antisymm
    · exact Ordinal.iSup_le fun n=>Ordinal.le_iSup (fun m:ℕ=>b+(m:O)) (K n)
    · apply Ordinal.iSup_le
      intro n
      have z := hK n
      have q : n≤2^(n+1) := by have := Nat.lt_two_pow_self (n:=n+1);omega
      have t : n≤K n := by omega
      have u : (n:O)≤(K n:O) := by exact_mod_cast t
      exact (add_le_add_right u b).trans (Ordinal.le_iSup _ n)

#print axioms close_rank_finite
#print axioms crossingOmega_ranked_exact
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega

import LogicUnity.CrossRepo.DotCrossRootTransfinitePacketParts
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootTransfinitePacket
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion RawRankCutCertificates RawPrefixRelativeRank RawStablePrefixAccess
open DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootLowCut DotCrossRootWideSeam DotCrossRootUnstableOmegaMoves
open DotCrossRootCrossingOmega DotCrossRootInternalCompose
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- The finite increment can vary arbitrarily with replica number.
These are the only bounds needed for the limit: uniform lower
gain max(1,a), finite gain if a<omega, and upper gain <=a+a
if a is transfinite. -/
def Band (b a : O) (n : ℕ) (x : O) : Prop :=
  b+max 1 a*(n:O)≤x ∧
  (a<ω→∃ k:ℕ,x=b+(k:O)) ∧
  (ω≤a→x≤b+a*((2*n:ℕ):O))

theorem Band.zero (b a : O) : Band b a 0 b := by
  refine ⟨by simp,fun _=>⟨0,by simp⟩,fun _=>by simp⟩

theorem Band.next {b a y x : O} {n k : ℕ} (h : Band b a n y) (pk : 1≤k) (e : x=y+a+(k:O)) :
    Band b a (n+1) x := by
  have lk : (1:O)≤(k:O) := by exact_mod_cast pk
  have lower : max 1 a ≤ a+(k:O) :=
    max_le (lk.trans le_add_self) le_self_add
  refine ⟨?_,?_,?_⟩
  · calc
      b+max 1 a*((n+1:ℕ):O)=(b+max 1 a*(n:O))+max 1 a := by
        rw [Nat.cast_succ,mul_add_one,←add_assoc]
      _ ≤ y+(a+(k:O)) := add_le_add h.1 lower
      _ = x := by rw [e,add_assoc]
  · intro small
    obtain ⟨j,ej⟩ := h.2.1 small
    obtain ⟨m,em⟩ := lt_omega0.mp small
    refine ⟨j+m+k,?_⟩
    rw [e,ej,em,Nat.cast_add,Nat.cast_add]
    simp only [add_assoc]
  · intro big
    have k_le : (k:O)≤a := (natCast_lt_omega0 _).le.trans big
    calc
      x=y+(a+(k:O)) := by rw [e,add_assoc]
      _ ≤ (b+a*((2*n:ℕ):O))+(a+a) := add_le_add (h.2.2 big) (add_le_add_right k_le a)
      _ = b+a*((2*(n+1):ℕ):O) := by
        rw [Nat.mul_succ,Nat.cast_add,mul_add,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
        simp only [add_assoc]

theorem prePacketIter_canonical {H A D : Pat} {t : Row×ℕ} (h : Valid H) (a : PrefixBody A) (p : CrossingPacket D t) :
    ∀ n,canonical (packetIter H (prePacket A D t) n)=packetIter (canonical H) (prePacket A D t) n
  | 0=>rfl
  | n+1=>by
    rw [packetIter,canon_inflate_stable (packetIter_valid h (prePacket_valid a p) n) (prePacket_valid a p) (prePacket_stable a p),
      prePacketIter_canonical h a p n,packetIter]

theorem prePacketIter_base_ranked_stable {H A D : Pat} {t : Row×ℕ} (h : Valid H) (sh : Stable H)
    (a : PrefixBody A) (p : CrossingPacket D t) (n : ℕ) :
    Ranked (packetIter H (prePacket A D t) n) → Ranked H := by
  induction n with
  | zero=>exact id
  | succ n ih=>
    rintro ⟨x,r⟩
    obtain ⟨y,α,k,ry,ra,pk,eq⟩ := prePacket_rank_parts (packetIter_valid h (prePacket_valid a p) n) a p r
    rw [canon_fixed (packetIter_stable h sh (prePacket_valid a p) (prePacket_stable a p) n)] at ry
    exact ih ⟨y,ry⟩

theorem prePacketIter_ranked_parts {H A D : Pat} {t : Row×ℕ} (h : Valid H)
    (a : PrefixBody A) (p : CrossingPacket D t) (n : ℕ)
    (r : Ranked (packetIter H (prePacket A D t) (n+1))) :
    Ranked (canonical H) ∧ Ranked (base++A) := by
  obtain ⟨x,r⟩ := r
  obtain ⟨y,α,k,ry,ra,pk,eq⟩ := prePacket_rank_parts (packetIter_valid h (prePacket_valid a p) n) a p r
  rw [prePacketIter_canonical h a p n] at ry
  exact ⟨prePacketIter_base_ranked_stable (canon_valid h) (canonical_stable h) a p n ⟨y,ry⟩,⟨α,ra⟩⟩

theorem prePacketIter_bounds_stable {H A D : Pat} {t : Row×ℕ} (h : Valid H) (sh : Stable H)
    (a : PrefixBody A) (p : CrossingPacket D t) {b α : O}
    (hb : HasRankRaw H b) (ha : HasRankRaw (base++A) α) (n : ℕ) {x : O}
    (r : HasRankRaw (packetIter H (prePacket A D t) n) x) :
    Band b α n x := by
  induction n generalizing x with
  | zero=>exact hasRankRaw_unique hb r ▸ Band.zero b α
  | succ n ih=>
    obtain ⟨y,c,k,ry,rc,pk,eq⟩ := prePacket_rank_parts (packetIter_valid h (prePacket_valid a p) n) a p r
    rw [canon_fixed (packetIter_stable h sh (prePacket_valid a p) (prePacket_stable a p) n)] at ry
    rw [hasRankRaw_unique rc ha] at eq
    exact (ih ry).next pk eq

theorem prePacketIter_bounds_any {H A D : Pat} {t : Row×ℕ} (h : Valid H)
    (a : PrefixBody A) (p : CrossingPacket D t) {b α : O}
    (hb : HasRankRaw (canonical H) b) (ha : HasRankRaw (base++A) α) (n : ℕ) {x : O}
    (r : HasRankRaw (packetIter H (prePacket A D t) (n+1)) x) :
    Band b α (n+1) x := by
  obtain ⟨y,c,k,ry,rc,pk,eq⟩ := prePacket_rank_parts (packetIter_valid h (prePacket_valid a p) n) a p r
  rw [prePacketIter_canonical h a p n] at ry
  rw [hasRankRaw_unique rc ha] at eq
  exact (prePacketIter_bounds_stable (canon_valid h) (canonical_stable h) a p hb ha n ry).next pk eq

theorem band_sup {b a : O} {f : ℕ→O} (h : ∀ n,Band b a (2^(n+1)) (f n)) :
    (⨆ n,f n)=b+max 1 a*ω := by
  have lower : b+max 1 a*ω ≤ ⨆ n,f n := by
    rw [←iSup_mul_natCast,Ordinal.add_iSup]
    apply Ordinal.iSup_le
    intro n
    have q : n≤2^(n+1) := by have:=Nat.lt_two_pow_self (n:=n+1);omega
    have z : max 1 a*(n:O)≤max 1 a*((2^(n+1):ℕ):O) :=
      mul_le_mul_right (by exact_mod_cast q) (max 1 a)
    exact ((add_le_add_right z b).trans (h n).1).trans (Ordinal.le_iSup f n)
  apply le_antisymm _ lower
  apply Ordinal.iSup_le
  intro n
  by_cases finite : a<ω
  · obtain ⟨k,eq⟩ := (h n).2.1 finite
    have pos : 0<max (1:O) a := zero_lt_one.trans_le (le_max_left _ _)
    have hi : max (1:O) a<ω := max_lt_iff.mpr ⟨one_lt_omega0,finite⟩
    rw [Ordinal.mul_omega0 pos hi,eq]
    exact add_le_add_right (natCast_lt_omega0 k).le b
  · have big : ω≤a := le_of_not_gt finite
    rw [max_eq_right (one_lt_omega0.le.trans big)]
    exact ((h n).2.2 big).trans (add_le_add_right (mul_le_mul_right (natCast_lt_omega0 _).le a) b)

/-- The principal payoff: the same native crossing omega over a
stable arbitrary internally controlled segment followed by a low-cut
packet has exact rank b+max(1,a)*omega, for every ranked target.
No finite shadow certificate, width bound, or stream of E names.
The finite increments may depend on the entire raw prefix. -/
theorem prePacketOmega_ranked_exact {H A D : Pat} {t : Row×ℕ} (h : Valid H)
    (a : PrefixBody A) (p : CrossingPacket D t) {x : O}
    (r : HasRankRaw (packetOmega H (prePacket A D t)) x) :
    ∃ b α,HasRankRaw (canonical H) b ∧ HasRankRaw (base++A) α ∧ x=b+max 1 α*ω := by
  have v := prePacket_valid a p
  have pos : 0<(prePacket A D t).length := by simp [prePacket,Lift]
  have cl := packetOmega_case h v
  cases r with
  | zero c=>rw [cl] at c;contradiction
  | del c _=>rw [cl] at c;contradiction
  | succ c _=>rw [cl] at c;contradiction
  | trans c _ _=>rw [cl] at c;contradiction
  | lim f q c e rs=>
    have rankEach (n : ℕ) : HasRankRaw (packetIter H (prePacket A D t) (2^(n+1))) (f n) :=
      Option.some.inj ((e n).symm.trans (packetOmega_child h v pos n)) ▸ rs n
    have first : Ranked (packetIter H (prePacket A D t) (1+1)) := ⟨_,rankEach 0⟩
    obtain ⟨⟨b,hb⟩,⟨α,ha⟩⟩ := prePacketIter_ranked_parts h a p 1 first
    refine ⟨b,α,hb,ha,band_sup (fun n=>?_)⟩
    have r := rankEach n
    obtain ⟨m,em⟩ := Nat.exists_eq_succ_of_ne_zero (by exact Nat.ne_of_gt (Nat.one_le_two_pow (n:=n+1)))
    rw [em] at r ⊢
    exact prePacketIter_bounds_any h a p hb ha m r

#print axioms Band.next
#print axioms band_sup
#print axioms prePacketOmega_ranked_exact
end LogicUnity.CrossRepo.DotCrossRootTransfinitePacket

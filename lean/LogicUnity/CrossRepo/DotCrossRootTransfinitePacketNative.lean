import LogicUnity.CrossRepo.DotCrossRootTransfinitePacketIter
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootTransfinitePacket
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawRankCutCertificates RawPrefixRelativeRank
open DotCrossRootCrossingOmega DotCrossRootLowCut DotCrossRootInternalCompose DotCrossRootWideSeam
open scoped Ordinal
private abbrev O := Ordinal.{0}

def NativeOnly (A : Pat) : Prop := ∀ r∈A,∃ p,r=nodeRow p (fromEnd r.1 2)

/-- Appending an arbitrary native-only stable segment is always
flat-certifiable in the reset semantics. This does not compute
its transfinite native rank; it preserves a distinct finite
shadow count, even for nested native limit rows. -/
theorem native_append_flat {H : Pat} {k : ℕ} (f : FlatAny H k) (s : Stable H) :
    ∀ A,Valid (base++A)→Stable (base++A)→NativeOnly A→FlatAny (inflate H A) (k+A.length) := by
  intro A
  induction A using List.reverseRecOn with
  | nil=>intro v st h;simpa [inflate,Lift] using f
  | append_singleton A r ih=>
    intro v st n
    have vv : Valid (base++A++[r]) := by simpa only [List.append_assoc] using v
    have vvpre : Valid (base++A) := vv.prefix (List.prefix_append ..) (List.prefix_append ..)
    have sp : Stable (base++A) := stable_prefix vv (by simpa only [List.append_assoc] using st) (List.prefix_append ..)
    have p := ih vvpre sp (fun r m=>n r (List.mem_append_left _ m))
    have sv := stable_after_copy vvpre sp f.valid.starts s
    have vr := inflate_valid f.valid v
    obtain ⟨q,eq⟩ := n r (by simp)
    have e : r=nodeRow q ((base++A).length+1) := by
      have own := (rowAt_last vv).own
      rw [own] at eq
      exact eq
    have big : 3≤(base++A).length+1 := by simp [base]
    have len : (base++A).length+1+(H.length-2)=(inflate H A).length+1 := by
      have l := f.valid.base_len
      simp only [base,List.length_append,List.length_cons,List.length_nil,inflate,Lift,List.length_map]
      omega
    rw [inflate_snoc,e,show mapRow (sh 3 (H.length-2)) (nodeRow q ((base++A).length+1)) =
      nodeRow (sh 3 (H.length-2) q) ((base++A).length+1+(H.length-2)) from shRow_nodeRow (by decide) big,len] at vr ⊢
    rw [List.length_append,List.length_singleton,←Nat.add_assoc]
    exact FlatAny.node ((canon_fixed sv).symm ▸ p) (inflate_valid f.valid vvpre) vr

theorem controlled_attach {H A : Pat} (h : Valid H) (s : Stable H) (a : PrefixBody A)
    {b α : O} (hb : HasRankRaw H b) (ha : HasRankRaw (base++A) α) :
    HasRankRaw (inflate H A) (b+α) := by
  rcases a.controlled with iso|it
  · exact add_isolated h s a.valid iso hb ha
  · exact rank_context_internal ha rfl a.valid it h (by rwa [prefixFor_stable s])

def closeTail : Pat := [nodeRow 0 3,nodeRow 0 4]
def closeTag : Row×ℕ := closeRow 3

theorem closePacket : CrossingPacket closeTail closeTag := by
  refine ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide),?_,⟨[nodeRow 0 4],rfl⟩,by decide,by decide,?_,by decide⟩
  · intro t m
    simp [closeTail] at m
    rcases m with rfl|rfl <;> exact leafHigh_leaf (by decide)
  · exact ⟨3,by decide,by decide⟩

theorem close_template {H : Pat} (h : Valid H) : inflate H (closeTail++[closeTag])=close H := by
  rw [close_block]
  have l := h.base_len
  change H++Lift (H.length-2) (block 3)=H++block (off H)
  unfold Lift
  rw [block_shift (show 3≤3 from le_rfl),show 3+(H.length-2)=off H by unfold off;omega]

theorem preClose_template_valid {H A : Pat} (h : Valid H) (a : PrefixBody A) :
    inflate H (prePacket A closeTail closeTag)=close (inflate H A) := by
  unfold prePacket
  rw [inflate_assoc h,close_template (inflate_valid h a.valid)]

/-- Unconditional rank construction on an entire transfinite
subfamily: any stable ranked native-only controlled segment,
repeated with a genuine crossing close, over an arbitrary stable
ranked flat-any host. Every child is proved ranked by induction. -/
theorem nativePreClose_iter {H A : Pat} {k : ℕ} (f : FlatAny H k) (sh : Stable H)
    (a : PrefixBody A) (na : NativeOnly A) {b α : O}
    (hb : HasRankRaw H b) (ha : HasRankRaw (base++A) α) (n : ℕ) :
    (∃ j:ℕ,FlatAny (packetIter H (prePacket A closeTail closeTag) n) j) ∧
      Ranked (packetIter H (prePacket A closeTail closeTag) n) := by
  have v := prePacket_valid a closePacket
  have st := prePacket_stable a closePacket
  induction n with
  | zero=>exact ⟨⟨k,f⟩,⟨b,hb⟩⟩
  | succ n ih=>
    obtain ⟨⟨j,g⟩,⟨x,r⟩⟩ := ih
    have ss := packetIter_stable f.valid sh v st n
    have g' := native_append_flat g ss A a.valid a.stable na
    have v' := inflate_valid g.valid a.valid
    have s' : Stable (inflate (packetIter H (prePacket A closeTail closeTag) n) A) := stable_after_copy a.valid a.stable g.valid.starts ss
    have r' := controlled_attach g.valid ss a r ha
    rw [packetIter,preClose_template_valid g.valid a]
    exact ⟨⟨_,flatAny_close v' ((canon_fixed s').symm ▸ g')⟩,⟨_,close_rank_any v' ((canon_fixed s').symm ▸ g') ((canon_fixed s').symm ▸ r')⟩⟩

theorem nativePreClose_rank {H A : Pat} {k : ℕ} (f : FlatAny H k) (sh : Stable H)
    (a : PrefixBody A) (na : NativeOnly A) {b α : O}
    (hb : HasRankRaw H b) (ha : HasRankRaw (base++A) α) :
    HasRankRaw (packetOmega H (prePacket A closeTail closeTag)) (b+max 1 α*ω) := by
  let B := prePacket A closeTail closeTag
  have v := prePacket_valid a closePacket
  have pos : 0<B.length := by simp [B,prePacket,closeTail,closeTag,Lift]
  choose g hg using fun n:ℕ=>(nativePreClose_iter f sh a na hb ha (2^(n+1))).2
  have r : HasRankRaw (packetOmega H B) (⨆ n,g n) :=
    .lim g _ (packetOmega_case f.valid v) (packetOmega_child f.valid v pos) hg
  obtain ⟨c,γ,hc,hγ,eq⟩ := prePacketOmega_ranked_exact f.valid a closePacket r
  rw [canon_fixed sh] at hc
  rw [eq,hasRankRaw_unique hc hb,hasRankRaw_unique hγ ha] at r
  exact r

#print axioms native_append_flat
#print axioms controlled_attach
#print axioms nativePreClose_iter
#print axioms nativePreClose_rank
end LogicUnity.CrossRepo.DotCrossRootTransfinitePacket

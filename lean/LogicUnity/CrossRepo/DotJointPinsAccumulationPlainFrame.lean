import LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPlainFrame
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h b v : Ω}

/-- All strict ancestral roots reaching this cut are ordinary and
incoming-free. The statement is independent of nesting depth. -/
structure PlainAnchor (d p t δ : Ω) : Prop where
  row : RowGuard d p t δ
  no_incoming : ¬IncomingPin d p

def PlainPrior (d r t δ : Ω) : Prop :=
  ∀ b, d < b → b < r → Reach b r → PlainAnchor d b t δ

theorem PlainAnchor.source {z₀ : Ω} (P : PlainAnchor d b t δ) : SourceRow z₀ d b t δ := by
  intro n x y i e V si by' yt R Md
  obtain ⟨M, F⟩ := P.row e V si by' yt R Md
  exact .inl ⟨⟨M, fun _ H => (P.no_incoming ⟨_,H⟩).elim⟩, F⟩

theorem PlainPrior.base (PB : ThinProtectedBelow (o) d r t δ) : PlainPrior d r t δ := by
  intro b db br R
  exact (lt_irrefl r (PB.closed db br R)).elim

theorem PlainPrior.extend (P : PocketBelow d r s h δ) (R : Reach r s)
    (Pr : PlainPrior d r t δ) (A : PlainAnchor d r t δ) : PlainPrior d s t δ := by
  intro b db bs B
  rcases lt_trichotomy b r with br | E | rb
  · exact Pr _ db br (B.lower br.le P.low.le)
  · exact E.symm ▸ A
  exact (lt_irrefl s (P.closed rb bs B)).elim

theorem PlainPrior.source_rows (P : PlainPrior d r t δ) :
    SourceRowsBefore (o) d r t δ := by
  intro b br M R
  exact (P _ M.choose_spec.1 br R).source

include hreg in
theorem plain_root_has_no_outpin (U : QuietObstruction q d t δ)
    (dr : d < r) (A : PlainAnchor d r t δ) (rv : r < v) (vh : v < h)
    (H : h ≤ t) (R : Reach r v) : ¬PinnedFrom d r v := by
  intro Pin
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  have P := pin_shorten_to_successor Pin.pin.choose_spec K
  have ht := (le_of_not_gt (K.2 vh)).trans H
  have Md : Marked (Response 1 (cons r (fun _ => k)) (cons v (fun _ => k)) E E) k d d := by
    classical
    refine ⟨{d}, fun z m => ?_, fun _ _ V I => (V.fix _ (I (by simp)) dr).ge⟩
    obtain rfl := Finset.mem_singleton.mp m
    exact dr.trans (rv.trans K.lt)
  have X := A.row P (ht.trans_lt U.base.bound) (i:=0) (by decide) rv.le (vh.le.trans H) R Md
  exact rv.ne (X.2 0 (by decide) le_rfl)

/- A new relative cut is incoming-free; a pin from a still earlier
root would trim to an incoming pin at the current enclosing root. -/
include hreg in
theorem frame_cut_no_incoming (U : QuietObstruction q d t δ)
    (dr : d < r) (A : PlainAnchor d r t δ) (P : PocketBelow d r s h δ)
    (H : h ≤ t) (R : Reach r s) (sh : s < h) : ¬IncomingPin d s := by
  rintro ⟨b,B⟩
  rcases lt_trichotomy b r with br | E | rb
  · exact A.no_incoming ⟨_,B.trim hreg br R⟩
  · exact plain_root_has_no_outpin hreg U dr A P.low sh H R (E ▸ B)
  exact lt_irrefl s (P.closed rb B.lt B.reach)

#print axioms PlainPrior.extend
#print axioms PlainPrior.source_rows
#print axioms frame_cut_no_incoming
end LogicUnity.CrossRepo.DotJointPinsAccumulationPlainFrame

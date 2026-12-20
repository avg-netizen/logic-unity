import LogicUnity.CrossRepo.JointPinsClosureLimitMotion

/-!
# The first failure of the region property at a common reach

Take the least common start above the initial region that is no
longer a region. Every earlier common start is a region. The next
nested interval construction excludes gaps, so these earlier
starts are cofinal below the selected point.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {i : ℕ}

structure FirstLimit (q d t c : Ω) : Prop where
  base : Region q t c
  limit : RegionLimit q d t c
  lt : d < t
  below : ∀ b, q < b → b < d → Reach b d → Region b t c

theorem MinimalMixed.first_limit (K : MinimalMixed t S)
    (T : Region q t S) (e : E n x y) (h : t < x n) (v : y n < S)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ d, FirstLimit q d t S ∧ d ≤ x i := by
  classical
  obtain ⟨b,L,w,_⟩ := K.limit hreg T e h v j g l u
  have b' := w.trans_lt (l.trans_le u)
  let A := {d | q < d ∧ Reach d t ∧ ¬Region d t S}
  have B : b ∈ A := ⟨L.1,(L.reach hreg b'.le).2,L.not_region hreg b' T.bound⟩
  obtain ⟨d,⟨a,R,D⟩,M⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨b,B⟩
  have k := le_of_not_gt (M _ B)
  have m := k.trans w
  have r := k.trans_lt b'
  have W (z) (p : q < z) (s : z < d) (j : Reach z d) : Region z t S :=
    Classical.byContradiction fun n => M _ ⟨p,E.comp j R,n⟩ s
  refine ⟨d,⟨T,⟨a,?_⟩,r,W⟩,m⟩
  intro z k
  let B := {w | ∃ c, w ≤ c ∧ c < d ∧ q ≤ c ∧ Region c t S}
  by_contra N
  have bad : ∃ w, w < d ∧ w ∉ B := by
    have lower (s) (V : Region s t S) (b : q ≤ s) (t' : s < d) :
        ∃ c, s < c ∧ c < d ∧ q ≤ c ∧ Region c t S := by
      obtain ⟨b',G,T',_⟩ := K.next hreg V e h v j (t'.trans_le m) l u
      have Y : b' ≤ d := le_of_not_gt fun x =>
        G.net.clear hreg t' x (Reach.lower R x.le G.high.le)
      exact ⟨b',G.low,Y.lt_of_ne (fun s => D (s ▸ T')),b.trans G.low.le,T'⟩
    refine ⟨z,k,?_⟩
    rintro ⟨b,hb,s,f,tt⟩
    obtain ⟨c,p,y,w,H⟩ := lower _ tt f s
    exact N ⟨c,hb.trans_lt p,y,w,H⟩
  obtain ⟨c,⟨t',J⟩,P⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | w < d ∧ w ∉ B} bad
  have G : q < c := lt_of_not_ge fun s => J ⟨q,s,a,le_rfl,T⟩
  have U : RegionLimit q c t S := by
    refine ⟨G,?_⟩
    intro b s
    have bB : b ∈ B := Classical.byContradiction fun h => P _ ⟨s.trans t',h⟩ s
    obtain ⟨f,L,H,U,V⟩ := bB
    obtain ⟨r,Y,Z,_⟩ := K.next hreg V e h v j (H.trans_le m) l u
    have r' : r ≤ d := le_of_not_gt fun x =>
      Y.net.clear hreg H x (Reach.lower R x.le Y.high.le)
    have V' := r'.lt_of_ne fun s => D (s ▸ Z)
    exact ⟨r,L.trans_lt Y.low,lt_of_not_ge fun s => J
      ⟨r,s,V',U.trans Y.low.le,Z⟩,U.trans Y.low.le,Z⟩
  have H := t'.trans r
  exact U.not_region hreg H T.bound (W c G t' ((U.reach hreg H.le).2.lower t'.le r.le))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.first_limit

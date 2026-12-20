import LogicUnity.CrossRepo.JointPinsClosureFiniteRestart

/-!
# The first common start beyond a family of restarts

Every class of common starts admitting a bounded restart
breaks before a high proper movement. The first start
outside the class is a limit of genuine regions and every
earlier common start belongs to the class.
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


variable {i : ℕ} {P : Ω → Prop}

structure FirstOutside (P : Ω → Prop) (q d t c : Ω) : Prop where
  base : Region q t c
  limit : RegionLimit q d t c
  lt : d < t
  outside : ¬P d
  below : ∀ b, q < b → b < d → Reach b d → P b

theorem MinimalMixed.outside (K : MinimalMixed t S)
    (inc : ∀ d, Region d t S → P d)
    (ext : ∀ d, P d → ∃ b, RestartRegion d b t S)
    (T : Region q t S) (e : E n x y) (h : t < x n) (v : y n < S)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ d, FirstOutside P q d t S ∧ d < x i ∧ ¬NearLayer d t := by
  classical
  obtain ⟨a,L,w,B'⟩ := K.limit hreg T e h v j g l u
  have a' := w.trans_lt (l.trans_le u)
  obtain ⟨s,_⟩ := K.lower hreg T e h v j g l u
  have Z := L.no_finite hreg a' T.bound e j w l s (h.trans_le (e.shape.le _ le_rfl))
  have f := w.lt_of_ne fun e => Z (NearLayer.of_le e.ge)
  let A := {d | q < d ∧ Reach d t ∧ ¬P d}
  have B : a ∈ A := by
    refine ⟨L.1,(L.reach hreg a'.le).2,?_⟩
    intro p
    obtain ⟨r,U⟩ := ext _ p
    obtain ⟨z,N,R,k⟩ := K.restart hreg U e h v j f l u
    exact N.low.not_ge (B' _ (L.1.trans N.low).le R k).le
  obtain ⟨d,⟨c,R,D⟩,M⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨a,B⟩
  have k := le_of_not_gt (M _ B)
  have m := k.trans w
  have r := k.trans_lt a'
  have W (z) (p : q < z) (s : z < d) (j : Reach z d) : P z :=
    Classical.byContradiction fun n => M _ ⟨p,E.comp j R,n⟩ s
  have X : ¬Region d t S := fun z => D (inc _ z)
  suffices F : RegionLimit q d t S from
    ⟨d,⟨T,F,r,D,W⟩,k.trans_lt f,fun U =>
      F.no_finite hreg r T.bound e j m l s (h.trans_le (e.shape.le _ le_rfl))
        (U.down (l.le.trans u))⟩
  refine ⟨c,?_⟩
  intro z k
  let B := {w | ∃ c, w ≤ c ∧ c < d ∧ q ≤ c ∧ Region c t S}
  by_contra N
  have bad : ∃ w, w < d ∧ w ∉ B := by
    have lower (s) (V : Region s t S) (b : q ≤ s) (t' : s < d) :
        ∃ c, s < c ∧ c < d ∧ q ≤ c ∧ Region c t S := by
      obtain ⟨b',G,T',_⟩ := K.next hreg V e h v j (t'.trans_le m) l u
      have Y : b' ≤ d := le_of_not_gt fun x =>
        G.net.clear hreg t' x (Reach.lower R x.le G.high.le)
      exact ⟨b',G.low,Y.lt_of_ne (fun s => X (s ▸ T')),b.trans G.low.le,T'⟩
    refine ⟨z,k,?_⟩
    rintro ⟨b,hb,s,f,tt⟩
    obtain ⟨c,p,y,w,H⟩ := lower _ tt f s
    exact N ⟨c,hb.trans_lt p,y,w,H⟩
  obtain ⟨c,⟨t',J⟩,P⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | w < d ∧ w ∉ B} bad
  have G : q < c := lt_of_not_ge fun s => J ⟨q,s,show q < d from by assumption,le_rfl,T⟩
  have U : RegionLimit q c t S := by
    refine ⟨G,?_⟩
    intro b s
    have bB : b ∈ B := Classical.byContradiction fun h => P _ ⟨s.trans t',h⟩ s
    obtain ⟨f,L,H,U,V⟩ := bB
    obtain ⟨r,Y,Z,_⟩ := K.next hreg V e h v j (H.trans_le m) l u
    have r' : r ≤ d := le_of_not_gt fun x =>
      Y.net.clear hreg H x (Reach.lower R x.le Y.high.le)
    have V' := r'.lt_of_ne fun s => X (s ▸ Z)
    exact ⟨r,L.trans_lt Y.low,lt_of_not_ge fun s => J
      ⟨r,s,V',U.trans Y.low.le,Z⟩,U.trans Y.low.le,Z⟩
  have H := t'.trans r
  obtain ⟨b,W'⟩ := ext _ (W c G t' ((U.reach hreg H.le).2.lower t'.le r.le))
  obtain ⟨z,N,Y,_⟩ := K.restart hreg W' e h v j (t'.trans_le m) l u
  have z' : z ≤ d := le_of_not_gt fun x =>
    N.net.clear hreg t' x (Reach.lower R x.le N.high.le)
  exact J ⟨z,N.low.le,z'.lt_of_ne (fun s => X (s ▸ Y)),(G.trans N.low).le,Y⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.outside

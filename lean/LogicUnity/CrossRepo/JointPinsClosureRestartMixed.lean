import LogicUnity.CrossRepo.JointPinsClosureRestartRestore

/-!
# New common starts after bounded exceptions

At a least mixed upper endpoint every high proper move
forces a genuine region strictly above the restart cut and
strictly below the moved output.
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


variable {r : Ω} {i : ℕ}

include hreg in
theorem RestartRegion.at_level (T : RestartRegion q r t c) (s : r < a) (K : PrefixLevel q a) (v : a ≤ t)
    (B : ¬FixedBetween q a c)
    (M : ∀ z, r < z → z < a → PrefixLevel q z → FixedBetween q z c) :
    ∃ d, RestartChild q r d a t c ∧ ¬FixedBetween d a c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  unfold FixedBetween at B
  push Not at B
  obtain ⟨n,x,y,e,l,b,i,j,g,k,u⟩ := B
  have h := (e.shape.le _ j.le).lt_of_ne u
  have Y := T.pin K v e b j g k ((s.trans l).trans_le (e.shape.le _ le_rfl))
  have p' := lt_of_not_ge fun z => u (T.quiet _ _ _ e (s.trans l) b i j g z)
  have r' := h.trans_le Y
  have U : Age q (x i) a := age_no_level hreg g k (by
    intro z p s J
    exact u (M _ (p'.trans_le p) s J _ _ _ e (s.trans l) b i j g p))
  obtain ⟨d,z,w,R,N⟩ := first_age hreg U
  have cm := w.trans_lt r'
  have cuts : r < d := lt_of_not_ge fun z => s.not_ge (T.start.blocks R z)
  have G : ¬PrefixLevel q d := fun P => cm.not_ge (P.blocks R le_rfl)
  have I : ¬Step d := by
    rintro ⟨s,p⟩
    rcases (p.le_of_lt z).eq_or_lt with rfl|f
    · exact G ((PrefixLevel.base _).next p)
    obtain ⟨V,J,L,A⟩ := N _ f p.lt
    exact G ((show PrefixLevel q s from le_antisymm (p.le_of_lt L) J ▸ A).next p)
  have D : LevelNet q d c := by
    intro x p
    obtain ⟨y,f⟩ := exists_covBy_of_noMaxOrder (max x r)
    have F := le_of_not_gt (f.2 (max_lt p cuts))
    have X := max_lt_iff.mp f.lt
    obtain ⟨s,U,W,A⟩ := N _ (T.lower.trans_lt X.2) (F.lt_of_ne fun h => I ⟨_,h ▸ f⟩)
    have s' := X.2.trans_le U
    exact ⟨s,X.1.le.trans U,T.lower.trans_lt s',W,A,M _ s' (W.trans cm) A⟩
  have H : RestartChild q r d a t c := ⟨T,cuts,z,cm,v,D,K,R⟩
  have o' := w.lt_of_ne fun eq =>
    u (eq.symm.trans ((H.fixed_iff hreg e b j).mp eq.symm).symm)
  exact ⟨d,H,fun J => u (J _ _ _ e l b i j o' k)⟩

theorem RestartRegion.child (T : RestartRegion q r t S) (D : ¬FixedBetween q t S) : ∃ d a, RestartChild q r d a t S ∧ Mixed d a S := by
  classical
  let W := {z | r < z ∧ PrefixLevel q z ∧ ¬FixedBetween q z S}
  have top : t ∈ W := ⟨T.upper,T.level hreg,D⟩
  obtain ⟨a,⟨s,L,B⟩,J⟩ := (@wellFounded_lt Ω _ _).has_min W ⟨_,top⟩
  have k := le_of_not_gt (J _ top)
  obtain ⟨d,N,K⟩ := T.at_level hreg s L k B (by
    intro r g l v
    exact Classical.byContradiction fun h => J _ ⟨g,v,h⟩ l)
  exact ⟨d,a,N,N.child hreg,K⟩

theorem MinimalMixed.restart (K : MinimalMixed t S)
    (T : RestartRegion q r t S) (e : E n x y) (h : t < x n) (v : y n < S)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ d, RestartChild q r d t t S ∧ Region d t S ∧ d < x i := by
  have M : ¬FixedBetween q t S := fun D =>
    l.ne (D _ _ _ e h v _ j g (l.le.trans u))
  obtain ⟨d,a,N,Y⟩ := T.child hreg M
  have eq := N.sub.eq_or_lt.resolve_right fun s => K _ s d Y
  subst a
  refine ⟨d,N,Y.1,?_⟩
  rcases lt_trichotomy (x i) d with z|z|z
  · obtain ⟨a,k,_,m,_,D⟩ := N.net _ z
    exact (l.ne (D _ _ _ e ((m.trans N.high).trans h) v _ j g k)).elim
  · exact (l.ne (z.trans ((N.fixed_iff hreg e v j).mp z).symm)).elim
  exact z

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.restart

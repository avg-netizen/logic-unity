import LogicUnity.CrossRepo.JointPinsClosureFirstOutside

/-!
# A first common start with no finite bound on motion inputs

If stage one is below the core limit, there must be a
limiting start with motions beyond each finite succession.
All earlier common starts in the interval are rigid and
their own motion inputs have finite bounds.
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


variable {r : Ω}

theorem Region.restart (T : Region q t c) : RestartRegion q q t c :=
  ⟨T.lt,le_rfl,T.lt,PrefixLevel.base _,fun _ _ _ _ _ _ _ _ h l => (h.not_ge l).elim,
    T.bound,T.top,T.proper,fun _ _ _ e k _ j g u _ => T.fixed _ _ _ e k _ j g u,T.out⟩

def Capped (t d : Ω) := Region d t S ∨ ∃ q b, FiniteCap hreg q d b t

theorem Capped.restart (H : Capped hreg t d) : ∃ b, RestartRegion d b t S := by
  rcases H with H|⟨q,b,L⟩
  exacts [⟨_,H.restart⟩,⟨_,L.restart hreg⟩]

theorem Capped.rigid (H : Capped hreg t d) : InputRigid (o) d := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases H with T|⟨q,b,L⟩
  · intro a b M
    obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder d
    have h := (le_of_not_gt (w.2 T.lt)).trans_lt T.bound
    obtain ⟨f,V,K⟩ := T.fixed _ _ _ (M.trim w).2 h 1 (by decide) le_rfl T.lt.le
      {d} (by change ∀ z ∈ ({d} : Finset Ω), z < p; simpa using w.lt)
    exact M.1.ne ((V.pin 1 (by decide) (Finset.mem_singleton_self d)).symm.trans
      (K d (Finset.mem_singleton_self d) le_rfl))
  exact (L.long hreg).1

theorem Capped.finite (H : Capped hreg t d) (M : Motion (o) a d r) (l : r ≤ t) :
    FiniteLayer d r := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases H with T|⟨q,b,L⟩
  · obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder r
    have h := l.trans_lt T.bound
    have s := (le_of_not_gt (w.2 h)).lt_of_ne fun e =>
      JointPinsStageTwoTest.stageOne_not_covBy hreg _ (e ▸ w)
    exact (lt_irrefl d (T.over (M.trim w).2 s (i:=1) (by decide) M.1 l)).elim
  exact L.band.lower M.1.le (L.cap _ _ M l).le

structure UnboundedStart (q d t : Ω) : Prop extends FirstOutside (Capped hreg t) q d t S where
  far : ¬NearLayer d t

theorem UnboundedStart.moves (U : UnboundedStart hreg q d t) (K : FiniteLayer d b) :
    ∃ a r, Motion (o) a d r ∧ b < r ∧ r ≤ t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder b
  by_contra! N
  exact U.outside (.inr ⟨q,p,U.base,U.limit,K.le.trans_lt w.lt,K.next w,U.far,
    fun a r M l => lt_of_not_ge fun k => (N _ _ M (w.lt.trans_le k)).not_ge l⟩)

theorem unbounded_in_gap (gap : S < C) :
    ∃ q d t, MinimalMixed t S ∧ UnboundedStart hreg q d t ∧ ¬FixedBetween d t S := by
  obtain ⟨q,t,M,K⟩ := least_mixed hreg gap
  obtain ⟨n,x,y,i,e,h,v,j,g,l,u⟩ := M.witness
  obtain ⟨d,U,f,N⟩ := K.outside hreg (P:=Capped hreg t) (fun _ T => .inl T)
    (fun _ H => H.restart hreg) M.1 e h v j g l u
  exact ⟨q,d,t,K,⟨U,N⟩,fun D => l.ne (D _ _ _ e h v i j f (l.le.trans u))⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.UnboundedStart.moves
#print axioms LogicUnity.CrossRepo.JointPinsClosure.unbounded_in_gap

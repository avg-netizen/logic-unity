import LogicUnity.CrossRepo.JointPinsClosureInputLower

/-!
# Copying the first input limit and its successor in one response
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

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

theorem QuietObstruction.next (U : QuietObstruction q d t δ)
    (H : AnyMotion (o) d v) (G : v ≤ t) (X : ¬Step v) (K : v ⋖ k) : Reach v k := by
  have L := U.limit.flat G U.base.bound (U.quiet_at hreg H.choose_spec G)
  have h := H.choose_spec.1
  have T := (U.limit.reach hreg U.lt.le).2.lower h.le G
  exact (next_iff K).mpr (L.recurrent_of_limit h T X)

theorem FirstInput.pair (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : FirstInput (o) d b j) (B : j < t) (K : j ⋖ k)
    (G : b < v) (H : v < j) (X : ¬Step v) (W : v ⋖ w) (Y : DirectPin b v w)
    (L : ∀ z ∈ F, z ≤ k) (I : ∀ z ∈ F, z < j → z < v)
    (A : ∀ z < j, f z = z) (T : f j = v) (V : f k = w) : PosCopy j j F f := by
  classical
  have d' := D.moves.choose_spec.1
  have b' := D.limit.lt
  have h := d'.trans b'
  have g := d'.trans G
  have kw := (le_of_not_gt (W.2 H)).lt_of_ne fun e => D.limit.no_step ⟨_,e ▸ W⟩
  have k' := le_of_not_gt (K.2 B)
  have L' (z) (m : z ∈ F) (a : z < k) : f z < w := by
    rcases (K.le_of_lt a).eq_or_lt with rfl|a
    exacts [T.trans_lt W.lt,(A _ a).trans_lt ((I _ m a).trans W.lt)]
  have O : OrderOn F f := by
    intro a m c l r
    rcases (L _ l).eq_or_lt with rfl|s
    · exact (L' _ m r).trans_eq V.symm
    have e := r.trans_le (K.le_of_lt s)
    refine (A _ e).trans_lt ?_
    rcases (K.le_of_lt s).eq_or_lt with rfl|s
    exacts [(I _ m e).trans_eq T.symm,r.trans_eq (A _ s).symm]
  have S' (z) (p : z ≤ b) (a) (m : a ∈ F) (r : z ≤ a) : z ≤ f a := by
    rcases (L _ m).eq_or_lt with rfl|l
    · exact (p.trans (G.trans W.lt).le).trans_eq V.symm
    rcases (K.le_of_lt l).eq_or_lt with rfl|l
    exacts [(p.trans G.le).trans_eq T.symm,r.trans_eq (A _ l).symm]
  refine ⟨O,fun _ _ a => A _ a,?_,?_⟩
  · intro z m
    rcases (L _ m).eq_or_lt with rfl|r
    exacts [V.trans_lt kw,(L' _ m r).trans kw]
  have M := D.active hreg U J B.le
  have R := QuietObstruction.next hreg U M B.le D.limit.no_step K
  have N := Y.active hreg D.moves G
  have W' := kw.le.trans B.le
  have Z := QuietObstruction.next hreg U N (H.le.trans B.le) X W
  have P := QuietObstruction.direct hreg U (N.choose_spec.trim W) W'
  have C' := U.limit.flat B.le U.base.bound (U.quiet_at hreg M.choose_spec B.le)
  have E' := (U.limit.reach hreg U.lt.le).2.lower h.le B.le
  intro n x y e m
  have u := L _ (m _ le_rfl).2
  rcases u.eq_or_lt with u|u
  case inr =>
    let F' := F.filter (· ≤ j)
    have E₁ (z) (a : z ∈ F') := (Finset.mem_filter.mp a).2
    have E₂ (z) (a : z ∈ F') (q : z < j) := I _ (Finset.mem_filter.mp a).1 q
    have P' := C'.down E' E₁ E₂ g.le H
    have mm (i) (s : i ≤ n) : x i ∈ F' ∧ y i ∈ F' := by
      have p := s.eq_or_lt.elim (fun t => (congrArg y t).le)
        (fun t => (e.shape.right _ _ t le_rfl).le)
      have l := p.trans (K.le_of_lt u)
      exact ⟨Finset.mem_filter.mpr ⟨(m _ s).1,(e.shape.le _ s).trans l⟩,
        Finset.mem_filter.mpr ⟨(m _ s).2,l⟩⟩
    have l (z) (a : z ∈ F') : Function.update id j v z = f z := by
      rcases (E₁ _ a).eq_or_lt with rfl|s
      exacts [(Function.update_self ..).trans T.symm,(Function.update_of_ne s.ne _ _).trans (A _ s).symm]
    exact (P'.keep _ _ _ e mm).congr (fun _ s => l _ (mm _ s).1) (fun _ s => l _ (mm _ s).2)
  have K' : j ⋖ y n := u.symm ▸ K
  have V' := (congrArg f u).trans V
  by_cases X' : ∃ i < n, y i = j
  · obtain ⟨i,s,r⟩ := X'
    have T' := (congrArg f r).trans T
    have WK : f (y i) ⋖ f (y n) := by rwa [T',V']
    rcases D.cases hreg U J B.le e (u.trans_lt (k'.trans_lt U.base.bound)) s r K'
      with a|a|a
    · exact a.copy s e m O (fun _ _ p => A _ (p.trans_lt h)) (S' _ d'.le) WK (by rwa [T',V'])
    · exact a.copy s e m O (fun _ _ p => A _ (p.trans_lt b')) (S' _ le_rfl) WK (by rwa [T',V'])
    exact (E.refl (image_shape e.shape O m).left).congr (fun _ _ => rfl)
      (fun _ s => congrArg f (a _ s))
  refine C'.drop_pair E' e m O K' (u.symm ▸ R) (by rwa [T,V'])
    (g.le.trans_eq T.symm) (V'.le.trans ((kw.trans K.lt).le.trans_eq u.symm))
    (fun _ a s => ⟨A _ s,(I _ a s).trans_eq T.symm⟩) ?_
  intro i s
  exact (K'.le_of_lt (e.shape.right _ _ s le_rfl)).lt_of_ne fun v => X' ⟨_,s,v⟩

#print axioms QuietObstruction.next
#print axioms FirstInput.pair

end LogicUnity.CrossRepo.JointPinsClosure

import LogicUnity.CrossRepo.JointPinsClosureLimit

/-!
# A stage gap requires motion throughout a whole interval of levels

At the first least top `t` admitting a motion up to or beyond its next
limit `a`, every mixed row with a moving low pin has that pin in the
final age interval at `t`. The projection theorem applies there. One
pair of points moves at every roof in `(t,a]`. The simultaneous
projection also gives recurrence at `a`.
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


def Lasting (z t : Ω) : Prop :=
  ∃ a b p q, LevelBand t a ∧ a ≤ b ∧ EndAt p t ∧ Motion z b p q

theorem band_mixed (W : LevelBand t a) (e : E n x y) (h : a ≤ y n)
    {i : ℕ} (j : i < n) (v : x i < a) (d : x i < y i) :
    ∃ u ≤ t, Lasting (o) u := by
  have P : x i < t := by
    by_contra! b
    exact lt_irrefl _ (Level.above (W.all _ b v) e j.le d)
  obtain ⟨u,U,ut⟩ := endAt_of_le (W.all _ le_rfl W.low) P.le
  have V : ∃ z ≤ a, LevelBand u z := by
    rcases ut.eq_or_lt with rfl|l
    · exact ⟨a,le_rfl,W⟩
    obtain ⟨b,_,B⟩ := band_at hreg U.2.1
    rcases le_total b a with k|k
    · exact ⟨b,k,B⟩
    exact ⟨a,le_rfl,l.trans W.low,fun _ h r => B.all _ h (r.trans_le k),W.lim⟩
  obtain ⟨z,hz,B⟩ := V
  have M := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) d
  exact ⟨u,ut,z,y n,x i,y i,B,hz.trans h,U,M⟩

theorem limit_at_parameter (gap : S < C) :
    ∃ t a, EndAt (leastFailParam hreg gap) t ∧ a ≤ S ∧ LevelBand t a ∧
      ∃ u ≤ t, Lasting (o) u := by
  let p := leastFailParam hreg gap
  obtain ⟨t,T⟩ := endpoint hreg (leastFailParam_lt_stageOne hreg gap)
  obtain ⟨a,d,W⟩ := band_at hreg T.2.1
  refine ⟨t,a,T,d,W,?_⟩
  by_contra! v
  have k : Quiet a C := by
    intro n x y e h _ i j b
    refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
    intro m
    obtain ⟨u,l,H⟩ := band_mixed hreg W e h j b m
    exact v _ l H
  have g := restart_limit W k (stageOne_E1_coreLimit_bot hreg)
    le_rfl (s:=1) le_rfl d (by intro i j; interval_cases i; rfl)
    (z:=fun _ => p) (by omega) (fun _ _ => T.1.trans_lt W.low)
  exact leastFailParam_not_E1 hreg gap
    (g.congr (fun i j => by interval_cases i <;> rfl)
      (fun i j => by interval_cases i <;> rfl))

theorem first_interval_of_lasting (H : Lasting (o) t)
    (J : ∀ u < t, ¬Lasting (o) u) : FirstInterval t := by
  obtain ⟨_,b,p,q,_,_,U,M⟩ := H
  intro n x y e h i j low d
  obtain ⟨u,V,l⟩ := endAt_of_le U.2.1 (d.le.trans low)
  rcases l.eq_or_lt with rfl|l
  · exact V
  obtain ⟨a,_,W⟩ := band_at hreg V.2.1
  have w : a ≤ p := by
    have v : u < p := lt_of_not_ge (fun b => l.not_ge (U.2.2 _ V.2.1 b))
    exact le_of_not_gt (fun r => (M.1.trans (M.end_lt U)).not_ge
      (U.2.2 _ (W.all _ v.le r) le_rfl))
  have N := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) d
  exact (J u l ⟨a,_,_,_,W,(w.trans (U.1.trans h.le)),V,N⟩).elim

theorem first_lasting (gap : S < C) :
    ∃ t a p q, t ≤ (Classical.choose (endpoint hreg
      (leastFailParam_lt_stageOne hreg gap))) ∧ LevelBand t a ∧ FirstInterval t ∧
      EndAt p t ∧ q < t ∧ (∀ b, t < b → b ≤ a → Motion (o) b p q) := by
  obtain ⟨d,_,T,_,_,u,ud,V⟩ := limit_at_parameter hreg gap
  obtain ⟨t,H,K⟩ := (@wellFounded_lt Ω _ _).has_min {x | Lasting (o) x} ⟨u,V⟩
  have I := first_interval_of_lasting hreg H (fun v b w => K _ w b)
  obtain ⟨a,b,p,q,W,w,U,M⟩ := H
  have ql := M.end_lt U
  refine ⟨t,a,p,q,((le_of_not_gt (K u V)).trans ud).trans_eq
    (T.unique (Classical.choose_spec (endpoint hreg (leastFailParam_lt_stageOne hreg gap)))),
    W,I,U,ql,?_⟩
  intro z v r
  exact project_motion hreg U.2.1 I M ql.le v (r.trans w)
    (fun _ j k => W.all _ j.le (k.trans_le r))

include hreg in
theorem band_repeat (W : LevelBand t a) (I : FirstInterval t) : Recurrent a := by
  classical
  intro F low
  obtain ⟨d,v,u,_,k⟩ := W.guard F
  obtain ⟨b,ba,db⟩ := W.lim _ v
  have m (x) (j : x ∈ F) := (k _ j (low _ j)).trans_lt db
  refine ⟨b,ba,m,?_⟩
  intro n x y R
  obtain ⟨e,X,Y,mem,_⟩ := R
  have l := W.all _ le_rfl W.low
  have ex : ∃ i, t < y i := ⟨n,W.low.trans_eq Y.symm⟩
  let j := Nat.find ex
  have jn : j ≤ n := Nat.find_min' ex (W.low.trans_eq Y.symm)
  have init (i) (d : i < j) : y i ≤ t := le_of_not_gt (Nat.find_min ex d)
  have big (i) (k : j ≤ i) (s : i ≤ n) : t < y i := by
    have tj : t < y j := Nat.find_spec ex
    rcases k.eq_or_lt with rfl|h
    · exact tj
    exact tj.trans (e.shape.right _ _ h s)
  have same (i) (r : j ≤ i) (s : i < n) : x i = y i := by
    have p := Level.above l e s.le (big i r s.le)
    have g := W.all _ p.le (low _ (mem i s).1)
    exact (e.shape.le _ s.le).eq_or_lt.resolve_right fun d => lt_irrefl _
      (Level.above g e s.le d)
  let z := Function.update y n b
  have bz : z n = b := Function.update_self ..
  have high : HighList t j n z := by
    constructor
    · intro i r h
      rcases h.eq_or_lt with rfl|h
      · exact u.trans_lt (db.trans_eq bz.symm)
      exact (big i r h.le).trans_eq (Function.update_of_ne h.ne _ _).symm
    intro i r _ h s
    rw [show z i = y i from Function.update_of_ne (h.trans_le s).ne _ _]
    rcases s.eq_or_lt with rfl|s
    · exact (m _ (mem i h).2).trans_eq bz.symm
    exact (e.shape.right _ _ h s.le).trans_eq (Function.update_of_ne s.ne _ _).symm
  have g := project_tail hreg l I e jn init high
    (bz.le.trans (ba.le.trans_eq Y.symm)) (fun x i h => W.all x i.le ((h.trans_eq bz).trans ba))
  refine g.congr ?_ ?_
  · intro i r
    rcases r.eq_or_lt with rfl|r
    · simp [tailAt,jn.not_gt,bz]
    rcases lt_or_ge i j with s|s
    · simp [tailAt,s,r.ne]
    simp [tailAt,z,s.not_gt,r.ne,same _ s r]
  intro i r
  rcases r.eq_or_lt with rfl|r
  · simp [tailAt,jn.not_gt,bz]
  rcases lt_or_ge i j with s|s
  · simp [tailAt,s,r.ne]
  simp [tailAt,z,s.not_gt,r.ne]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.limit_at_parameter
#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_lasting
#print axioms LogicUnity.CrossRepo.JointPinsClosure.band_repeat


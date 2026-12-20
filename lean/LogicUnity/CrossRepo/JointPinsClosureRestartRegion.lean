import LogicUnity.CrossRepo.JointPinsClosureTwoRestart

/-!
# Restarting a region above a bounded interval of exceptions

Keep the original starting parameter but require fixing only
for rows whose terminal input is above a specified relative
level. At the first limiting start the second successor is such
a level. The initial reach and its upper bound stay unchanged.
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


variable {i : ℕ} {r : Ω}

structure RestartRegion (q r t c : Ω) : Prop where
  lt : q < t
  lower : q ≤ r
  upper : r < t
  start : PrefixLevel q r
  quiet : FixedBetween q r c
  bound : t < c
  top : IsGreatest {z | Reach q z} t
  proper : ∀ n (x y : ℕ → Ω), E n x y → y n < c →
    ∀ i < n, q ≤ x i → x i ≤ t → y i ≤ t
  fixed : ∀ n (x y : ℕ → Ω), E n x y → y n < c →
    ∀ i < n, q ≤ y i → y i ≤ t → r < y n → FixThrough q n x y
  out : ∃ A, Exterior q t c A

theorem RestartRegion.over (H : RestartRegion q r t c) (e : E n x y) (b : y n < c)
    (j : i < n) (g : q < y i) (u : y i ≤ t) (k : r < y n) : q < x i := by
  classical
  obtain ⟨f,K,M⟩ := H.fixed _ _ _ e b _ j g.le u k {q,y i} (by
    intro z k
    have s := e.shape.right _ _ j le_rfl
    simp only [Finset.mem_insert,Finset.mem_singleton] at k
    rcases k with rfl|k
    exacts [g.trans s,k.trans_lt s])
  exact (M q (by simp) le_rfl).ge.trans_lt
    ((K.mono _ (by simp) _ (by simp) g).trans_eq (K.pin _ j.le (by simp)))

theorem RestartRegion.level (H : RestartRegion q r t S) : PrefixLevel q t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a,w⟩ := exists_covBy_of_noMaxOrder t
  have l := (le_of_not_gt (w.2 H.bound)).lt_of_ne
    (fun e => JointPinsStageTwoTest.stageOne_not_covBy hreg t (e ▸ w))
  obtain ⟨_,_,J⟩ := H.out
  exact (prefix_level_iff H.lt w).mpr fun e =>
    (lt_irrefl q) ((J _ _ _ e l H.lt le_rfl w.lt).2.1 0 (by decide))

theorem TwoSteps.restart (L : TwoSteps q d p b t S) : RestartRegion d b t S := by
  classical
  have g := L.limit.1
  have h := (L.band hreg).le
  have k := L.bound hreg
  obtain ⟨A,J⟩ := L.base.out
  refine ⟨L.lt,h,k,((PrefixLevel.base _).next L.one).next L.two,?_,
    L.base.bound,⟨L.high hreg,?_⟩,?_,?_,insert q A,?_,?_⟩
  · intro n x y e u v i j a l
    exact L.hold hreg e v (u.trans_le (e.shape.le _ le_rfl)) j ((L.band hreg).lower a.le l)
  · intro z m
    exact L.base.top.2 (JointPinsCoreHardWalls.reach_trans
      (Reach.lower L.base.top.1 g.le L.lt.le) m)
  · intro n x y e v i j l
    exact L.base.proper _ _ _ e v _ j (g.le.trans l)
  · intro n x y e v i j l u z F low
    rcases le_or_gt b (y i) with b'|b'
    · obtain ⟨f,H,V⟩ := L.through hreg _ _ _ e v i j b' u F low
      exact ⟨f,H,fun _ m w => V _ m (w.trans h)⟩
    have X := L.hold hreg e v z j
      ((L.long hreg).pass hreg e j ((L.band hreg).lower l b'.le))
    rcases l.eq_or_lt with Y|Y
    · exact L.limit.through L.lt.le _ _ _ e v i j Y.symm F low
    have W := le_antisymm (L.two.le_of_lt b') (le_of_not_gt (L.one.2 Y))
    have s := e.shape.right _ _ j le_rfl
    have T := row_system hreg e j ((botElem_le hreg _).trans_lt g)
      ((L.high hreg).lower (l.trans_eq X.symm) (X.le.trans u))
    obtain ⟨C',m',V⟩ := T.interior hreg (L.rigid hreg) b' z
    let U := insert q (F.filter (· < d))
    have W' : U.Nonempty := Finset.insert_nonempty _ _
    have m : U.max' W' < d := (Finset.mem_insert.mp (U.max'_mem W')).elim
      (fun a => a.trans_lt g) (fun r => (Finset.mem_filter.mp r).2)
    obtain ⟨r,a,f,_,R⟩ := L.limit.2 _ m
    let G := insert (y i) (insert d (C' ∪ F))
    have M : F ⊆ G := fun _ m => by simp [G,m]
    have D : d ∈ G := by simp [G]
    have P : y i ∈ G := by simp [G]
    obtain ⟨f,H,K⟩ := R.fixed _ _ _ e v i j (f.le.trans l) u G (by
      intro a m
      simp only [G,Finset.mem_insert,Finset.mem_union] at m
      rcases m with rfl|rfl|m|m
      exacts [s,Y.trans s,m' _ m,low _ m])
    have fx := (H.pin _ j.le P).trans X
    have fd := le_antisymm (L.one.le_of_lt ((H.mono _ D _ P Y).trans_eq (fx.trans W)))
      (V _ _ H (fun _ m => by simp [G,m]))
    have U' : PosCopy (x n) (x 0) G f := ⟨H.mono,H.fix,H.bound,H.keep⟩
    have N := U'.restrict M
    refine ⟨f,⟨N.mono,N.fix,fun _ k v => H.pin _ k (M v),N.bound,N.keep⟩,?_⟩
    intro w k t
    rcases t.eq_or_lt with rfl|t
    · exact fd
    exact K _ (M k) ((U.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨k,t⟩))).trans a.le)
  · intro z m
    exact (Finset.mem_insert.mp m).elim (fun u => u.le.trans g.le) (fun v => (J.1 _ v).trans g.le)
  intro n x y e v h z s
  obtain ⟨n',l,V⟩ := J.2 _ _ _ e v (g.trans h) z s
  refine ⟨n',fun _ m => (l _ m).trans g,?_⟩
  intro F a f Z m K _ _ j
  have Q := Z (Finset.mem_insert_self _ _)
  exact V _ _ _ (fun _ z => Z (Finset.mem_insert_of_mem z)) m
    ⟨K.mono,fun _ m h => K.fix _ m (h.trans g),K.bound,K.keep⟩ Q (K.fix _ Q g) j

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TwoSteps.restart

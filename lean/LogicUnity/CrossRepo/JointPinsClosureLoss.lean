import LogicUnity.CrossRepo.JointPinsClosureLasting

/-!
# The first limit after a lasting motion

At the first level with a motion surviving to the next limit, that limit
reaches its immediate successor. This successor is itself a least top.
Responding to a still higher motion can therefore keep the image of the
limit at or above it. A second projection then forces a strictly smaller
output at the limit. In particular, the least moving output there loses
every such motion immediately after the new least top.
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


include hreg in
theorem band_step (W : LevelBand t a) (I : FirstInterval t) (w : a ⋖ b) :
    Reach a b ∧ Level b := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have r := (next_iff w).mpr (band_repeat hreg W I)
  refine ⟨r,?_⟩
  by_contra h
  obtain ⟨c,k⟩ := exists_covBy_of_noMaxOrder b
  have A : Age (o) b c := (age_iff hreg ((botElem_le hreg a).trans_lt w.lt) k.lt.le).mpr (by
    intro u l v
    exact le_of_not_gt (fun j => h (le_antisymm (k.le_of_lt j) v ▸ l)))
  obtain ⟨f,H,v⟩ := Level.response (W.all _ le_rfl W.low) A
    (W.low.trans (w.lt.trans k.lt)) (F:={a,b}) (by
      intro x m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact w.lt.trans k.lt
      rw [Finset.mem_singleton.mp m]; exact k.lt)
  have i : a ∈ ({a,b} : Finset Ω) := by simp
  have j : b ∈ ({a,b} : Finset Ω) := by simp
  have s := H.mono _ i _ j w.lt
  have l := W.all _ (v _ i W.low).le (s.trans_le (w.le_of_lt (H.bound _ j)))
  have g := H.keep _ _ _ r (fun _ _ => ⟨i,j⟩)
  exact lt_irrefl _ (Level.above l g le_rfl s)

theorem raise_motion (M : Motion d a p q) (R : Reach a b) : Motion d b p q := by
  have v := M.2.lift R
  have k := R.shape.le 0 le_rfl
  have g := v.weaken (e:=b) (c:=b) k le_rfl (by simp)
    (by
      intro i h
      rw [Function.update_of_ne h.ne]
      exact (M.2.shape.right _ _ h le_rfl).trans_le k)
    (.inl (by decide))
  refine ⟨M.1,g.congr ?_ ?_⟩ <;> intro i h <;>
    interval_cases i <;> simp [triple,cons]

/-- Every response carrying `t`, the new level `b`, and the reach from
`a` to `b` into an equally high segment keeps `a` at or above itself. -/
theorem bound_limit (W : LevelBand t a) (r : Reach a b) (v : a < b)
    {F : Finset Ω} {f : Ω → Ω} (h : PosCopy c p F f)
    (i : t ∈ F) (j : a ∈ F) (k : b ∈ F)
    (u : t ≤ f t) (w : b ≤ f b) : a ≤ f a := by
  have l := h.keep _ _ _ r (fun _ _ => ⟨j,k⟩)
  exact le_of_not_gt (fun m => lt_irrefl _
    (Level.above (W.all _ (u.trans (h.mono _ i _ j W.low).le) m) l le_rfl
      (m.trans (v.trans_le w))))

include hreg in
theorem move_limit_down (W : LevelBand t a) (I : FirstInterval t)
    (w : a ⋖ b) (d : b < c) (u : Motion (o) c p q) (low : q ≤ t) :
    ∃ r < p, Motion (o) a r p := by
  classical
  obtain ⟨R,L⟩ := band_step hreg W I w
  have lv := W.all _ le_rfl W.low
  have z := W.low.trans (w.lt.trans d)
  have P := I _ _ _ u.2 z 1 (by decide) low u.1
  have ma := project_motion hreg lv I u low W.low (w.lt.trans d).le
    (fun _ s g => W.all _ s.le g)
  obtain ⟨B,bB,lB,hB⟩ := L.test (z:=(o)) c
  let F := insert (o) (insert t (insert a (insert p (insert q B))))
  have ot : o < t := (u.lo.trans u.1).trans_le low
  have j : B ⊆ F := fun _ m => by simp [F,m]
  obtain ⟨f,H,fo,fq,ft⟩ := u.fixed hreg P z (F:=F) (by
    intro x m
    simp only [F,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m
    exacts [ot.trans z,z,w.lt.trans d,u.1.trans u.hi,u.hi,(lB _ m).trans_lt d])
  have aa : a ≤ f a := bound_limit W R w.lt H (by simp [F]) (by simp [F])
    (j bB) ft.symm.le (hB F j f H)
  have m := ma.map H (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F])
  rw [fo,fq] at m
  exact ⟨f p,m.1,project_motion hreg lv I m (u.1.le.trans low) W.low aa
    (fun _ s g => W.all _ s.le g)⟩

theorem exact_loss (gap : S < C) :
    ∃ p q t a b, p < q ∧ q < t ∧ LevelBand t a ∧ FirstInterval t ∧ a ⋖ b ∧
      b < S ∧ Reach a b ∧ Level b ∧
      (∀ c, t < c → (Motion (o) c p q ↔ c ≤ b)) ∧
      (∀ u ≤ t, ∀ c, b < c → ¬Motion (o) c p u) ∧
      (∀ r < p, ∀ u ≤ t, ¬Motion (o) a r u) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨t,a,x,y,_,W,I,_,s,H⟩ := first_lasting hreg gap
  obtain ⟨b,w⟩ := exists_covBy_of_noMaxOrder a
  obtain ⟨R,L⟩ := band_step hreg W I w
  have v : b < S := by
    obtain ⟨_,_,d⟩ := L
    exact leastTop_lt_stageOne hreg d
  obtain ⟨p,⟨q,l,M⟩,J⟩ := (@wellFounded_lt Ω _ _).has_min
    {p | ∃ q ≤ t, Motion (o) a p q} ⟨x,y,s.le,H a W.low le_rfl⟩
  have minP : ∀ r < p, ∀ u ≤ t, ¬Motion (o) a r u :=
    fun r m u i h => J r ⟨u,i,h⟩ m
  have loss (u) (i : u ≤ t) (c) (d : b < c) (m : Motion (o) c p u) : False := by
    obtain ⟨r,h,e⟩ := move_limit_down hreg W I w d m i
    exact minP r h p (m.1.le.trans i) e
  have L0 := W.all _ le_rfl W.low
  have z := I _ _ _ M.2 W.low 1 (by decide) l M.1
  refine ⟨p,q,t,a,b,M.1,M.end_lt z,W,I,w,v,R,L,?_,loss,minP⟩
  intro c h
  refine ⟨fun m => le_of_not_gt (fun g => loss q l c g m),?_⟩
  intro d
  rcases d.eq_or_lt with rfl|g
  · exact raise_motion M R
  exact project_motion hreg L0 I M l h (w.le_of_lt g)
    (fun _ m e => W.all _ m.le (e.trans_le (w.le_of_lt g)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.band_step
#print axioms LogicUnity.CrossRepo.JointPinsClosure.move_limit_down
#print axioms LogicUnity.CrossRepo.JointPinsClosure.exact_loss


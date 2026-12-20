import LogicUnity.CrossRepo.JointPinsClosureRelativeRestore

/-!
# The band test and controlled copies at a relative threshold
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

variable {z' r' w' : Ω}

theorem PreparedEnd.test (D : PreparedEnd hreg q d a p c t δ b w' r)
    {A' : Ω → Prop} (guard : EndGuard d a b c r A') :
    ∃ B : Finset Ω, (∀ z ∈ B, z ≤ c) ∧ ∀ F, B ⊆ F →
      ∀ u f, PosCopy u d F f → (f d = d ∨ a ≤ f d ∧ A' (f d)) → c ≤ f c := by
  classical
  obtain ⟨A,L,H⟩ := D.band.level
  obtain ⟨W,N,J⟩ := guard
  let B := insert d (insert b (insert r (insert c (W ∪ A))))
  have O : b ≤ c := (D.up hreg).le.trans (D.below hreg).le
  have T : ∀ z ∈ B, z ≤ c := by
    intro z j
    simp only [B,Finset.mem_insert,Finset.mem_union] at j
    rcases j with rfl|rfl|rfl|rfl|j|j
    exacts [D.motion.1.le.trans O,O,(D.below hreg).le,le_rfl,(N _ j).trans (D.below hreg).le,L _ j]
  refine ⟨B,T,?_⟩
  intro F Z u f P fd
  have Q := P.restrict Z
  have S' : A ⊆ B := fun _ m => by simp [B,m]
  rcases fd with h|h
  · refine H _ S' _ _ _ Q ?_
    intro z m l
    rcases l.eq_or_lt with rfl|l
    exacts [h,Q.fix _ m l]
  by_contra! k
  have C' : c ∈ B := by simp [B]
  have V (z) (m : z ∈ B) : f z ≤ c := (T _ m).eq_or_lt.elim
    (fun z => ((congrArg f z).trans_lt k).le)
    (fun z => ((Q.mono _ m _ C' z).trans k).le)
  have g := (J _ (fun _ m => by simp [B,m]) _ _ Q (.inr (V b (by simp [B])))).2 h.1 h.2
  have G := D.restore hreg Q (by simp [B]) (by simp [B]) g.le T V
  have K := H _ S' _ _ _ G
    (fun _ _ h => if_pos (h.trans (D.motion.1.le.trans (D.up hreg).le)))
  exact K.not_gt ((show restoreThrough r f c = f c from if_neg (D.below hreg).not_ge).trans_lt k)

theorem ControlledEnd.test (D : ControlledEnd hreg q d a p c t δ b w' r) : BandTest d a c :=
  by
    obtain ⟨B,N,H⟩ := (D.prepare hreg).test hreg (D.guard_for hreg (fun _ => True))
    exact ⟨B,N,fun F I u f P Q => H F I u f P (Q.imp_right fun h => ⟨h,trivial⟩)⟩

theorem RelativeEnd.test (D : RelativeEnd hreg q d a p c t δ z' r' b w' r) : BandTest d a c :=
  (D.control hreg).test hreg

theorem PreparedEnd.promote (D : PreparedEnd hreg q d a p c t δ b w' r)
    (e : E n x y) (v : y n < δ) (k : r < y n) (j : i < n)
    (g : a ≤ x i) (l : y i ≤ c) (T : FixThrough d n x y) : FixThrough a n x y := by
  classical
  have B := D.band
  have U := D.stuck
  intro F low
  let G := insert d (F.filter (· < a))
  have m : G.Nonempty := Finset.insert_nonempty _ _
  have h : G.max' m < a := (Finset.mem_insert.mp (G.max'_mem m)).elim
    (fun e => e.trans_lt D.first.1) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨b',g',w,C'⟩ := B.first.below _ h
  have x' := w.trans (g.trans_lt (e.shape.left _ _ j le_rfl))
  have M := JointPinsClosureStuckLimit.ProperCut.promote_quiet hreg C' U.toQuietBoundary
    (JointPinsClosureStuckLimit.ProperCut.restore_quiet hreg C' U
      ((e.shape.le _ le_rfl).trans v.le)) e v x' T
  have Q := D.mark hreg e k v j (D.first.1.le.trans (g.trans (e.shape.le _ j.le))) l
  obtain ⟨A,L,J⟩ := B.new_mark hreg U e j g l Q
  obtain ⟨R,P,I⟩ := D.guard
  let W := insert d (insert a (insert (y i) (F ∪ (A ∪ R))))
  have Z : F ⊆ W := fun _ j => by simp [W,j]
  have D0 : d ∈ W := by simp [W]
  have B0 : a ∈ W := by simp [W]
  have Y : y i ∈ W := by simp [W]
  obtain ⟨f,H,N⟩ := M W (by
    intro z m
    simp only [W,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|m|m|m
    exacts [D.motion.1.trans ((D.up hreg).trans k),(D.le hreg).trans_lt k,
      e.shape.right _ _ j le_rfl,low _ m,L _ m,(P _ m).trans_lt k])
  have V : PosCopy (x n) d W f :=
    ⟨H.mono,fun _ i t => N _ i (t.le.trans C'.low.le),H.bound,H.keep⟩
  have s := J _ _ H (fun _ i => by simp [W,i])
  have U' := g.trans (e.shape.le _ j.le)
  have T' : f a ≤ f (y i) := U'.eq_or_lt.elim (fun w => (congrArg f w).le)
    (fun w => (H.mono _ B0 _ Y w).le)
  have X := (I _ (fun _ m => by simp [W,m]) _ _ V
    (.inl ((T'.trans_eq (H.pin _ j.le Y)).trans ((e.shape.le _ j.le).trans l)))).1
      (N _ D0 C'.low.le)
  have V' := V.restrict Z
  refine ⟨f,⟨V'.mono,fun _ i => H.fix _ (Z i),fun _ k i => H.pin _ k (Z i),
    V'.bound,V'.keep⟩,?_⟩
  intro z i u
  rcases u.eq_or_lt with rfl|u
  · exact le_antisymm X s
  exact N _ (Z i) ((G.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨i,u⟩))).trans g'.le)

theorem ControlledEnd.promote (D : ControlledEnd hreg q d a p c t δ b w' r)
    (e : E n x y) (v : y n < δ) (k : r < y n) (j : i < n)
    (g : a ≤ x i) (l : y i ≤ c) (T : FixThrough d n x y) : FixThrough a n x y :=
  (D.prepare hreg).promote hreg e v k j g l T

theorem RelativeEnd.promote (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (e : E n x y) (v : y n < δ) (k : r < y n) (j : i < n)
    (g : a ≤ x i) (l : y i ≤ c) (T : FixThrough d n x y) : FixThrough a n x y :=
  (D.control hreg).promote hreg e v k j g l T

theorem PreparedEnd.proper (D : PreparedEnd hreg q d a p c t δ b w' r)
    (e : E n x y)
    (v : y n < δ) (j : i < n) (g : a ≤ x i) (l : x i ≤ c)
    (M : Marked (Response n x y E E) (y n) d d) : y i ≤ c := by
  classical
  have B := D.band
  have U := D.stuck
  by_contra! h
  have A := B.first.lt.le.trans g
  have above : r < x i := by
    by_contra! s
    have Y := (D.hold e ((D.below hreg).trans (h.trans (e.shape.right _ _ j le_rfl))) v j A s M).1
    exact h.not_ge (Y.ge.trans l)
  have u := U.base.proper _ _ _ e v _ j (U.limit.1.le.trans A) (l.trans B.high)
  obtain ⟨W,K,T⟩ := D.test hreg D.guard
  let F := insert d (insert c (insert (y i) W))
  have D : d ∈ F := by simp [F]
  have H : c ∈ F := by simp [F]
  have Y : y i ∈ F := by simp [F]
  have z := e.shape.right _ _ j le_rfl
  obtain ⟨f,V,P,fd⟩ := U.local_respond e v j (A.trans (e.shape.le _ j.le)) u M F (by
    intro x m
    simp only [F,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [A.trans_lt ((e.shape.le _ j.le).trans_lt z),h.trans z,z,(K _ m).trans_lt (h.trans z)])
  have R : Reach (f d) (f (y i)) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (A.trans (e.shape.le _ j.le)) u)
    (fun _ _ => ⟨D,Y⟩)
  rw [V.pin _ j.le Y] at R
  have W' : f d = d ∨ a ≤ f d := fd.eq_or_lt.elim (fun k => Or.inl k.symm)
    (fun k => Or.inr (le_of_not_gt fun l =>
      (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B.first U).zero _ k l (R.lower l.le g)))
  have c' := T F (fun _ i => by simp [F,i]) _ _ P
    (W'.imp_right fun m => ⟨m,_,above,R⟩)
  exact l.not_gt ((c'.trans_lt (P.mono _ H _ Y h)).trans_eq (V.pin _ j.le Y))


theorem ControlledEnd.proper (D : ControlledEnd hreg q d a p c t δ b w' r)
    (e : E n x y)
    (v : y n < δ) (j : i < n) (g : a ≤ x i) (l : x i ≤ c)
    (M : Marked (Response n x y E E) (y n) d d) : y i ≤ c :=
  (D.prepare hreg).proper hreg e v j g l M

theorem RelativeEnd.proper (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (e : E n x y)
    (v : y n < δ) (j : i < n) (g : a ≤ x i) (l : x i ≤ c)
    (M : Marked (Response n x y E E) (y n) d d) : y i ≤ c :=
  (D.control hreg).proper hreg e v j g l M

theorem PreparedEnd.response (D : PreparedEnd hreg q d a p c t δ b w' r)
    (e : E n x y) (k : c < y n) (v : y n < δ)
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c)
    (F : Finset Ω) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      f c = c ∧ (f d = d ∨ r < f d) := by
  classical
  have B := D.band
  have U := D.stuck
  have h := B.step.le.trans B.low
  have z := B.first.lt.le.trans h
  have d' := B.first.lt.le.trans (g.trans (e.shape.le _ j.le))
  have M := D.mark hreg e ((D.below hreg).trans k) v j d' l
  obtain ⟨W,K,T⟩ := D.test hreg D.guard
  obtain ⟨A,L,J⟩ := B.new_mark hreg U e j g l M
  obtain ⟨Z,V',I⟩ := D.guard
  let G := insert d (insert a (insert b (insert c (insert (y i) (W ∪ (A ∪ (Z ∪ F)))))))
  have D0 : d ∈ G := by simp [G]
  have X : a ∈ G := by simp [G]
  have P : b ∈ G := by simp [G]
  have C' : c ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z' : F ⊆ G := fun _ j => by simp [G,j]
  have VG : ∀ z ∈ G, z < y n := by
    intro x m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m|m|m|m
    exacts [z.trans_lt k,h.trans_lt k,(D.up hreg).trans ((D.below hreg).trans k),k,
      l.trans_lt k,(K _ m).trans_lt k,L _ m,(V' _ m).trans_lt ((D.below hreg).trans k),low _ m]
  have choice : ∃ f, Response n x y E E G f ∧ PosCopy (x n) d G f ∧ d ≤ f d ∧
      (f d = d ∨ r < x i) := by
    rcases le_or_gt (x i) r with m|m
    · obtain ⟨f,V,P⟩ := (D.touch hreg e v ((D.below hreg).trans k) j
        (D.first.1.le.trans g) m l).2 G VG
      have H := P _ D0 le_rfl
      exact ⟨_,V,⟨V.mono,fun _ j l => P _ j l.le,V.bound,V.keep⟩,H.ge,.inl H⟩
    obtain ⟨f,V,Q,fd⟩ := U.local_respond e v j d' (l.trans B.high) M G VG
    exact ⟨f,V,Q,fd,.inr m⟩
  obtain ⟨f,V,Q,fd,or'⟩ := choice
  have fa := J _ _ V (fun _ j => by simp [G,j])
  have R : Reach (f d) (f (y i)) := Q.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower d' (l.trans B.high)) (fun _ _ => ⟨D0,Y⟩)
  rw [V.pin _ j.le Y] at R
  have R' : f d = d ∨ a ≤ f d := fd.eq_or_lt.elim (fun k => Or.inl k.symm)
    (fun k => Or.inr (le_of_not_gt fun l =>
      (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B.first U).zero _ k l
        (R.lower l.le g)))
  have ok : f d = d ∨ a ≤ f d ∧ ReachesPast r (f d) := by
    rcases or' with h|h
    exacts [.inl h,R'.imp_right (fun z => ⟨z,_,h,R⟩)]
  have c' := T G (fun _ i => by simp [G,i]) _ _ Q ok
  have u : f a ≤ c := by
    have t := g.trans (e.shape.le _ j.le)
    have s : f a ≤ f (y i) := t.eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun g => (V.mono _ X _ Y g).le)
    exact (s.trans_eq (V.pin _ j.le Y)).trans ((e.shape.le _ j.le).trans l)
  have R'' : Reach (f a) (f c) := Q.keep _ _ _ (show Reach a c from B.top.1)
    (fun _ _ => ⟨X,C'⟩)
  have fc := le_antisymm (B.top.2 (JointPinsCoreHardWalls.reach_trans
    (Reach.lower B.top.1 fa u) R'')) c'
  have H := Q.restrict Z'
  have fb := ((Q.mono _ P _ C' ((D.up hreg).trans (D.below hreg))).trans_eq fc).le
  refine ⟨f,⟨H.mono,fun _ i => V.fix _ (Z' i),fun _ k i => V.pin _ k (Z' i),
    H.bound,H.keep⟩,H,fc,?_⟩
  exact ok.imp_right (fun k => (I _ (fun _ m => by simp [G,m]) _ _ Q (.inr fb)).2 k.1 k.2)

theorem ControlledEnd.response (D : ControlledEnd hreg q d a p c t δ b w' r)
    (e : E n x y) (k : c < y n) (v : y n < δ)
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c)
    (F : Finset Ω) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      f c = c ∧ (f d = d ∨ r < f d) :=
  (D.prepare hreg).response hreg e k v j g l F low

theorem RelativeEnd.response (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (e : E n x y) (k : c < y n) (v : y n < δ)
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c)
    (F : Finset Ω) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      f c = c ∧ (f d = d ∨ r < f d) :=
  (D.control hreg).response hreg e k v j g l F low

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledEnd.test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.promote
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledEnd.promote
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.proper
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledEnd.proper
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.response
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledEnd.response

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.promote
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.proper
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.response

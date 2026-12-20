import LogicUnity.CrossRepo.JointPinsClosureBandGuard

/-!
# Fixed-endpoint copies on the new interval

A response at a higher roof which carries an input from the
new interval can always be tested with the new endpoint fixed.
On tests bounded by that endpoint it can also fix the entire
lower prefix through the new start.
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



variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω} {r : Ω}

variable {δ : Ω}

theorem ProperBand.response (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (k : c < y n) (v : y n < δ) (j : i < n) (g : a ≤ x i) (l : y i ≤ c)
    (F : Finset Ω) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      f c = c ∧ ((f d = d ∧ f a = a) ∨ p ≤ f d) := by
  classical
  obtain ⟨W,K,T⟩ := B.test hreg U
  obtain ⟨A,L,J⟩ := B.mark_start hreg U e j g l
  let G := insert (o) (insert d (insert a (insert p (insert c (insert (y i) (W ∪ (A ∪ F)))))))
  have O : o ∈ G := by simp [G]
  have D : d ∈ G := by simp [G]
  have X : a ∈ G := by simp [G]
  have P : p ∈ G := by simp [G]
  have C' : c ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G,j]
  have h := B.step.le.trans B.low
  have z := B.first.lt.le.trans h
  have d' := B.first.lt.le.trans (g.trans (e.shape.le _ j.le))
  have M := B.mark hreg U e (B.low.trans_lt k) v j d' l
  obtain ⟨f,V,Q,fd⟩ := U.local_respond e v j d' (l.trans B.high) M G (by
    intro x m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|m|m|m
    exacts [(botElem_le hreg _).trans_lt k,z.trans_lt k,h.trans_lt k,B.low.trans_lt k,k,
      l.trans_lt k,(K _ m).trans_lt k,L _ m,low _ m])
  have fa := J _ _ V (fun _ j => by simp [G,j])
  have R : Reach (f d) (f (y i)) := Q.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower d' (l.trans B.high)) (fun _ _ => ⟨D,Y⟩)
  rw [V.pin _ j.le Y] at R
  have R' : f d = d ∨ a ≤ f d := fd.eq_or_lt.elim (fun k => Or.inl k.symm)
    (fun k => Or.inr (le_of_not_gt fun l =>
      (B.first.liftable hreg U).zero _ k l (R.lower l.le g)))
  have c' := T G (fun _ i => by simp [G,i]) _ _ Q R'
  have u : f a ≤ c := by
    have t := g.trans (e.shape.le _ j.le)
    have s : f a ≤ f (y i) := t.eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun g => (V.mono _ X _ Y g).le)
    exact (s.trans_eq (V.pin _ j.le Y)).trans ((e.shape.le _ j.le).trans l)
  have R'' : Reach (f a) (f c) := Q.keep _ _ _ (show Reach a c from B.top.1)
    (fun _ _ => ⟨X,C'⟩)
  have fc := le_antisymm (B.top.2 (JointPinsCoreHardWalls.reach_trans
    (Reach.lower B.top.1 fa u) R'')) c'
  have H := Q.restrict Z
  refine ⟨f,⟨H.mono,fun _ i => V.fix _ (Z i),fun _ k i => V.pin _ k (Z i),H.bound,H.keep⟩,H,fc,?_⟩
  rcases R' with r|r
  · exact Or.inl ⟨r,B.fixed_start hreg U Q O D X P r fa u⟩
  have s := r.lt_of_ne (by
    intro s
    have N := (B.first.motion hreg U B.step).map Q O D X P
    rw [Q.fix _ O ((botElem_le hreg _).trans_lt U.limit.1),← s] at N
    exact B.still hreg U u ⟨_,N⟩)
  exact Or.inr (le_of_not_gt (B.step.2 s))

theorem ProperBand.copy (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (k : c < y n) (v : y n < δ) (j : i < n) (g : a < x i) (l : y i ≤ c)
    (F : Finset Ω) (low : ∀ z ∈ F, z ≤ c) :
    ∃ f, PosCopy (x n) a F f ∧ f a = a ∧ f c = c ∧ f (y i) = x i := by
  classical
  let R := insert d (F.filter (· < a))
  have r : R.Nonempty := Finset.insert_nonempty _ _
  have w : R.max' r < a := (Finset.mem_insert.mp (R.max'_mem r)).elim
    (fun e => e.trans_lt B.first.lt) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨b,u,h,C'⟩ := B.first.below _ w
  obtain ⟨A,J⟩ := U.base.out
  obtain ⟨W,L,M⟩ := C'.level
  let G := insert (o) (insert q (insert d (insert b (insert a (insert p
    (insert c (insert (y i) (W ∪ (A ∪ F)))))))))
  have D : d ∈ G := by simp [G]
  have P : p ∈ G := by simp [G]
  have H : c ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G,j]
  have h' := B.step.le.trans B.low
  have dc := B.first.lt.le.trans h'
  have q' := U.limit.1.le.trans dc
  have V : ∀ z ∈ G, z ≤ c := by
    intro z m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|m|m|m
    exacts [botElem_le hreg _,q',dc,h.le.trans h',h',B.low,le_rfl,l,
      (L _ m).trans (h.le.trans h'),(J.1 _ m).trans q',low _ m]
  obtain ⟨f,T,Q,fc,fd⟩ := B.response hreg U e k v j g.le l G
    (fun _ m => (V _ m).trans_lt k)
  have y' := T.pin _ j.le Y
  have l' := g.trans_le (e.shape.le _ j.le)
  rcases fd with ⟨fd,fa⟩|fd
  · have fb := M _ (fun _ m => by simp [G,m]) _ _ _ Q (by
      intro z i u
      rcases u.eq_or_lt with rfl|u
      exacts [fd,Q.fix _ i u])
    have P' : WideCopy (o) q d b t δ (x n) G f :=
      ⟨Q,D,by simp [G],by simp [G],by simp [G],fb,fun _ m => (V _ m).trans_lt (k.trans v),
        A,J,fun _ i => by simp [G,i]⟩
    have K := (C'.restore hreg U ((e.shape.le _ le_rfl).trans v.le) _ _ P' fd).restrict Z
    refine ⟨_,⟨K.mono,?_,K.bound,K.keep⟩,?_,?_,?_⟩
    · intro z m u'
      exact if_pos ((R.le_max' _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨m,u'⟩))).trans u.le)
    · exact (show restoreThrough b f a = f a from if_neg h.not_ge).trans fa
    · exact (show restoreThrough b f c = f c from if_neg (h.trans_le h').not_ge).trans fc
    exact (show restoreThrough b f (y i) = f (y i) from if_neg (h.trans l').not_ge).trans y'
  have K := (B.restore hreg U Q D P fd V (by
    intro z m
    rcases (V _ m).eq_or_lt with g|g
    exacts [((congrArg f g).trans fc).le,((Q.mono _ m _ H g).trans_eq fc).le])).restrict Z
  have L' := fd.trans_lt (Q.mono _ D _ Y (B.first.lt.trans l'))
  have p' := L'.trans_eq y'
  refine ⟨_,⟨K.mono,fun _ _ u => if_pos (u.le.trans B.step.le),K.bound,K.keep⟩,
    if_pos B.step.le,?_,?_⟩
  · exact (show restoreThrough p f c = f c from
      if_neg ((p'.trans_le (e.shape.le _ j.le)).trans_le l).not_ge).trans fc
  exact (show restoreThrough p f (y i) = f (y i) from
    if_neg (p'.trans_le (e.shape.le _ j.le)).not_ge).trans y'

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.response
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.copy

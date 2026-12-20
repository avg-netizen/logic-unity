import LogicUnity.CrossRepo.JointPinsClosureSameMaximum

/-!
# A genuine later region when the two maxima agree

Here the restoration extends to every higher test. It gives
a restart at the new start and hence, by minimality, another
genuine region with the same endpoint.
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

variable {δ : Ω}

theorem ProperBand.global_root (B : ProperBand (o) d a p t t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (k : p < y n) (v : y n < δ) (j : i < n) (g : a ≤ x i) (l : y i ≤ t) :
    FixThrough d n x y := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder t
  rcases le_or_gt (y n) t with u|u
  · exact B.root_fixed hreg U w e k v (u.trans w.le) j g l
  intro F low
  obtain ⟨A,J⟩ := U.base.out
  let G := insert (o) (insert q (insert d (insert p (A ∪ F))))
  have D : d ∈ G := by simp [G]
  have P : p ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ i => by simp [G,i]
  have w' := B.first.lt.trans B.step.lt
  have q' := U.limit.1.trans (w'.trans k)
  have V : ∀ z ∈ G, z < y n := by
    intro z m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|m|m
    exacts [(botElem_le hreg _).trans_lt q',q',w'.trans k,k,(J.1 _ m).trans_lt q',low _ m]
  obtain ⟨f,T,Q,_,fd⟩ := B.response hreg U e u v j g l G V
  rcases fd with ⟨fd,_⟩|fd
  · have R := Q.restrict Z
    refine ⟨f,⟨R.mono,fun _ i => T.fix _ (Z i),fun _ h i => T.pin _ h (Z i),R.bound,R.keep⟩,?_⟩
    intro z i s
    rcases s.eq_or_lt with rfl|s
    exacts [fd,R.fix _ i s]
  have W : WideCopy (o) q d p t δ (x n) G f :=
    ⟨Q,D,by simp [G],by simp [G],P,fd.trans (Q.mono _ D _ P w').le,
      fun _ j => (V _ j).trans v,A,J,fun _ i => by simp [G,i]⟩
  have R := (B.restore_all hreg U W fd).restrict Z
  refine ⟨_,⟨R.mono,?_,?_,R.bound,R.keep⟩,fun _ _ u => if_pos (u.trans w'.le)⟩
  · intro z i r
    by_cases h : z ≤ p
    · exact if_pos h
    exact (show restoreThrough p f z = f z from if_neg h).trans (T.fix _ (Z i) r)
  intro r i m
  by_cases b : y r ≤ p
  · rw [show restoreThrough p f (y r) = y r from if_pos b]
    rcases lt_or_ge (y r) d with r'|r'
    · exact (Q.fix _ (Z m) r').symm.trans (T.pin _ i (Z m))
    have j' := i.lt_of_ne fun s => k.not_ge (s ▸ b)
    have f' := U.limit.floor e v j' r' (b.trans B.low)
    exact (B.touch hreg U e v k j' f' ((e.shape.le _ i).trans b) (b.trans B.low)).1.symm
  exact (show restoreThrough p f (y r) = f (y r) from if_neg b).trans (T.pin _ i (Z m))

theorem ProperBand.global_restart (B : ProperBand (o) d a p t t δ)
    (U : RestartObstruction q d t δ) : RestartRegion a p t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder t
  obtain ⟨x',y',p',c',M⟩ := B.motion hreg U w
  have h := p'.trans (M.1.trans c')
  have g := U.limit.1.trans B.first.lt
  obtain ⟨A,J⟩ := U.base.out
  refine ⟨B.step.lt.trans h,B.step.le,h,(PrefixLevel.base _).next B.step,?_,
    U.base.bound,B.top,?_,?_,insert q A,?_,?_⟩
  · intro n x y e u v i j a' l
    have Y := U.base.proper _ _ _ e v _ j (g.trans a').le (l.trans B.low)
    exact (B.through_step hreg U e v (u.trans_le (e.shape.le _ le_rfl)) j a'.le l Y).1
  · intro n x y e v i j l
    exact U.base.proper _ _ _ e v _ j (g.le.trans l)
  · intro n x y e v i j l u z
    have X := B.floor hreg U e z v j l u
    exact B.promote hreg U e v z j X u (B.global_root hreg U e z v j X u)
  · intro z m
    exact (Finset.mem_insert.mp m).elim (fun u => u.le.trans g.le) (fun v => (J.1 _ v).trans g.le)
  intro n x y e v h z s
  obtain ⟨n',l,V⟩ := J.2 _ _ _ e v (g.trans h) z s
  refine ⟨n',fun _ m => (l _ m).trans g,?_⟩
  intro F a f Z m K _ _ j
  have Q := Z (Finset.mem_insert_self _ _)
  exact V _ _ _ (fun _ z => Z (Finset.mem_insert_of_mem z)) m
    ⟨K.mono,fun _ m h => K.fix _ m (h.trans g),K.bound,K.keep⟩ Q (K.fix _ Q g) j

theorem ProperBand.next_region (B : ProperBand (o) d a p t t δ)
    (U : RestartObstruction q d t δ) :
    ∃ b, p < b ∧ Mixed b t δ ∧ LevelNet a b δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder t
  obtain ⟨x,y,g,l,M⟩ := B.motion hreg U w
  have v := U.room le_rfl w
  have D : ¬FixedBetween a t δ := fun J =>
    M.1.ne (J _ _ _ M.2 w.lt v 1 (by decide) (B.step.lt.trans g) (M.1.trans l).le)
  obtain ⟨b,c,N,J⟩ := (B.global_restart hreg U).local_child hreg D
  obtain rfl := N.sub.eq_or_lt.resolve_right fun h => U.minimal _ h _ J
  exact ⟨b,N.past,J,N.net⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.global_restart
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.next_region

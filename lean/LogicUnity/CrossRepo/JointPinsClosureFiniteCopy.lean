import LogicUnity.CrossRepo.JointPinsClosureFiniteCap

/-!
# Copies at a finite cap

Once the image of the limiting start is forced at least as
high, either that point is fixed or its image must skip over
all the finitely many successors before the cut. A successor
cannot have a nontrivial reach.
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


variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

theorem FiniteCap.prepare (L : FiniteCap hreg q d b t)
    (e : E n x y) (k : y n < S) (s : b < y n) (j : i < n)
    (g : d ≤ y i) (u : y i ≤ t)
    (M : d ∈ F) (B : b ∈ F) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      (f d = d ∨ (b < y i ∧ TwoCopy d b t (x n) F f)) := by
  classical
  obtain ⟨A,AL,T⟩ := L.mark hreg e s j g u
  have s := e.shape.right _ _ j le_rfl
  let C' := insert q (F.filter (· < d))
  have m : C'.Nonempty := Finset.insert_nonempty _ _
  have hA : C'.max' m < d := (Finset.mem_insert.mp (C'.max'_mem m)).elim
    (fun r => r.trans_lt L.limit.1) (fun r => (Finset.mem_filter.mp r).2)
  obtain ⟨r,h,l,_,G⟩ := L.limit.2 _ hA
  let W := insert (y i) (F ∪ A)
  have Y : y i ∈ W := Finset.mem_insert_self _ _
  have K : F ⊆ W := fun _ z => by simp [W,z]
  obtain ⟨f,H,V⟩ := G.fixed _ _ _ e k _ j (l.le.trans g) u W (by
    intro z m
    simp only [W,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|m|m
    exacts [s,low _ m,AL _ m])
  have X : PosCopy (x n) (x 0) W f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have D := X.restrict K
  have fd := T _ _ H (fun _ z => by simp [W,z])
  have fy := H.pin _ j.le Y
  have fixes (z) (m' : z ∈ F) (j : z < d) : f z = z :=
    V _ (K m') ((C'.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨m',j⟩))).trans h.le)
  have N : PosCopy (x n) d F f := ⟨D.mono,fixes,D.bound,D.keep⟩
  refine ⟨f,⟨D.mono,D.fix,fun _ s z => H.pin _ s (K z),D.bound,D.keep⟩,N,?_⟩
  rcases fd.eq_or_lt with z|z
  · exact .inl z.symm
  have yy := fy.le.trans (e.shape.le _ j.le)
  have v := g.lt_of_ne fun e => z.not_ge (by simpa [←e] using yy)
  have Y := H.mono _ (K M) _ Y v
  have R : Reach (f d) (f (y i)) :=
    H.keep _ _ _ ((L.high hreg).lower g u) (fun _ _ => ⟨K M,Finset.mem_insert_self _ _⟩)
  have a : b < f d := lt_of_not_ge fun w =>
    (L.band.lower z.le w).no_reach z Y R
  have r := a.trans (Y.trans_le yy)
  have fb := a.trans (N.mono _ M _ B L.gt)
  have c := (H.mono _ (K B) _ (Finset.mem_insert_self _ _) r).le.trans (yy.trans u)
  refine .inr ⟨r,N,M,B,fd,fb.le,c,?_⟩
  intro w m _ n
  rcases (le_of_not_gt fun h => n (N.fix _ m h)).eq_or_lt with w'|w'
  exacts [a.le.trans_eq (congrArg f w'),a.le.trans (N.mono _ M _ m w').le]

theorem FiniteCap.based (L : FiniteCap hreg q d b t)
    (e : E n x y) (k : y n < S) (s : b < y n)
    (B : Based d (x n) F f) (H : Response n x y E E F f)
    (low : ∀ z ∈ F, z < y n) :
    Response n x y E E F (backTo d f) ∧ ∀ z ∈ F, z ≤ b → backTo d f z = z := by
  have J := (L.limit.through (L.gt.trans (L.bound hreg)).le).reset
    hreg (L.long hreg) ((e.shape.le _ le_rfl).trans k.le)
  have U := J F f B
  refine ⟨⟨U.mono,?_,?_,U.bound,U.keep⟩,fun _ _ w => back_low ((show NearLayer d b from .inr L.band).down w)⟩
  · intro z m h
    by_cases t : NearLayer d z
    · exact back_low t
    exact (back_high t).trans (H.fix _ m h)
  intro z h m
  have P := H.pin _ h m
  by_cases t : NearLayer d (y z)
  · rw [back_low t]
    rcases t with l|l
    · exact (B.copy.fix _ m l).symm.trans P
    have h' := h.lt_of_ne fun b => (low _ m).ne (congrArg y b)
    exact (L.hold hreg e k s h' ((L.long hreg).pass hreg e h' l)).symm
  exact (back_high t).trans P

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteCap.prepare
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteCap.based

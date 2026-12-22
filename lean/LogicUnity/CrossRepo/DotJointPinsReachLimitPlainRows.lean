import LogicUnity.CrossRepo.DotJointPinsReachLimitPlainTail

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitPlainRows
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainTail
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ w k l r u : Ω}
variable {s' : Ω} {F : Finset Ω} {f : Ω → Ω}
variable {n i m : ℕ} {x y : ℕ → Ω}

def SourceRowsBefore (z d j t δ : Ω) :=
  ∀ ⦃a⦄, a < j → AnyMotion z d a → Reach a j → SourceRow z d a t δ

variable (U : QuietObstruction q d t δ) (D : GuardTail d j t δ)
variable (A' : SourceRowsBefore (botElem hreg) d j t δ) (Act : AnyMotion (botElem hreg) d j)
include hreg U D A' Act

theorem normalize_from_source_rows
    (P : PosCopy s' b F f) (O : o ∈ F) (A : d ∈ F)
    (R' : Reach j l) (b' : l ≤ t) (T : ∀ z ∈ F, z ≤ l) (V : ∀ z ∈ F, f z ≤ l)
    (B : Region r t δ) (nz : o < r) (h : r < d)
    (C' : r ∈ F) (L : ∀ z ∈ F, z < d → z ≤ r) (H : r ≤ f r)
    (Y : w ∈ F) (G : j ≤ w) (X : d ≤ f d) (K : f d < j) (W : j ≤ f w) :
    PosCopy s' d F (restoreThrough d f) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have R : Reach (f d) (f w) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (D.low.le.trans G) ((T _ Y).trans b'))
    (fun _ _ => ⟨A,Y⟩)
  have Q := B.reset_before hreg nz P C' H (fun _ m => (T _ m).trans b')
    (fun _ m => (V _ m).trans b') L
  let g := restoreThrough r f
  have M : g d = f d := if_neg h.not_ge
  have V' (z) (m : z ∈ F) : g z ≤ l := by
    unfold g restoreThrough
    split
    exacts [T _ m,V _ m]
  have N : ¬AnyMotion (o) d d := fun p => lt_irrefl _ p.choose_spec.1
  have J := (RowGuard.base U).restrict le_rfl
    ((U.limit.reach hreg U.lt.le).2.lower (D.low.le.trans (reach_le R')) b')
    (b'.trans_lt U.base.bound) b' (.inl rfl) N
  have X' := X.trans_eq M.symm
  have Z : PosCopy s' d F (restoreThrough d g) := by
    rcases X.eq_or_lt with E|E
    · exact J.reset hreg U b' Q O A A A X'
        (by rw [M,←E]; exact (RowGuard.base U).lower b') T V'
    have Kj := R.lower K.le W
    have NA := (ChainActive.before hreg (.inr Act) Kj E.le).resolve_left E.ne'
    have S := A' K NA Kj
    obtain ⟨c,Cc⟩ := exists_covBy_of_noMaxOrder l
    have Fix := J.fix_below hreg U b' c (fun _ L => Cc.le_of_lt L)
    refine ⟨restore_order Q.mono A X',fun _ _ p => if_pos p.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z d with L|L
      · exact (show restoreThrough d g z = z from if_pos L).trans_lt
          (L.trans_lt (X'.trans_lt (Q.bound _ A)))
      exact (show restoreThrough d g z = g z from if_neg L.not_ge).trans_lt (Q.bound _ m)
    intro n x y e m
    have M' := (m _ le_rfl).2
    exact keep_at_plain_root hreg U J b' e m Q O A A A X'
      (M.symm ▸ NA) (M.symm ▸ S) (T _ M') (V' _ M') ((T _ M').trans_lt Cc.lt) Fix
  have E : restoreThrough d g = restoreThrough d f := by
    funext z
    by_cases p : z ≤ d
    · simp [g,restoreThrough,p]
    have m := mt (fun v : z ≤ r => v.trans h.le) p
    simp [g,restoreThrough,p,m]
  rwa [E] at Z


theorem compress_from_earlier_rows (e : E n x y) (V : y n < δ) (s : i < n)
    (h : j < w) (b : w ≤ y i) (v : y i ≤ t) (R₀ : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z)
    (L : ∀ z ∈ F, z ≤ w) :
    ∃ f, PosCopy (x n) d F f ∧ f d = d ∧ j ≤ f w ∧ f w ≤ x i ∧
      ∀ z ∈ F, z < w → f z < j := by
  classical
  let A := insert j (F.filter (· < w))
  have m := Finset.insert_nonempty j (F.filter (· < w))
  let z := A.max' m
  have g : j ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
  have k : z < w := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt h) (fun i => (Finset.mem_filter.mp i).2)
  have t' := D.low.trans h
  obtain ⟨r,B,nz,p,K,AA',H,R⟩ := QuietObstruction.earlier_test hreg U e V s
    (t'.le.trans b) v F
  obtain ⟨C',X,T⟩ := M
  obtain ⟨W,Q,J⟩ := Y
  have E' := N _ g k
  unfold Marked at E'
  push Not at E'
  let G := {o,r,d,j,z,w} ∪ F
  let G' := insert (y i) (G ∪ (AA' ∪ (C' ∪ W)))
  have l (u) (i : u ∈ G) : u ≤ w := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with (rfl|rfl|rfl|rfl|rfl|rfl)|i
    exacts [botElem_le hreg _,p.le.trans t'.le,t'.le,h.le,k.le,le_rfl,L _ i]
  have y' := e.shape.right _ _ s le_rfl
  obtain ⟨I,f,P,H',Z⟩ := E' G' (by
    intro u a
    simp only [G',Finset.mem_union,Finset.mem_insert] at a
    rcases a with rfl|a|a|a|a
    exacts [y',(l _ a).trans_lt (b.trans_lt y'),H _ a,X _ a,Q _ a])
  have Y' : y i ∈ I := H' (Finset.mem_insert_self _ _)
  have I' : G ⊆ I := fun _ m => H' (by simp [G',m])
  have A₁ : d ∈ G := by simp [G]
  have W₁ : w ∈ G := by simp [G]
  have O : o ∈ G := by simp [G]
  have B' : F ⊆ G := fun _ m => by simp [G,m]
  have fR := R _ _ P (fun _ a => H' (by simp [G',a]))
  have fD := T _ _ P (fun _ a => H' (by simp [G',a]))
  have fW := J _ _ P (fun _ a => H' (by simp [G',a]))
  have U' := P.pin _ s.le Y'
  have fL (a) (m : a ∈ G) : f a ≤ x i :=
    ((l _ m).trans b).eq_or_lt.elim (fun q => (congrArg f q).le.trans U'.le)
      (fun q => (P.mono _ (I' m) _ Y' q).le.trans U'.le)
  have fK := (P.mono _ (I' A₁) _ (I' (by simp [G])) (D.low.trans_le g)).trans Z
  have E : PosCopy (x n) (x 0) I f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have S' (a) (m : a ∈ G) (u : a < d) : a ≤ r := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ u).elim,(D.low.not_gt u).elim,
      ((D.low.trans_le g).not_gt u).elim,(t'.not_gt u).elim,K _ m u]
  have C₁ := normalize_from_source_rows hreg U D A' Act (E.restrict I') O A₁ R₀ v
    (fun _ m => (l _ m).trans b)
    (fun _ m => (fL _ m).trans (e.shape.le _ s.le))
    B nz p (by simp [G]) S' fR W₁ h.le fD fK fW
  have f' : restoreThrough d f w = f w := if_neg t'.not_ge
  refine ⟨_,C₁.restrict B',if_pos le_rfl,fW.trans_eq f'.symm,
    f'.le.trans (fL _ W₁),?_⟩
  intro a m v
  rcases le_or_gt a d with r|r
  · exact (show restoreThrough d f a = a from if_pos r).trans_lt (r.trans_lt D.low)
  have w' := show a ≤ z from A.le_max' _
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,v⟩))
  refine (show restoreThrough d f a = f a from if_neg r.not_ge).trans_lt ?_
  exact w'.eq_or_lt.elim (fun e => (congrArg f e).trans_lt Z)
    (fun g => (P.mono _ (I' (B' m)) _ (I' (by simp [G])) g).trans Z)



theorem rise_from_earlier_rows (e : E n x y) (V : y n < δ) (s : i < n)
    (h : j < w) (b : w ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z)
    (K : w ⋖ k) : Motion d k j w := by
  classical
  refine ⟨h,unfold_E.mpr ⟨trip_shape D.low h.le K.lt,?_⟩⟩
  intro F low
  have L (z) (m : z ∈ F) := K.le_of_lt (low _ m)
  obtain ⟨f,P,H,X,A,T⟩ := compress_from_earlier_rows hreg U D A' Act e V s h b v R M Y N L
  have O : OrderOn F (Function.update f w j) := by
    intro a m z n g
    have p := g.trans_le (L _ n)
    rw [Function.update_of_ne p.ne]
    rcases (L _ n).eq_or_lt with rfl|r
    · rw [Function.update_self]
      exact T _ m p
    rw [Function.update_of_ne r.ne]
    exact P.mono _ m _ n g
  refine ⟨Function.update f w j,O,?_,?_,?_,?_⟩
  · intro z m t
    exact (Function.update_of_ne (t.trans (D.low.trans h)).ne _ _).trans (P.fix _ m t)
  · intro i r m
    interval_cases i
    · exact (Function.update_of_ne (D.low.trans h).ne _ _).trans H
    · exact Function.update_self ..
    exact (lt_irrefl k (low _ m)).elim
  · intro z m
    change Function.update f w j z < k
    rcases (L _ m).eq_or_lt with rfl|g
    · rw [Function.update_self]
      exact h.trans K.lt
    rw [Function.update_of_ne g.ne]
    exact (T _ m g).trans (h.trans K.lt)
  intro n' x' y' E a
  have W : Reach (Function.update f w j w) (f w) := by
    rw [Function.update_self]
    exact R.lower X (A.trans (e.shape.le _ s.le))
  apply (top_iff O L a W).mp
  rw [Function.update_idem,Function.update_eq_self]
  exact P.keep _ _ _ E a


theorem dichotomy_from_earlier_rows (e : E n x y) (V : y n < δ) (s : i < n)
    (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d) :
    Marked (Response n x y E E) (y n) j j ∨ y i ⋖ y n ∧ Motion d (y n) j (y i) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have X := D.floor e V s g v R M
  have nz := (botElem_le hreg _).trans_lt D.low
  have A := row_system hreg e s nz (R.lower X (e.shape.le _ s.le))
  obtain ⟨w,⟨l,Y⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | j ≤ w ∧ Marked (Response n x y E E) (y n) j w} ⟨y i,g,A.mark⟩
  have b : w ≤ y i := le_of_not_gt (K _ ⟨g,A.mark⟩)
  rcases l.eq_or_lt with rfl|h
  · exact Or.inl Y
  obtain ⟨k,p⟩ := exists_covBy_of_noMaxOrder w
  have N := rise_from_earlier_rows hreg U D A' Act e V s h b v R M Y (fun _ a q m => K _ ⟨a,m⟩ q) p
  have c := e.shape.right _ _ s le_rfl
  rcases (le_of_not_gt (p.2 (b.trans_lt c))).eq_or_lt with r|r
  · subst k
    have E := b.eq_or_lt.resolve_right fun z => p.2 z c
    exact Or.inr (E ▸ (show w ⋖ y n ∧ Motion d (y n) j w from ⟨p,N⟩))
  exact Or.inl (D.interior hreg U e V s h b v R M Y N r)


theorem source_row_from_plain_tail : SourceRow (o) d j t δ := by
  intro n x y i e V s g v R A
  by_cases B : Marked (Response n x y E E) (y n) j j
  · refine Or.inl ⟨⟨B,?_⟩,?_⟩
    · intro b P
      exact (D.no_cross hreg U P.pin.choose_spec P.low P.lt (reach_refl _)).elim
    intro m r h
    rcases h.eq_or_lt with t|t
    · exact marked_finite e B r (t.symm ▸ FiniteLayer.base _)
    exact D.before e V s g v R A r t
  obtain ⟨K,H⟩ := (dichotomy_from_earlier_rows hreg U D A' Act e V s g v R A).resolve_left B
  have T := D.pin hreg U Act H K v R
  exact Or.inr ⟨K,T.active hreg Act H.1,_,le_rfl,⟨D.low,H.1,_,T⟩,B⟩


#print axioms normalize_from_source_rows
#print axioms source_row_from_plain_tail
end LogicUnity.CrossRepo.DotJointPinsReachLimitPlainRows

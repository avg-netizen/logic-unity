import LogicUnity.Lanes.AstraA8.Descent

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

def NarrowAt (T : Pat) (r : R) (p : ℕ) :=
  ∀ t∈spanRows T r, src t<cutLo r → act r (src t)=p → 3≤hd t → t.1.length≠6

theorem NarrowAt.stop (short : NarrowAt T r p) : ¬WidePeak T r p := by
  rintro ⟨_,_,_,t,_,_,_,_,_,_,_,_,_,⟨⟨y,m,se,he,stampEq⟩,h,len,l,a⟩,_⟩
  apply short y m (by omega) (by rwa [se]) (by omega)
  exact (congrArg Prod.fst stampEq).trans len

theorem Flex.narrow (s : Six (T++[r])) (hi : 3≤hd r) (early : Earlier (src r))
    (one : OnlyLate r p) (l : cutHi r≤p) (le : p≤T.length)
    (g : Flex p T) (short : NarrowAt T r p) : Acc JumpRequest (copyOp T r) := by
  apply jump_iff.mp
  intro V v
  have vz : Valid T := v.target.prefix v.right (List.prefix_append ..)
  have a : A (T++[r]) := by
    by_contra n
    have f : Failure T r := ⟨vz,s,v.start,n⟩
    exact short.stop (f.at_flex early one l le g)
  have fit : Fits r (spanRows T r) := by
    intro y m x mx
    have u := rowAt_last s.1
    have hc : 3≤cutLo r := hi.trans (head_le_cut u.increasing u.step_fits)
    have e : V=spanRows T r := v.allowed
    have d : Dom r x := v.supported y (by rwa [e]) _ mx
    by_cases low : x<cutLo r
    · exact d low
    have z := (row_mem vz (sub_span m)).choose_spec
    have cap : fromEnd y.1 2<cutHi r := by
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
      obtain ⟨h,e⟩ := span_get j hj
      rw [e,(vz.rows _ h).own]
      unfold spanRows at hj;rw [List.length_take] at hj;omega
    have endBound : x≤fromEnd y.1 1 := by
      have sz := z.nontrivial
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mx
      rw [fromEnd,List.getD_eq_getElem _ _ (by omega)]
      rcases (show j≤y.1.length-1 by omega).eq_or_lt with eq|lt
      · exact le_of_eq (by congr 1)
      exact (List.pairwise_iff_getElem.mp z.increasing _ _ _ _ lt).le
    rw [z.next] at endBound
    rw [z.own] at cap
    exact ⟨_,entry_affine u.increasing u.step_fits (le_of_not_gt low) (show x≤cutHi r by omega)⟩
  rw [show V=spanRows T r from v.allowed]
  exact a.inv (copy_test vz s.1 s.2.1 v.start hi fit).2

/-- Two consecutive pairs. The first return supplies U and the second
itself returns through a repeat. Without a competing wide donor there
is strict descent from the exact ranked continuation. -/
theorem consecutive {Z Y : Pat} {z y w : R} {a : ℕ}
    (first : ReturnAt Z c a Y w y T r) (lo : 3≤c) (ca : c<a)
    (f : Failure T r) (early : Earlier c)
    (l : Link (copyOp T r) (spanRows T r) z W q) (g : Failure W q)
    (eq : src q=p) (head : hd q=c) (len : q.1.length=4) (cp : c<p)
    (short : NarrowAt T r p) :
    (∃ y' T' r', ReturnAt W c p W q y' T' r' ∧ Failure T' r') ∧
    ∃ U X j h u, Echo U c a y T r ∧ T.drop (p-1)=(X.drop (j-1)).map (mapRow h) ∧
      r=mapRow h u ∧ A (X++[u]) ∧ RawLiteralReach.Reaches U (X++[u]) ∧
      TransGen (StepR rawStep) X (X++[u]) ∧ TransGen (StepR rawStep) X U ∧ Slip c X := by
  obtain ⟨U,_,_,_,_,echo,pre,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := first
  have bound : a≤U.length := by
    have m := echo
    obtain ⟨_,_,_,link⟩ := m
    have pos := List.length_pos_of_mem link.1
    rw [List.length_drop] at pos;omega
  obtain ⟨X,lt,bad,j,h,u,tail,im,au,path,ltu⟩ :=
    (echo.second lo ca bound f early l g eq head len cp).resolve_left short.stop
  exact ⟨pair_lift g lo cp head eq len early (fun _ m _ _=>m),
    U,X,j,h,u,echo,tail,im,au,path,ltu,lt,bad⟩

#print axioms Flex.narrow
#print axioms consecutive
end LogicUnity.Lanes.AstraA8.Transform

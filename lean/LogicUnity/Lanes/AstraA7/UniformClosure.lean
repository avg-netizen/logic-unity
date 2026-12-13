import LogicUnity.Lanes.AstraA7.UniformArchive
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


open RawRelativeClosure

inductive SavedAt (h : ℕ) (U : Pat) : Pat → Prop
  | nil : SavedAt h U U
  | snoc {V D : Pat} : SavedAt h U V → Good h (V.length+1) D → SavedAt h U (V++D)

theorem SavedAt.pre (x : SavedAt h U V) : U <+: V := by
  induction x with
  | nil => simp
  | snoc _ _ ih => exact ih.trans (List.prefix_append ..)

def ask (Y : Pat) (h : ℕ) := Y++[pt h (Y.length+1)]

def Exits (P U : Pat) (h : ℕ) :=
  ∀ Y,SavedAt h U Y → Under P (ask Y h) → Valid (ask Y h) → Stable (ask Y h) →
    ¬ask Y h <+: P.dropLast → Ranked Y → Ranked (ask Y h)

def BaseRead (P U : Pat) (h : ℕ) :=
  ∀ Y,SavedAt h U Y → Under P (ask Y h) → Valid (ask Y h) → Stable (ask Y h) →
    Ranked Y → Ranked (ask Y h)

def Pass (P U : Pat) (h b : ℕ) (D : Pat) :=
  ∀ V : Pat,3<h → h<b → V.length+1=b → SavedAt h U V → BaseRead P U h →
    Under P (V++D) → Valid (V++D) → Stable (V++D) → Ranked V → Ranked (V++D)

theorem pass (P U : Pat) (x : Live h b D) : Pass P U h b D := by
  apply x.ind (Pass P U)
  · intro h b V hh hb ad a t u v s r
    subst b
    exact t V a u v s r
  intro h b D z V hh hb ad a t u v s r
  obtain ⟨q,br,o⟩ := z V ad v s
  apply br.iff_rank.mpr
  intro m
  have sub : ∀ Q, Relation.TransGen (StepR rawStep) Q (V++D) → Under P Q := by
    intro Q path
    induction path using Relation.TransGen.head_induction_on with
    | single e => exact .step u e
    | head e _ ih => exact .step ih e
  have uq := sub _ (br.call m)
  obtain ⟨w,l⟩ := br.post v s m
  obtain ⟨E,n,e,y⟩ := o m
  rw [e] at uq w l ⊢
  suffices ∀ k,k≤n+1 → SavedAt h U (V++copies b E k) ∧ Ranked (V++copies b E k) from
    (this _ le_rfl).2
  intro k bound
  induction k with
  | zero => simpa [RawTransientClosure.copies] using And.intro a r
  | succ k ih =>
    obtain ⟨a',r'⟩ := ih (by omega)
    have pre : V++copies b E (k+1) <+: V++copies b E (n+1) :=
      (List.prefix_append_right_inj _).mpr (RawLimitCofinal.copies_prefix _ _ bound)
    have basePre := List.prefix_of_prefix_length_le w.starts pre
      (by change 2≤_;rw [List.length_append];omega)
    have w' := w.prefix basePre pre
    have l' := stable_prefix w l pre
    have u' := Under.pre uq pre basePre
    rw [RawTransientClosure.copies,←List.append_assoc] at w' l' u' ⊢
    have j : (V++copies b E k).length+1=b+E.length*k := by rw [List.length_append,copies_len];omega
    have g := slide y hh hb (E.length*k)
    exact ⟨.snoc a' (by rw [j];exact g.weak),
      (g.get hh (by omega)).2.2 _ hh (by omega) j a' t u' w' l' r'⟩

theorem exits_iff (x : Good h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++D)) (s : Stable (U++D)) (r : Ranked U) :
    Ranked (U++D) ↔ BaseRead (U++D) U h := by
  constructor
  · exact fun rk _ _ u _ _ _=>(under_rank v s rk u).2.2
  exact fun t=>pass _ _ (x.get hh hb).2 U hh hb ad .nil t .self v s r

theorem fresh_iff (x : Good h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (eq : P=U++D) (v : Valid P) (s : Stable P) (r : Ranked P.dropLast) :
    Ranked P ↔ Exits P U h := by
  subst P
  have pre : U <+: (U++D).dropLast := List.prefix_of_prefix_length_le (List.prefix_append ..)
    (List.dropLast_prefix _) (by rw [List.length_dropLast,List.length_append];have := x.1;omega)
  have a := stable_prefix v s (List.prefix_append U D)
  obtain ⟨α,rk⟩ := r
  obtain ⟨β,_,u⟩ := below_prefix a (by omega) pre rk
  rw [exits_iff x hh hb ad v s ⟨β,u⟩]
  refine ⟨fun t Y l z w k _=>t Y l z w k,?_⟩
  intro t Y l z w k r
  by_cases e : ask Y h <+: (U++D).dropLast
  · obtain ⟨γ,_,d⟩ := below_prefix k w.base_len e rk
    exact ⟨γ,d⟩
  exact t Y l z w k e r

theorem terminal_iff (ad : U.length+1=b) (hh : 3<h) (hb : h<b) (hc : 7≤c)
    (cut : b+D.length=c) (z : Good h b D)
    (x : Archive h b c (U++D++[face h b c]) V) (a : History c V W)
    (v : Valid (showAt W c (W.length+1) [])) (s : Stable (showAt W c (W.length+1) []))
    (r : Ranked (U++D)) :
    Ranked (showAt W c (W.length+1) []) ↔ BaseRead (showAt W c (W.length+1) []) U h := by
  obtain ⟨E,t,e⟩ := terminal_good ad hc cut z x a
  rw [e] at v s ⊢
  obtain ⟨α,k⟩ := r
  obtain ⟨β,_,u⟩ := below_prefix (stable_prefix v s (List.prefix_append U E))
    (by omega) (List.prefix_append U D) k
  exact exits_iff t hh hb ad v s ⟨β,u⟩

theorem source_iff (x : Source U h b V) (a : Restored V (b+4) (recallOutput V b m) W)
    (r : Ranked (showAt W (b+4) (W.length+1) []).dropLast) :
    Ranked (showAt W (b+4) (W.length+1) []) ↔ Exits (showAt W (b+4) (W.length+1) []) U h := by
  have f : Frames.Ready U h b mixed 1 := x.1.ready
  obtain ⟨E,t,e⟩ := source_good x a
  exact fresh_iff t f.low f.lt f.addr e a.2.1.v a.2.1.s r

#print axioms SavedAt.pre
#print axioms pass
#print axioms exits_iff
#print axioms fresh_iff
#print axioms terminal_iff
#print axioms source_iff

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation

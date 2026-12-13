import LogicUnity.Lanes.AstraA8.InsertProjection

/-! A failed insertion exposes an actual crossing on a path of
projectable calls and prefixes. Both histories are retained. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}

def Straddle (H K : Pat) (p d : ℕ) (B : Pat) (t : R) :=
  Crosses H.length t ∧ src (mapRow (sh p d) t)<p ∧
  (hd (mapRow (sh p d) t)<3 ∨ K.length<cutHi (mapRow (sh p d) t)) ∧
  Six (H++B++[t]) ∧ A (H++B++[t]) ∧
  Six (placed K p d B++[mapRow (sh p d) t]) ∧ A (placed K p d B)

def InsertExit (H K : Pat) (p d : ℕ) (V B : Pat) (t : R) :=
  Straddle H K p d B t ∧
  Below (H++V) (H++B++[t]) ∧
  Below (placed K p d V) (placed K p d B++[mapRow (sh p d) t]) ∧
  TransGen (StepR rawStep) (H++B) (H++V)

theorem insert_exit (sub : H<+:K) (lo : 3≤p) (eq : H.length+1=p)
    (len : K.length=H.length+d) (ak : A K)
    (v : Six (H++V)) (a : A (H++V)) (s : Six (placed K p d V))
    (no : ¬A (placed K p d V)) :
    ∃ B t, InsertExit H K p d V B t ∧ Failure (placed K p d B) (mapRow (sh p d) t) := by
  let bad := fun X=>∃ D, X=H++D ∧ Below (H++V) X ∧
    Below (placed K p d V) (placed K p d D) ∧ ¬A (placed K p d D)
  have find (X) (ac : Acc (TransGen (StepR rawStep)) X) (b : bad X) :
      ∃ Y, bad Y ∧ ∀ Z, TransGen (StepR rawStep) Z Y → ¬bad Z := by
    induction ac with
    | intro X _ ih =>
      by_cases m : ∀ Z, TransGen (StepR rawStep) Z X → ¬bad Z
      · exact ⟨X,b,m⟩
      push Not at m
      obtain ⟨Z,l,g⟩ := m
      exact ih Z l g
  obtain ⟨_,⟨D,rfl,r,b,n⟩,min⟩ := find _ (acc_transGen_iff.mpr a) ⟨V,rfl,.self,.self,no⟩
  rcases nil_or_last D with rfl|⟨B,t,rfl⟩
  · simp [placed] at n;contradiction
  have outer : placed K p d (B++[t])=placed K p d B++[mapRow (sh p d) t] := by
    simp [placed]
  rw [outer] at b n
  rw [←List.append_assoc] at r min
  have orig := Below.six v r
  have target := Below.six s b
  have ax := (below_rank v.1 v.2.1 a r).2.2.1
  have hb := List.prefix_of_prefix_length_le orig.1.starts
    (show H++B<+:H++B++[t] from List.prefix_append ..)
    (by change 2≤_;rw [List.length_append];omega)
  have kb := List.prefix_of_prefix_length_le target.1.starts
    (show placed K p d B<+:placed K p d B++[mapRow (sh p d) t] from List.prefix_append ..)
    (by change 2≤_;rw [placed,List.length_append];omega)
  have lt := earlier orig.1 orig.2.1 ax hb (List.prefix_append ..) (by simp)
  have pre : A (placed K p d B) := Classical.byContradiction fun h=>
    min _ lt ⟨B,rfl,.pre r (List.prefix_append ..) hb,.pre b (List.prefix_append ..) kb,h⟩
  have cross : Crosses H.length t := by
    by_contra safe
    apply n
    refine Acc.intro _ ?_
    intro Q go
    rcases project_call orig.1 orig.2.1 sub lo eq len target safe go with rfl|⟨D,rfl,g⟩
    · exact pre
    exact Classical.byContradiction fun no'=>min _ (.single g) ⟨D,rfl,.step r g,.step b go,no'⟩
  obtain ⟨l,h⟩ := cross_image lo eq len cross
  have lt' : TransGen (StepR rawStep) (H++B) (H++V) := by
    have path := (below_rank v.1 v.2.1 a r).2.2.2
    rcases reflTransGen_iff_eq_or_transGen.mp path with z|z
    · rwa [z]
    exact lt.trans z
  exact ⟨B,t,⟨⟨cross,l,h,orig,ax,target,pre⟩,r,b,lt'⟩,
    target.1.prefix kb (List.prefix_append ..),target,pre,n⟩

theorem insert_iff (sub : H<+:K) (lo : 3≤p) (eq : H.length+1=p)
    (len : K.length=H.length+d) (ak : A K)
    (v : Six (H++V)) (a : A (H++V)) (s : Six (placed K p d V)) :
    A (placed K p d V) ↔
    ∀ B t, InsertExit H K p d V B t → A (placed K p d B++[mapRow (sh p d) t]) := by
  refine ⟨fun h _ _ e=>(below_rank s.1 s.2.1 h e.2.2.1).2.2.1,?_⟩
  intro h
  by_contra bad
  obtain ⟨B,t,e,f⟩ := insert_exit sub lo eq len ak v a s bad
  exact f.fail (h B t e)

#print axioms insert_exit
#print axioms insert_iff
end LogicUnity.Lanes.AstraA8.Transform


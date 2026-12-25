import LogicUnity.CrossRepo.DotRankRelativeMacroPair
/-! Flexible-root unit repetition, preserving genuine rank semantics. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank.LinkFrame (RowsFit)
variable {K:DotMacroClass} {J:DotPairClass} {f g:ℕ→ℕ} {x y z:Loc} {i a k n:ℕ} {T W w:Pat} {r:Row×ℕ}
def DotFlexRep (K:DotMacroClass) (x : Loc) (i a : ℕ) (T : Pat) : Prop :=
  ∀ (y : Loc) (f : ℕ → ℕ), Loc.Mor x y f → Tail a f → y.base < f i → ∀ (k : ℕ) (w : Pat), f i < k → k+w.length = f a → DotFlexGood K y (f i) k w →
    DotFlexGood K y (f i) k (w ++ tr f T)

theorem DotFlexRep.map (q : DotFlexRep K x i a T) (r : Loc.Mor x y f) (t : Tail a f) : DotFlexRep K y (f i) (f a) (tr f T) := by
  intro z g m u lt k w ik e gw
  rw [tr_comp]
  exact q z (g ∘ f) (r.comp m) (t.comp u) lt k w ik e gw

theorem DotFlexRep.here (q : DotFlexRep K x i a T) (lt : x.base < i) (ik : i < k) (e : k+w.length = a) (gw : DotFlexGood K x i k w) : DotFlexGood K x i k (w ++ T) := by
  have := q x id (.fixed x fun _ _ => rfl) ⟨le_rfl,by simp⟩ lt k w ik e gw
  simpa using this

theorem dot_flex_rep_pair (K:DotMacroClass) (x : Loc) (i a : ℕ) : DotFlexRep K x i a [Stages.pair x.base i a] := by
  intro y f m t lt k w ik e gw
  rw [show tr f [Stages.pair x.base i a] = [Stages.pair y.base (f i) (f a)] by simp [tr,Stages.pair,mapRow,m.base,t.add]]
  exact dot_flex_good_pair gw e

theorem DotFlexRep.slide (q : DotFlexRep K x i a T) (lt : x.base < i) (ia : i < a) (d : ℕ) : DotFlexRep K x i (a+d) (tr (sh a d) T) := by
  have le := x.le
  have o := x.ord
  have := q.map (y := x) (f := sh a d) (.fixed x fun u h => if_pos (by omega)) (Tail.shift a d)
  rwa [show sh a d i = i from if_pos ia,show sh a d a = a+d from if_neg (by omega)] at this

theorem DotFlexRep.copies (q : DotFlexRep K x i a T) (lt : x.base < i) (ik : i < k) (e : k+w.length = a) (gw : DotFlexGood K x i k w) (m : ℕ) :
    DotFlexGood K x i k (w ++ RawTransientClosure.copies a T m) := by
  induction m with
  | zero => simpa [RawTransientClosure.copies] using gw
  | succ m ih =>
    rw [RawTransientClosure.copies,← List.append_assoc]
    exact (q.slide lt (by omega) (T.length*m)).here lt ik (by rw [List.length_append,copies_len]; omega) ih


theorem dot_flex_rep_pair_alias (p:J.mode (.up x.d) x.base i a r) :
    DotFlexRep K x i a [r] := by
  intro y f m t lt k w ik e gw
  have mode:=J.rebase p m.prior m.h m.b t
  rw [m.base] at mode
  exact dot_flex_good_pair_alias gw e mode

#print axioms DotFlexRep.copies
#print axioms dot_flex_rep_pair_alias
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame

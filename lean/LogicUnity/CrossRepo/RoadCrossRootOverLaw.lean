import LogicUnity.CrossRepo.RoadCrossRootPtrLaw

/-!
# CROSS-ROOT: a letter after a whole word

`Product.placed S W` is the segment `S` followed by the body `W` as a letter. For a single step `S`
this is the known index law. Here `S` is any segment. `over_rank` is the induction over the calls of
`W`; `Pass.over` and `Moves.over` are the two cases used: the amount in a window of a step, and the
action on ranks. A closing row is the letter of rank `ω`.
-/
namespace LogicUnity.CrossRepo.BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {pivot : ℕ}
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


variable {φ : O → O}
variable {S : ℕ → Pat} {K : Pat → (O → O) → Prop} {Good : O → Prop}

/-- A sequence of ranks of bodies. -/
def OverPowers (g : ℕ → O) : Prop := ∀ n, ∃ e : O, g n = (ω:O)^e

theorem reach_tail (h : Reaches P X) (ne : P ≠ X) : ∃ y, StepR rawStep y P ∧ Reaches y X := by
  cases h with
  | refl => exact absurd rfl ne
  | tail w r => exact ⟨_,r,w⟩

theorem same_block {G : Option Pat} (v : Root P) (r : HasRankRaw Q b)
    (e : rawStep P m = some Q) (s : Same pivot U (some Q) G) :
    ∃ W, Q = stem ++ W ∧ Block W b := by
  obtain ⟨W,rfl,_,l⟩ := s Q rfl
  exact ⟨W,rfl,l,v.child e,r⟩

theorem lim_step (cont : ∀ g : ℕ → O, OverPowers g → φ (⨆ n,g n) = ⨆ n,φ (g n)) (h : Block U a)
    (k : Block V b) (z : Raw.case (stem++V)=.limit) (g : Raw.case (lay pivot U V)=.limit)
    (s : ∀ m, Same pivot U (E (stem++V) (m+1)) (E (lay pivot U V) (m+1)))
    (ih : Prev pivot U φ (stem++V)) : Block (layer pivot U V) (φ b) ∧
      ∃ f : ℕ → O, φ b = ⨆ m, φ (f m) ∧ ∀ m, ∃ Q W, rawStep (stem++V) m = some Q ∧
        Q = stem ++ W ∧ Block W (f m) := by
  obtain ⟨f,q,rfl,e,r⟩ := rank_lim z k.rank
  have st : ∀ m, rawStep (stem++V) m = some (q m) := fun m => by simpa [rawStep,z] using e m
  have bl : ∀ m, ∃ W, q m = stem ++ W ∧ Block W (f m) := fun m =>
    same_block k.root (r m) (st m) (e m ▸ s m)
  have co : φ (⨆ m,f m) = ⨆ m,φ (f m) := cont f fun m => by
    obtain ⟨W,_,b⟩ := bl m
    exact (RankLinked.ofBlock b).power
  choose w step safe ranked using fun m=>ih.matched (m:=m) k.root (r m) (st m) (e m) (s m)
  refine ⟨?_,f,co,fun m => ?_⟩
  · apply assemble h k (limit_free g fun m=>⟨_,step m,safe m⟩)
    rw [co]
    exact .lim _ w g step ranked
  · obtain ⟨W,eW,b⟩ := bl m
    exact ⟨_,W,st m,eW,b⟩

/-- What is asked of a class of bases `V`, each with a function `φ` giving the rank over `V` of the
segment with a letter from the rank of the letter. -/
structure OverFrame (S : ℕ → Pat) (K : Pat → (O → O) → Prop) (Good : O → Prop) : Prop where
  len : ∀ ⦃V φ⦄, K V φ → 0 < V.length
  unit : ∀ ⦃V φ⦄, K V φ → Block (V ++ S (slot V)) (φ 1) ∧ Good (φ 1)
  sup : ∀ g : ℕ → O, (∀ n, Good (g n)) → Good (⨆ n, g n)
  cont : ∀ ⦃V φ⦄, K V φ → ∀ g : ℕ → O, OverPowers g → φ (⨆ n,g n) = ⨆ n,φ (g n)
  close : ∀ ⦃W c⦄, Block W c →
    (∀ ⦃V φ⦄, K V φ → Block (V ++ Product.placed S W (slot V)) (φ c) ∧ Good (φ c)) →
    ∀ ⦃V φ⦄, K V φ → Block (closeAt V (Product.placed S W (slot V))) (φ (c*ω)) ∧ Good (φ (c*ω))

private theorem over_acc (sg : Segment S) (F : OverFrame S K Good) (w : Acc (StepR rawStep) P) :
    ∀ ⦃W : Pat⦄ ⦃b : O⦄, Block W b → Reaches P (stem++W) → ∀ ⦃V φ⦄, K V φ →
      Block (V ++ Product.placed S W (slot V)) (φ b) ∧ Good (φ b) := by
  induction w with
  | intro P _ ih =>
    intro W b k r
    cases r with
    | tail w e => exact ih _ e k w
    | refl =>
      intro V φ hV
      obtain ⟨u,gu⟩ := F.unit hV
      have lV := F.len hV
      have h4 := slot_gt lV
      rcases nil_or_last W with rfl|⟨D,t,rfl⟩
      · rw [hasRankRaw_unique k.rank unit.rank]
        exact ⟨by simpa [placed,relabel] using u,gu⟩
      have prev : Prev (slot V-3) (V ++ S (slot V)) φ (stem++(D++[t])) := fun W c hW X st re => by
        rw [← place_at]
        exact (ih X st hW re hV).1
      have good : ∀ {m Q W' c}, rawStep (stem++(D++[t])) m = some Q → Q = stem ++ W' →
          Block W' c → Good (φ c) := fun {m Q W' c} st e hW => by
        subst e
        exact (ih _ ⟨m,st⟩ hW (.refl _) hV).2
      have v := k.root.valid
      rw [←List.append_assoc] at v
      rcases Form.view (rowAt_last v) (k.linked t (by simp)) with z|⟨p,lo,fit,rfl⟩
      · refine ⟨by rw [place_at]; exact transfer_m u k z prev,?_⟩
        obtain ⟨z',g,s⟩ := upper_calls (pivot:=slot V-3) u k z
        obtain ⟨Q,j,q⟩ := rank_m z' k.rank
        have st : rawStep (stem++(D++[t])) 0 = some Q := by simpa [rawStep,z'] using j
        obtain ⟨W',e,b'⟩ := same_block k.root q st (j ▸ s)
        exact good st e b'
      rcases lo.eq_or_lt with e|l
      · subst p
        obtain ⟨c,j,e⟩ := k.prefix
        have small : ∀ ⦃V φ⦄, K V φ → Block (V ++ Product.placed S D (slot V)) (φ c) ∧ Good (φ c) := by
          intro V φ hV
          obtain ⟨y,st,re⟩ := reach_tail e fun h => by
            have := congrArg List.length h
            simp at this
          exact ih y st j re hV
        rw [hasRankRaw_unique k.rank j.first.rank]
        have q := F.close j small hV
        refine ⟨?_,q.2⟩
        have pS := sg.pos h4
        have ju : jump (slot V-3) (V ++ S (slot V)).length 3 = slot V := by
          have := slot_eq V
          simp only [jump,if_true,List.length_append]
          omega
        rw [place_at,layer_node (by simp) le_rfl,ju,← place_at]
        exact q.1
      · obtain ⟨_,j,_⟩ := k.prefix
        obtain ⟨z,g⟩ := node_tags (pivot:=slot V-3) (U:=V ++ S (slot V)) (D:=D)
          (by omega : 3≤p) (show 4 ≤ (stem++D).length+1 by simp)
        obtain ⟨bl,f,co,ch⟩ := lim_step (F.cont hV) u k z g
          (fun m=>later_calls u j.root.valid j.linked l fit (by simp) (m+1)) prev
        refine ⟨by rw [place_at]; exact bl,?_⟩
        rw [co]
        refine F.sup _ fun m => ?_
        obtain ⟨Q,W',st,e,b'⟩ := ch m
        exact good st e b'

/-- **A letter after any segment.** -/
theorem over_rank (sg : Segment S) (F : OverFrame S K Good) (k : Block W b) (h : K V φ) :
    Block (V ++ Product.placed S W (slot V)) (φ b) ∧ Good (φ b) :=
  over_acc sg F (raw_calls_accessible k.rank) k (.refl _) h

end LogicUnity.CrossRepo.BOPath.Above.Product

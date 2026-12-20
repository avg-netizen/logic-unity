import LogicUnity.CrossRepo.JointPinsClosureBoundary

/-!
# Project higher motions through an interval of consecutive least tops

For a level `t`, suppose any motion across the boundary of its closed
initial segment starts in its final age interval. For a row with a
moving prefix in that segment, one can replace the entire tail by
arbitrary common markers from consecutive levels above `t`.

The response fixes `t` and sends each higher marker weakly upwards.
Restore the higher markers to their old positions. Every mixed test
row has a fixed upper tail and the same argument applies at its
strictly lower, restored roof.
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


def FirstInterval (t : Ω) : Prop :=
  ∀ n (x y : ℕ → Ω), E n x y → t < y n → ∀ i < n,
    y i ≤ t → x i < y i → EndAt (x i) t

def ThroughLevels (t a : Ω) : Prop := ∀ u, t < u → u < a → Level u

include hreg in
theorem FirstInterval.bounds (I : FirstInterval t) (e : E n x y) (top : t < y n)
    {i : ℕ} (j : i < n) (v : y i ≤ t) (d : x i < y i)
    (G : Finset Ω) (low : ∀ p ∈ G, p < y n) :
    ∃ f, Response n x y E E G f ∧ (∀ r ∈ G, r ≤ t → f r ≤ t) ∧
      ∀ r ∈ G, Level r → r ≤ f r := by
  classical
  let U := G.filter Level
  have w (p : {a // a ∈ U}) := (show Level p.val from
    (Finset.mem_filter.mp p.property).2).test (z:=x 0) (x n)
  choose W mem bound guard using w
  let P := U.attach.biUnion W
  let A := insert (o) (insert (y i) (insert t (G ∪ P)))
  have iy : y i ∈ A := by simp [A]
  have io : o ∈ A := by simp [A]
  have it : t ∈ A := by simp [A]
  have sub : G ⊆ A := fun _ u => by simp [A,u]
  obtain ⟨g,H⟩ := e.respond A (by
    intro a u
    simp only [A,Finset.mem_insert,Finset.mem_union] at u
    rcases u with rfl|rfl|rfl|u|u
    · exact (botElem_le hreg _).trans_lt top
    · exact v.trans_lt top
    · exact top
    · exact low _ u
    obtain ⟨p,_,b⟩ := Finset.mem_biUnion.mp u
    exact (bound p _ b).trans_lt (low _ (Finset.mem_filter.mp p.property).1))
  have R : PosCopy (x n) (x 0) A g := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have U0 := I _ _ _ e top _ j v d
  have V : EndAt (y i) t :=
    ⟨v,U0.2.1,fun _ l h => U0.2.2 _ l (d.le.trans h)⟩
  have r := (V.age hreg ((botElem_le hreg _).trans_lt d)).map R io iy it
  have gyi := H.pin _ j.le iy
  have gt : g t ≤ t := r.blocks U0.2.1 (gyi.le.trans U0.1)
  have K := R.restrict sub
  refine ⟨g,⟨K.mono,K.fix,fun _ j m => H.pin _ j (sub m),K.bound,K.keep⟩,?_,?_⟩
  · intro a u b
    rcases b.eq_or_lt with rfl|b
    · exact gt
    exact (H.mono _ (sub u) _ it b).le.trans gt
  intro a u l
  let p : {a // a ∈ U} := ⟨a, Finset.mem_filter.mpr ⟨u,l⟩⟩
  refine guard p A ?_ g R
  intro z m
  have b : z ∈ P := Finset.mem_biUnion.mpr ⟨p,Finset.mem_attach _ _,m⟩
  simp [A,b]

/-- Keep the old prefix before `s` and use `z` on and after `s`. -/
def tailAt (s : ℕ) (x z : ℕ → Ω) (i : ℕ) := if i < s then x i else z i

def HighList (t : Ω) (s n : ℕ) (z : ℕ → Ω) : Prop :=
  (∀ i, s ≤ i → i ≤ n → t < z i) ∧
    ∀ i j, s ≤ i → i < j → j ≤ n → z i < z j

omit [WellFoundedLT Ω] in
theorem tailAt_inc (v : ∀ i j, i < j → j ≤ n → x i < x j)
    (low : ∀ i < s, x i ≤ t) (high : HighList t s n z) :
    ∀ i j, i < j → j ≤ n → tailAt s x z i < tailAt s x z j := by
  intro i j ij jn
  simp only [tailAt]
  rcases lt_or_ge j s with b|b
  · rw [if_pos (ij.trans b),if_pos b]; exact v _ _ ij jn
  rw [if_neg b.not_gt]
  rcases lt_or_ge i s with a|a
  · rw [if_pos a]; exact (low _ a).trans_lt (high.1 _ b jn)
  rw [if_neg a.not_gt]; exact high.2 _ _ a ij jn

theorem tailAt_shape (e : E n x y) (sn : s ≤ n) (low : ∀ i < s, y i ≤ t)
    (high : HighList t s n z) : Shape n (tailAt s x z) (tailAt s y z) := by
  refine ⟨tailAt_inc e.shape.left (fun i v =>
    (e.shape.le _ (v.le.trans sn)).trans (low i v)) high,tailAt_inc e.shape.right low high,?_⟩
  intro i j
  simp only [tailAt]
  split
  · exact e.shape.le _ j
  exact le_rfl

theorem split_above (l : Level t) (e : E n x y) (h : t < y n)
    (levels : ∀ a, t < a → a ≤ y n → Level a) :
    ∃ s ≤ n, (∀ i < s, y i ≤ t) ∧ HighList t s n y ∧
      (∀ i, s ≤ i → i ≤ n → x i = y i) := by
  have ex : ∃ i, t < y i := ⟨n,h⟩
  let s := Nat.find ex
  have sn : s ≤ n := Nat.find_min' ex h
  have big (i) (a : s ≤ i) (v : i ≤ n) : t < y i := by
    have g : t < y s := Nat.find_spec ex
    rcases a.eq_or_lt with rfl|d
    · exact g
    exact g.trans (e.shape.right _ _ d v)
  refine ⟨s,sn,fun i b => le_of_not_gt (Nat.find_min ex b),
    ⟨big,fun _ _ _ d g => e.shape.right _ _ d g⟩,?_⟩
  intro i a v
  have yi : y i ≤ y n := v.eq_or_lt.elim
    (fun k => (congrArg y k).le) (fun k => (e.shape.right _ _ k le_rfl).le)
  have k := levels (x i) (Level.above l e v (big i a v)) ((e.shape.le _ v).trans yi)
  exact (e.shape.le _ v).eq_or_lt.resolve_right
    (fun b => (lt_irrefl _ (Level.above k e v b)))

include hreg in
theorem project_tail (l : Level t) (I : FirstInterval t) (e : E n x y) (sn : s ≤ n)
    (low : ∀ i < s, y i ≤ t) (high : HighList t s n z) (cap : z n ≤ y n)
    (flat : ThroughLevels t (z n)) :
    E n (tailAt s x z) (tailAt s y z) := by
  classical
  suffices main : ∀ a : Ω, ∀ n (x y z : ℕ → Ω), E n x y →
      ∀ s ≤ n, (∀ i < s, y i ≤ t) → HighList t s n z → z n ≤ y n →
        ThroughLevels t (z n) → z n = a → E n (tailAt s x z) (tailAt s y z) from
    main _ n x y z e _ sn low high cap flat rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro n x y z e s sn small big cap levels eq
    subst a
    have sh := tailAt_shape e sn small big
    by_cases moves : ∃ i < s, x i < y i
    case neg =>
      refine (E.refl sh.left).congr (fun _ _ => rfl) ?_
      intro i j
      simp only [tailAt]
      split
      next v => exact (e.shape.le _ j).eq_or_lt.resolve_right (fun g => moves ⟨i,v,g⟩)
      rfl
    obtain ⟨i,v,m⟩ := moves
    have hi := big.1 n sn le_rfl
    have pos : 0 < s := Nat.zero_lt_of_lt v
    refine unfold_E.mpr ⟨sh,?_⟩
    intro F low
    rw [tailAt,if_neg sn.not_gt] at low
    obtain ⟨f,R,lo,up⟩ := FirstInterval.bounds hreg I e (hi.trans_le cap)
      (v.trans_le sn) (small i v) m F (fun _ j => (low _ j).trans_le cap)
    let g (r : Ω) := if r ≤ t then f r else r
    have left {r : Ω} (b : r ≤ t) : g r = f r := if_pos b
    have right {r : Ω} (b : t < r) : g r = r := if_neg b.not_ge
    refine ⟨g,?_,?_,?_,?_,?_⟩
    · intro p j q k d
      rcases le_or_gt q t with a|a
      · rw [left (d.le.trans a),left a]
        exact R.mono _ j _ k d
      rw [right a]
      rcases le_or_gt p t with b|b
      · rw [left b]; exact (lo p j b).trans_lt a
      rw [right b]; exact d
    · intro p j b
      rw [tailAt,if_pos pos] at b
      rw [left ((b.le.trans (e.shape.le _ (Nat.zero_le _))).trans (small _ pos))]
      exact R.fix p j b
    · intro k d w
      rcases lt_or_ge k s with b|b
      · simp only [tailAt, if_pos b] at w ⊢
        rw [left (small k b)]; exact R.pin _ d w
      simp only [tailAt,if_neg b.not_gt]
      exact right (big.1 _ b d)
    · intro p j
      rw [tailAt,if_neg sn.not_gt]
      rcases le_or_gt p t with b|b
      · rw [left b]; exact (lo p j b).trans_lt hi
      rw [right b]; exact low _ j
    intro m u w H mem
    have H' := R.keep _ _ _ H mem
    rcases le_or_gt (w m) t with b|b
    · have sm (i) (j : i ≤ m) : w i ≤ t := by
        rcases j.eq_or_lt with rfl|d
        · exact b
        exact (H.shape.right _ _ d le_rfl).le.trans b
      exact H'.congr (fun i j => (left ((H.shape.le _ j).trans (sm i j))).symm)
        (fun i j => (left (sm _ j)).symm)
    have wm := low _ (mem m le_rfl).2
    have lv (a : Ω) (p : t < a) (q : a ≤ w m) := levels a p (q.trans_lt wm)
    obtain ⟨r,rm,before,after,same⟩ := split_above l H b lv
    have be (i) (j : i < r) : (f ∘ w) i ≤ t :=
      lo _ (mem _ (j.le.trans rm)).2 (before _ j)
    have re := ih _ wm m (f ∘ u) (f ∘ w) w H' r rm be after
      (up _ (mem _ le_rfl).2 (lv _ b le_rfl))
      (fun a p q => levels a p (q.trans wm)) rfl
    refine re.congr ?_ ?_
    · intro i j
      rcases lt_or_ge i r with h|h
      · simp only [tailAt,if_pos h,Function.comp_apply,
          left ((H.shape.le _ j).trans (before _ h))]
      simp only [tailAt,if_neg h.not_gt,Function.comp_apply,same _ h j,right (after.1 _ h j)]
    intro i j
    rcases lt_or_ge i r with h|h
    · simp only [tailAt,if_pos h,Function.comp_apply,left (before _ h)]
    simp only [tailAt,if_neg h.not_gt,Function.comp_apply,right (after.1 _ h j)]

include hreg in
theorem project_motion (l : Level t) (I : FirstInterval t) (u : Motion d b p q)
    (low : q ≤ t) (h : t < a) (k : a ≤ b) (flat : ThroughLevels t a) :
    Motion d a p q := by
  have low' : ∀ i < 2, triple d q b i ≤ t := by
    intro i j
    interval_cases i
    · exact (u.lo.trans u.1).le.trans low
    exact low
  have high : HighList t 2 2 (fun _ => a) :=
    ⟨fun _ _ _ => h,by omega⟩
  have g := project_tail hreg l I u.2 le_rfl low' high k flat
  exact ⟨u.1,g.congr (fun i j => by interval_cases i <;> rfl)
    (fun i j => by interval_cases i <;> rfl)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.project_tail
#print axioms LogicUnity.CrossRepo.JointPinsClosure.project_motion


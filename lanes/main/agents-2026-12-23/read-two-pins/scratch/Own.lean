import LogicUnity.CrossRepo.RoadClosureETwoPins
import LogicUnity.CrossRepo.JointPinsLowerCutClosure
/-! Second reading of `RoadClosureETwoPins`. Scratch, no module: the sufficient condition in other words, derived from it, and its place among the older conditions. -/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.ReadTwoPins
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneParamThreshold RoadELeast RoadClosureETwoPins
open JointPinsCutPrefixLowering (PinnedDownIn PinnedBelowIn)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- g is increasing on V and sends rows over V to rows. -/
def Forward (V : Finset Ω) (g : Ω → Ω) : Prop :=
  (∀ x ∈ V, ∀ y ∈ V, x < y → g x < g y) ∧
    ∀ n u v, E n u v → (∀ i ≤ n, u i ∈ V ∧ v i ∈ V) → E n (g ∘ u) (g ∘ v)
/-- p is a wall, in plain words. -/
def PlainWall (p : Ω) : Prop :=
  (∃ V : Finset Ω, p ∈ V ∧ (∀ z ∈ V, z ≤ p) ∧ ∀ g, Forward V g → p ≤ g p) ∧
    ∀ n x y, E n x y → p < y n → ∀ i ≤ n, y i ≤ p → x i = y i

theorem forward_iff {V : Finset Ω} {g : Ω → Ω} : Forward V g ↔ PosMap V g := ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩
theorem wall_iff {p : Ω} : PlainWall p ↔ Wall p :=
  ⟨fun ⟨⟨V,a,b,c⟩,d⟩ => ⟨⟨V,a,b,fun g h => c g (forward_iff.mpr h)⟩,fun n x y e l i j => d n x y e l i j.le⟩,
    fun ⟨⟨V,a,b,c⟩,d⟩ => ⟨⟨V,a,b,fun g h => c g (forward_iff.mp h)⟩,fun n x y e l i j k =>
      d n x y e l i (j.lt_of_ne fun h => ((h ▸ l).not_ge k)) k⟩⟩

/-- **The sufficient condition in other words**, from `stageOne_eq_coreLimit_of_cofinal_walls`. -/
theorem mine (hreg : OmegaRegular Ω)
    (H : ∀ e < (iterCore hreg 1).1, ∃ p, e ≤ p ∧ p < (iterCore hreg 1).1 ∧ PlainWall p) :
    ∀ F : Finset Ω, ∃ h, Forward F h ∧ ∀ x ∈ F, h x < (iterCore hreg 1).1 ∧ (x < (iterCore hreg 1).1 → h x = x) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have e := stageOne_eq_coreLimit_of_cofinal_walls hreg fun e l => (H e l).imp fun _ h => ⟨h.1,h.2.1,wall_iff.mp h.2.2⟩
  intro F
  obtain ⟨h,a,b,c,d⟩ := Core.reflect (coreLimit_isCore hreg) F
  rw [← e] at b c
  exact ⟨h,⟨a,d⟩,fun x i => ⟨c x i,b x i⟩⟩

/-! ### What the hypothesis on pins says -/

/-- `PinnedDownIn q` at q next after p: every point up to p is guarded by points **up to p**. -/
theorem local_guard {p q : Ω} (c : p ⋖ q) (P : PinnedDownIn q) : ∀ a ≤ p, Guard p a := by
  classical
  intro z zp
  obtain ⟨k,D,i,least,v,hv,vi,top⟩ := P z (zp.trans_lt c.lt)
  refine ⟨Finset.univ.image v,vi ▸ Finset.mem_image_of_mem v (Finset.mem_univ i),fun w hw => ?_,fun g hg => ?_⟩
  · obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hw
    exact c.wcovBy.le_of_lt ((hv.1.monotone (Fin.le_last j)).trans_lt top)
  · have := least.2 (g ∘ v) (hv.map (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)) hg.mono hg.keep)
    simpa [Function.comp,vi] using this

/-- The hypothesis of `…_of_cofinal_pinned` gives (P) of A-R1604 at S, in both of its forms. So it is at least as strong as (P). -/
theorem gives_P (hreg : OmegaRegular Ω)
    (H : ∀ e < (iterCore hreg 1).1, ∃ p q, e ≤ p ∧ p < (iterCore hreg 1).1 ∧ p ⋖ q ∧ PinnedDownIn q) :
    PinnedDownIn (iterCore hreg 1).1 ∧ PinnedDown (iterCore hreg 1).1 := by
  have h : PinnedDownIn (iterCore hreg 1).1 := fun a l => by
    obtain ⟨p,q,ap,pS,c,P⟩ := H a l
    exact (P a (ap.trans_lt c.lt)).mono (JointPinsCutPrefixLowering.cut_le_stageOne_of_pinnedDownIn hreg P)
  exact ⟨h,fun a l => (h a l).to_pinnedBelow⟩

/-! ### Its place among the older conditions -/

/-- Above a wall comes a restart point in the sense of A-R1604. -/
theorem relCut {p q : Ω} (W : Wall p) (c : p ⋖ q) : JointPinsOpusRestart.RelCut q := by
  have le {z : Ω} (h : z < q) : z ≤ p := c.wcovBy.le_of_lt h
  intro n x y r s sn lo hi
  have py : p < y s := c.lt.trans_le hi
  have pr : p < y n := by
    rcases sn.eq_or_lt with rfl | k
    · exact py
    · exact py.trans (r.shape.right s n k le_rfl)
  have mv : ∀ i < s, x i = y i := fun i j => W.still n x y r pr i (j.trans_le sn) (le (lo i j))
  refine ⟨mv,fun w _ wq => ?_⟩
  have wp := le wq
  have px (j : ℕ) (h : s + j ≤ n) : p < x (s+j) := by
    by_contra! k
    have t := (W.split r pr).2 _ h k
    have : y s ≤ y (s+j) := by
      rcases Nat.eq_zero_or_pos j with rfl | z
      · exact le_rfl
      · exact (r.shape.right s (s+j) (by omega) h).le
    exact (py.trans_le this).not_ge (t ▸ k)
  have py' (j : ℕ) (h : s + j ≤ n) : p < y (s+j) := (px j h).trans_le (r.shape.le _ h)
  have e : s + (n-s) = n := by omega
  refine W.exchange _ rfl r pr (m := n-s+1) ?_ (congrArg x e) (congrArg y e) (.inl wp) fun i h => ?_
  · refine ⟨fun i j ij jn => ?_,fun i j ij jn => ?_,fun i j => ?_⟩
    · obtain ⟨j,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
      cases i with
      | zero => exact wp.trans_lt (px j (by omega))
      | succ i => exact r.shape.left _ _ (by omega) (by omega)
    · obtain ⟨j,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
      cases i with
      | zero => exact wp.trans_lt (py' j (by omega))
      | succ i => exact r.shape.right _ _ (by omega) (by omega)
    · cases i with
      | zero => exact le_rfl
      | succ i => exact r.shape.le _ (by omega)
  · cases i with
    | zero => exact .inl ⟨rfl,wp⟩
    | succ i => exact .inr ⟨s+i,by omega,py' i (by omega),rfl,rfl⟩

/-- **What a wall is in the older terms**: the next point is a restart point (`RelCut`), and p is guarded by points up to p. -/
theorem wall_is {p q : Ω} (c : p ⋖ q) : Wall p ↔ Guard p p ∧ JointPinsOpusRestart.RelCut q := by
  classical
  refine ⟨fun W => ⟨W.top,relCut W c⟩,fun ⟨g,R⟩ => ⟨g,fun n x y r py i hi yp => ?_⟩⟩
  have up {z : Ω} (h : p < z) : q ≤ z := le_of_not_gt fun k => c.2 h k
  have ex : ∃ s, q ≤ y s := ⟨n,up py⟩
  have below {j : ℕ} (h : j < Nat.find ex) : y j < q := lt_of_not_ge (Nat.find_min ex h)
  refine (R n x y r (Nat.find ex) (Nat.find_min' ex (up py)) (fun j h => below h) (Nat.find_spec ex)).1 i ?_
  by_contra! k
  have : y (Nat.find ex) ≤ y i := by
    rcases k.eq_or_lt with e | l
    · rw [e]
    · exact (r.shape.right _ _ l hi.le).le
  exact (c.lt.trans_le ((Nat.find_spec ex).trans this)).not_ge yp

/-- So the theorem on walls also follows from the older one on cofinal restart points (`…_cofinal_relCut_bare`). -/
theorem from_old (hreg : OmegaRegular Ω)
    (H : ∀ e < (iterCore hreg 1).1, ∃ p, e ≤ p ∧ p < (iterCore hreg 1).1 ∧ Wall p) : (iterCore hreg 1).1 = coreLimit hreg := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine JointPinsLowerCutClosure.stageOne_eq_coreLimit_of_cofinal_relCut_bare hreg fun w l => ?_
  obtain ⟨p,wp,pS,W⟩ := H w l
  obtain ⟨q,pq,m⟩ := (wellFounded_lt (α:=Ω)).has_min {z | p < z} (exists_gt p)
  have c : p ⋖ q := ⟨pq,fun z a b => m z a b⟩
  exact ⟨q,wp.trans_lt pq,le_of_not_gt fun h => c.2 pS h,relCut W c⟩

/-- A wall is a hard wall: no point up to p reaches past p. This uses the first field only. -/
theorem hard {p : Ω} (W : Wall p) {n : ℕ} {x y : ℕ → Ω} (r : E n x y) (h : p < y n) : p < x n := (W.split r h).1

/-! ### The law for two pins -/

/-- The law with b < B is the case "width 2, both fixed pins" of (L) at B (`LowerBelow`). -/
theorem law_of_L {B e₀ e₁ a₀ a₁ s b : Ω} (L : JointPinsOpusLowerCut.LowerBelow B) (l : b < B) (r : Two a₀ a₁ s b)
    (h : e₀ < e₁) (h₀ : e₀ ≤ a₀) (h₁ : e₁ ≤ a₁) : Two e₀ e₁ s b := by
  have as : a₁ < s := r.shape.left 1 2 (by omega) (by omega)
  have sb : s ≤ b := r.shape.le 2 le_rfl
  have eB : e₁ < B := (h₁.trans_lt (as.trans_le sb)).trans l
  refine (L 2 _ _ r l 2 le_rfl (fun i j => by interval_cases i <;> rfl) (cons e₀ fun _ => e₁) (fun i j ij jr => ?_)
    (fun i j => ?_) (fun i j => ?_)).congr (fun i j => ?_) (fun i j => ?_)
  · obtain rfl : j = 1 := by omega
    obtain rfl : i = 0 := by omega
    exact h
  · interval_cases i
    exacts [h.trans eB,eB]
  · interval_cases i
    exacts [h₀,h₁]
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

/-- What is proved of the law, in one statement. Left over: a₀ < e₁ < a₁ and no wall p with e₁ ≤ p < s. -/
theorem cases_done {e₀ e₁ a₀ a₁ s b : Ω} (r : Two a₀ a₁ s b) (h : e₀ < e₁) (h₀ : e₀ ≤ a₀)
    (c : e₁ = a₁ ∨ e₁ ≤ a₀ ∨ ∃ p, Wall p ∧ e₁ ≤ p ∧ p < s) : Two e₀ e₁ s b := by
  rcases c with rfl | k | ⟨p,W,k,l⟩
  exacts [two_first r h₀,two_head r h k,two_wall W r h k l]

#print axioms mine
#print axioms gives_P
#print axioms local_guard
#print axioms relCut
#print axioms wall_is
#print axioms from_old
#print axioms law_of_L
#print axioms cases_done
end LogicUnity.CrossRepo.ReadTwoPins

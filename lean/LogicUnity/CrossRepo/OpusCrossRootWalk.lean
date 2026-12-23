import LogicUnity.CrossRepo.RoadCrossRootCalcTower

/-!
# Every additively principal ordinal below a linked block is met by in-place descent

* `split_other`: the calls of a linked block that is not an initial node.
* `principal`: the rank of a linked block is a power of `ω`.
* `reach_rank`: in-place descent meets every power of `ω` up to the rank of the block.
* `reach_init`: it meets the initial node over a block of rank `a` as soon as `a * ω` fits.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.PrincipalDescent
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {P Q U V W D B X : Pat} {a b x z : O} {p i m pivot : ℕ} {t : Row × ℕ}

theorem split_other (k : Block V b) (w : ¬InitialNode V) :
    V = [] ∨ (∃ W, StepR rawStep (stem++W) (stem++V) ∧ Block W b ∧ InPlace V W) ∨
      ∃ (f : ℕ → O) (W : ℕ → Pat), b = ⨆ m, f m ∧
        ∀ m, StepR rawStep (stem++W m) (stem++V) ∧ Block (W m) (f m) ∧ f m < b ∧
          InPlace V (W m) := by
  rcases RawTransientClosure.nil_or_last V with rfl|⟨D,t,rfl⟩
  · exact .inl rfl
  right
  have v := k.root.valid
  rw [←List.append_assoc] at v
  rcases Form.view (RawAffineTransient.rowAt_last v) (k.linked t (by simp)) with z|⟨p,lo,fit,rfl⟩
  · left
    obtain ⟨c,_,s⟩ := upper_calls (pivot:=0) Product.unit k z
    obtain ⟨Q,e,r⟩ := rank_m c k.rank
    obtain ⟨W,rfl,_,l⟩ := s Q e
    have st : rawStep (stem++(D++[t])) 0 = some (stem++W) := by simp [rawStep,c,e]
    exact ⟨W,⟨0,st⟩,⟨l,k.root.child st,r⟩,.upper z e (.refl _)⟩
  · right
    rcases lo.eq_or_lt with rfl|lo
    · exact (w ⟨_,rfl⟩).elim
    obtain ⟨_,j,_⟩ := k.prefix
    have big : 4 ≤ slot D := by rw [slot_eq]; omega
    obtain ⟨z,_⟩ := node_tags (pivot:=0) (U:=[]) (D:=D) (by omega : 3≤p) big
    obtain ⟨f,q,u,d,r⟩ := rank_lim z k.rank
    have strict (m : ℕ) : f m < b :=
      (lt_add_of_pos_right _ omega0_pos).trans_le
        (limit_gap k.root.valid k.root.stable k.root.free k.rank (r m) z (d m))
    have h : ∀ m, ∃ W, q m = stem++W ∧ Linked W := by
      intro m
      obtain ⟨W,eq,_,l⟩ := later_calls (pivot:=0) Product.unit j.root.valid j.linked lo fit big
        (m+1) _ (d m)
      exact ⟨W,eq,l⟩
    choose W eq l using h
    refine ⟨f,W,u,fun m => ?_⟩
    have dm : E (stem++(D++[nodeRow p (slot D)])) (m+1) = some (stem++W m) := by
      rw [← eq m]; exact d m
    have z' : Raw.case (stem++(D++[nodeRow p (slot D)])) = .limit := z
    have st : rawStep (stem++(D++[nodeRow p (slot D)])) m = some (stem++W m) := by
      simp only [rawStep,z']
      exact dm
    exact ⟨⟨m,st⟩,⟨l m,k.root.child st,eq m ▸ r m⟩,strict m,.node lo fit dm (.refl _)⟩

theorem unit_rank (k : Block ([] : Pat) b) : b = 1 := hasRankRaw_unique k.rank Product.unit.rank

theorem principal (k : Block V b) : ∃ g : O, b = ω^g := by
  refine linked_induction (C:=fun _ b => ∃ g : O, b = ω^g) ?_ ?_ k
  · rintro D a _ ⟨g,rfl⟩
    exact ⟨g+1,by rw [opow_add,opow_one]⟩
  intro V b k w ih
  rcases split_other k w with rfl|⟨W,st,hW,_⟩|⟨f,W,e,h⟩
  · exact ⟨0,by rw [unit_rank k,opow_zero]⟩
  · exact ih hW st (.refl _)
  · have q (m : ℕ) : ∃ g : O, f m = ω^g := ih (h m).2.1 (h m).1 (.refl _)
    choose g hg using q
    refine ⟨⨆ m, g m,?_⟩
    rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,e]
    exact iSup_congr hg

theorem pow_mono {g h : O} : (ω:O)^g ≤ ω^h ↔ g ≤ h :=
  (isNormal_opow one_lt_omega0).strictMono.le_iff_le

theorem pow_lt {g h : O} : (ω:O)^g < ω^h ↔ g < h :=
  (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt

/-- In-place descent meets every power of `ω` up to the rank of the block. -/
theorem reach_rank (k : Block X x) : ∀ g : O, ω^g ≤ x → ∃ D, InPlace X D ∧ Block D (ω^g) := by
  refine linked_induction (C:=fun X x => ∀ g : O, ω^g ≤ x → ∃ D, InPlace X D ∧ Block D (ω^g))
    ?_ ?_ k
  · intro D a h ih g le
    obtain ⟨d,rfl⟩ := principal h
    rcases le.eq_or_lt with e|l
    · exact ⟨_,.refl _,e ▸ h.first⟩
    have l' : g ≤ d := by
      rw [show (ω:O)^d*ω = ω^(d+1) by rw [opow_add,opow_one],pow_lt] at l
      exact Order.lt_succ_iff.mp l
    obtain ⟨E',q,r⟩ := ih g (pow_mono.mpr l')
    exact ⟨E',.pre (List.prefix_append _ _) q,r⟩
  intro V b k w ih g le
  rcases le.eq_or_lt with e|l
  · exact ⟨_,.refl _,e ▸ k⟩
  rcases split_other k w with rfl|⟨W,st,hW,q⟩|⟨f,W,e,h⟩
  · rw [unit_rank k] at l
    exact absurd l (not_lt.mpr (Order.one_le_iff_pos.mpr (opow_pos g omega0_pos)))
  · obtain ⟨D,r,s⟩ := ih hW st (.refl _) g le
    exact ⟨D,q.trans r,s⟩
  · rw [e] at l
    obtain ⟨m,l⟩ := Ordinal.lt_iSup_iff.mp l
    obtain ⟨_,hW,_,q⟩ := h m
    obtain ⟨D,r,s⟩ := ih hW (h m).1 (.refl _) g l.le
    exact ⟨D,q.trans r,s⟩

/-- In-place descent meets the initial node over a block of rank `ω^g` once its rank fits. -/
theorem reach_init (k : Block X x) : ∀ g : O, ω^g*ω ≤ x →
    ∃ V, InPlace X (V++[nodeRow 3 (slot V)]) ∧ Block V (ω^g) := by
  refine linked_induction (C:=fun X x => ∀ g : O, ω^g*ω ≤ x →
    ∃ V, InPlace X (V++[nodeRow 3 (slot V)]) ∧ Block V (ω^g)) ?_ ?_ k
  · intro D a h ih g le
    obtain ⟨d,rfl⟩ := principal h
    rw [show (ω:O)^d*ω = ω^(d+1) by rw [opow_add,opow_one],
      show (ω:O)^g*ω = ω^(g+1) by rw [opow_add,opow_one],pow_mono] at le
    have l' : g ≤ d := by simpa using le
    rcases l'.eq_or_lt with rfl|l
    · exact ⟨D,.refl _,h⟩
    obtain ⟨V,q,r⟩ := ih g (by
      rw [show (ω:O)^g*ω = ω^(g+1) by rw [opow_add,opow_one],pow_mono]
      exact Order.succ_le_iff.mpr l)
    exact ⟨V,.pre (List.prefix_append _ _) q,r⟩
  intro V b k w ih g le
  rcases split_other k w with rfl|⟨W,st,hW,q⟩|⟨f,W,e,h⟩
  · rw [unit_rank k] at le
    have : (ω:O) ≤ ω^g*ω := by
      simpa using mul_le_mul_left (Order.one_le_iff_pos.mpr (opow_pos g omega0_pos)) (ω:O)
    exact absurd (this.trans le) (not_le.mpr one_lt_omega0)
  · obtain ⟨D,r,s⟩ := ih hW st (.refl _) g le
    exact ⟨D,q.trans r,s⟩
  · by_cases c : ∃ m, ω^g*ω ≤ f m
    · obtain ⟨m,c⟩ := c
      obtain ⟨_,hW,_,q⟩ := h m
      obtain ⟨D,r,s⟩ := ih hW (h m).1 (.refl _) g c
      exact ⟨D,q.trans r,s⟩
    exfalso
    have small (m : ℕ) : f m ≤ ω^g := by
      obtain ⟨d,hd⟩ := principal (h m).2.1
      have l := not_le.mp fun y => c ⟨m,y⟩
      rw [hd,show (ω:O)^g*ω = ω^(g+1) by rw [opow_add,opow_one],pow_lt] at l
      rw [hd]
      exact pow_mono.mpr (Order.lt_succ_iff.mp l)
    have bad : ω^g*ω ≤ ω^g := le.trans (e ▸ Ordinal.iSup_le small)
    rw [show (ω:O)^g*ω = ω^(g+1) by rw [opow_add,opow_one],pow_mono] at bad
    exact absurd (Order.succ_le_iff.mp bad) (lt_irrefl _)

/-- An epsilon number below an epsilon number leaves room for the initial node. -/
theorem init_fits (ea : (ω:O)^a = a) (ez : (ω:O)^z = z) (l : a < z) : a*ω ≤ z := by
  have h : (ω:O)^a*ω = ω^(a+1) := by rw [opow_add,opow_one]
  rw [ea] at h
  rw [h,← ez,pow_mono]
  exact Order.succ_le_iff.mpr l

theorem reach_eps (k : Block X x) (ex : (ω:O)^x = x) (ea : (ω:O)^a = a) (l : a < x) :
    ∃ V, InPlace X (V++[nodeRow 3 (slot V)]) ∧ Block V a := by
  have h := reach_init k a (by rw [ea]; exact init_fits ea ex l)
  rwa [ea] at h

theorem reach_eps_le (k : Block X x) (ea : (ω:O)^a = a) (l : a ≤ x) :
    ∃ V, InPlace X V ∧ Block V a := by
  have h := reach_rank k a (by rwa [ea])
  rwa [ea] at h

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.PrincipalDescent

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.PrincipalDescent.reach_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.PrincipalDescent.reach_init

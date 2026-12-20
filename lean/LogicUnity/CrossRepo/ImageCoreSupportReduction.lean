import LogicUnity.CrossRepo.ImageCoreCofinalLiftSignedSupport
import LogicUnity.CrossRepo.ImageCoreCofinalLiftRootedLoss
import LogicUnity.CrossRepo.ImageCoreCofinalLiftAlternatives
import LogicUnity.CrossRepo.ImageCoreHighLossCompression

/-!
# Self-contained support, reach-threshold vanishing, and rooted positive-support reduction

This file sharpens the `VaryingSupport` and `PositiveSupport` reductions for the
`I`-side `ImageCore` frontier (`D = leastPosCoreI reg`, `C = leastCoreI reg`):

1. `SelfPositiveSupport d H` (`∀ x ∈ H, PositiveSupport d H x`) is self-contained
   and implies `VaryingSupport d H`. The filtered positive support of any `F`
   satisfies `SelfPositiveSupport d H` and retains every `Holes` row on `F`.
2. For any nonempty `VaryingSupport D F` (resp. `SelfPositiveSupport D H`), the
   minimum element is itself a terminal head reaching `J` (resp.
   `stepUp reg (crest reg J)`), and the support has cardinality at least `2`.
3. Reach-threshold vanishing:
   - If every `x ∈ F` has `reachMax reg x < J`, then `VaryingSupport D F` forces
     `F = ∅`, and `TerminalType F` is eventually constant below `D`.
   - If every `x ∈ H` fails `TerminalHead reg (stepUp reg (crest reg J)) x`
     (in particular if `reachMax reg x < stepUp reg (crest reg J)`), then
     `SelfPositiveSupport D H` forces `H = ∅`, eliminating `HighLoss D F G`
     under `CofinalSignedCopy reg D`.
   - Globally, `∀ a < D, reachMax reg a < J` (in particular `J = D`) reduces
     `D = C` to `CofinalSignedCopy reg D` (and `J = D` reduces `D = C` to
     `MoveFirst reg`), while `D ≤ stepUp reg (crest reg J)` collapses
     `(∃ F G, HighLoss D F G)` to `¬ CofinalSignedCopy reg D`.
4. Exact `HighLoss` dichotomy and simultaneous rooted-linked + self-positive-support
   reduction under `¬ Contact D`.
-/

namespace LogicUnity.CrossRepo.ImageCoreSupportReduction

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreHighLossCompression ImageCoreCofinalLift

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

def SelfPositiveSupport (d : Ω) (H : Finset Ω) : Prop :=
  ∀ x ∈ H, PositiveSupport d H x

theorem SelfPositiveSupport.varyingSupport (h : SelfPositiveSupport d H) :
    VaryingSupport d H := by
  intro x hx
  obtain ⟨xs, l, all, ho, mem⟩ := h x hx
  exact ⟨xs, l, all, .inl ho, mem⟩

theorem positive_support_self (d : Ω) (F : Finset Ω) :
    ∃ H ⊆ F, SelfPositiveSupport d H ∧ (∀ x, x ∈ H ↔ PositiveSupport d F x) ∧
      ∀ xs l, (∀ x ∈ xs, x ∈ F) → Holes d xs l → ∀ x ∈ xs, x ∈ H := by
  classical
  let H := F.filter (PositiveSupport d F)
  have keep : ∀ xs l, (∀ x ∈ xs, x ∈ F) → Holes d xs l → ∀ x ∈ xs, x ∈ H :=
    fun xs l k v x i => Finset.mem_filter.mpr ⟨k x i, xs, l, k, v, i⟩
  refine ⟨H, Finset.filter_subset _ _, ?_, ?_, keep⟩
  · intro x hx
    obtain ⟨xs, l, k, v, j⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨xs, l, keep xs l k v, v, j⟩
  · intro x
    refine ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => Finset.mem_filter.mpr ⟨?_, hx⟩⟩
    obtain ⟨_, _, k, _, j⟩ := hx
    exact k _ j

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
local notation "R" => reachRoot reg
local notation "C" => leastCoreI reg

theorem VaryingSupport.min_head (h : VaryingSupport D F) (ne : F.Nonempty) :
    ∃ b ∈ F, J ≤ E (F.min' ne) ∧ Fact [F.min' ne, b, D] 1 ∧ F.min' ne < b := by
  obtain ⟨a, ha, b, hb, hJ, hfact, ham, _⟩ := (h _ (F.min'_mem ne)).interval reg
  have heq : a = F.min' ne := le_antisymm ham (F.min'_le a ha)
  subst heq
  exact ⟨b, hb, hJ, hfact, (triple_shape hfact).1⟩

theorem VaryingSupport.card_ge_two (h : VaryingSupport D F) (ne : F.Nonempty) :
    2 ≤ F.card := by
  obtain ⟨b, hb, _, _, hlt⟩ := VaryingSupport.min_head reg h ne
  have hsub : ({F.min' ne, b} : Finset Ω) ⊆ F := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact F.min'_mem ne
    · rw [Finset.mem_singleton.mp hx]
      exact hb
  have hcard : ({F.min' ne, b} : Finset Ω).card = 2 := Finset.card_pair hlt.ne
  exact hcard ▸ Finset.card_le_card hsub

theorem SelfPositiveSupport.min_head (h : SelfPositiveSupport D H) (ne : H.Nonempty) :
    TerminalHead reg (stepUp reg (crest reg J)) (H.min' ne) := by
  obtain ⟨a, ha, hhead, ham, _⟩ := (h _ (H.min'_mem ne)).interval reg
  have heq : a = H.min' ne := le_antisymm ham (H.min'_le a ha)
  exact heq ▸ hhead

theorem SelfPositiveSupport.card_ge_two (h : SelfPositiveSupport D H) (ne : H.Nonempty) :
    2 ≤ H.card :=
  VaryingSupport.card_ge_two reg h.varyingSupport ne

theorem varyingSupport_empty_of_reachMax_lt (h : VaryingSupport D F)
    (lt : ∀ x ∈ F, E x < J) : F = ∅ := by
  by_contra hne
  have ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨_, _, hJ, _, _⟩ := VaryingSupport.min_head reg h ne
  exact (lt _ (F.min'_mem ne)).not_ge hJ

theorem varyingSupport_empty_of_jump_eq (eq : J = D) (h : VaryingSupport D F)
    (low : ∀ x ∈ F, x < D) : F = ∅ :=
  varyingSupport_empty_of_reachMax_lt reg h (fun x hx => eq ▸ reachMax_lt_D reg (low x hx))

theorem selfPositiveSupport_empty_of_no_terminalHead (h : SelfPositiveSupport D H)
    (no : ∀ x ∈ H, ¬ TerminalHead reg (stepUp reg (crest reg J)) x) : H = ∅ := by
  by_contra hne
  have ne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  exact no _ (H.min'_mem ne) (h.min_head reg ne)

theorem selfPositiveSupport_empty_of_reachMax_lt (h : SelfPositiveSupport D H)
    (lt : ∀ x ∈ H, E x < stepUp reg (crest reg J)) : H = ∅ :=
  selfPositiveSupport_empty_of_no_terminalHead reg h (fun x hx ht => (lt x hx).not_ge ht.1)

theorem terminalType_eventually_eq_of_reachMax_lt
    (lt : ∀ x ∈ F, E x < J) (pd : p < D) :
    ∃ b < D, p ≤ b ∧ ∀ y, b < y → y < D → TerminalType F y = TerminalType F D := by
  obtain ⟨H, hsub, hvar, hkeep⟩ := support_exists D F
  have hH : H = ∅ := varyingSupport_empty_of_reachMax_lt reg hvar (fun x hx => lt x (hsub hx))
  obtain ⟨b, hbD, hpb, htail⟩ := varies_tail F pd
  refine ⟨b, hbD, hpb, fun y hby hyD => (htail y hby hyD).mp ?_⟩
  intro xs l hall hvar_row
  have hne : xs ≠ [] := by
    have hlen := hvar_row.long reg
    intro hempty
    rw [hempty] at hlen
    simp at hlen
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hne
  have hxH : x ∈ H := hkeep xs l hall hvar_row x hx
  rw [hH] at hxH
  exact (Finset.notMem_empty x hxH).elim

theorem highLoss_compress_self_positive (low : ∀ x ∈ F, x < D) (pd : p < D) :
    ∃ H ⊆ F, SelfPositiveSupport D H ∧
      ∃ b < D, p ≤ b ∧ (∀ x ∈ H, x ≤ b) ∧
        ∀ G, HighLoss D F G → HighLoss D (insert b H) G := by
  classical
  obtain ⟨H, hsub, hself, _, hkeep⟩ := positive_support_self D F
  let q := if ne : H.Nonempty then max p (H.max' ne) else p
  have hqD : q < D := by
    dsimp only [q]
    split_ifs with ne
    · exact max_lt pd (low _ (hsub (H.max'_mem ne)))
    · exact pd
  have hpq : p ≤ q := by
    dsimp only [q]
    split_ifs with ne
    · exact le_max_left _ _
    · exact le_rfl
  have hHq : ∀ x ∈ H, x ≤ q := by
    intro x hx
    have ne : H.Nonempty := ⟨x, hx⟩
    dsimp only [q]
    rw [dif_pos ne]
    exact (H.le_max' x hx).trans (le_max_right _ _)
  obtain ⟨b, hbD, hqb, hloss⟩ := holes_support reg low hsub hkeep hqD
  exact ⟨H, hsub, hself, b, hbD, hpq.trans hqb, fun x hx => (hHq x hx).trans hqb, hloss⟩

theorem highLoss_dichotomy (v : HighLoss D F G) (pd : p < D) :
    (∃ b < D, p ≤ b ∧ NoSignedCopyIn reg b D G) ∨
      (∃ H ⊆ F, SelfPositiveSupport D H ∧ H.Nonempty ∧ 2 ≤ H.card ∧
        (∀ x ∈ H, ∀ n, (crest reg)^[n] (R (stepUp reg (crest reg J))) < x) ∧
        ∃ b < D, p ≤ b ∧ (∀ x ∈ H, x ≤ b) ∧ HighLoss D (insert b H) G) := by
  obtain ⟨H, hsub, hself, b, hbD, hpb, hHb, hloss⟩ :=
    highLoss_compress_self_positive reg v.1 pd
  rcases H.eq_empty_or_nonempty with rfl | hne
  · left
    have hsing : HighLoss D {b} G := by simpa using hloss G v
    exact ⟨b, hbD, hpb, (highLoss_singleton_iff_noSignedCopyIn reg hbD v.2.1).mp hsing⟩
  · right
    refine ⟨H, hsub, hself, hne, hself.card_ge_two reg hne, ?_, b, hbD, hpb, hHb, hloss G v⟩
    intro x hx n
    exact (hself x hx).low reg n

theorem no_highLoss_of_cofinal_of_no_terminalHead (u : CofinalSignedCopy reg D)
    (no : ∀ x ∈ F, ¬ TerminalHead reg (stepUp reg (crest reg J)) x) :
    ¬ HighLoss D F G := by
  intro v
  rcases highLoss_dichotomy reg v (botI_lt_leastPosCoreI reg) with
    ⟨b, hbD, _, hno⟩ | ⟨H, hsub, hself, hne, _, _, _⟩
  · obtain ⟨f, hc, hrange⟩ := u G v.2.1 b hbD
    exact hno f hc hrange
  · have hH : H = ∅ :=
      selfPositiveSupport_empty_of_no_terminalHead reg hself (fun x hx => no x (hsub hx))
    exact hne.ne_empty hH

theorem no_highLoss_of_cofinal_of_reachMax_lt (u : CofinalSignedCopy reg D)
    (lt : ∀ x ∈ F, E x < stepUp reg (crest reg J)) :
    ¬ HighLoss D F G :=
  no_highLoss_of_cofinal_of_no_terminalHead reg u (fun x hx ht => (lt x hx).not_ge ht.1)

theorem highLoss_iff_not_cofinal_of_no_second_limit_head
    (no : ∀ a < D, ¬ TerminalHead reg (stepUp reg (crest reg J)) a) :
    (∃ F G, HighLoss D F G) ↔ ¬ CofinalSignedCopy reg D := by
  constructor
  · rintro ⟨F, G, v⟩ u
    exact no_highLoss_of_cofinal_of_no_terminalHead reg u (fun x hx => no x (v.1 x hx)) v
  · intro hncof
    rw [cofinalSignedCopy_iff_not_highLoss_singleton reg] at hncof
    push Not at hncof
    obtain ⟨b, _, G, _, hloss⟩ := hncof
    exact ⟨{b}, G, hloss⟩

theorem highLoss_iff_not_cofinal_of_second_limit_ge
    (ge : D ≤ stepUp reg (crest reg J)) :
    (∃ F G, HighLoss D F G) ↔ ¬ CofinalSignedCopy reg D :=
  highLoss_iff_not_cofinal_of_no_second_limit_head reg
    (fun _ ha ht => (reachMax_lt_D reg ha).not_ge (ge.trans ht.1))

theorem signed_eq_iff_cofinal_of_no_jump_reach (no : ∀ a < D, E a < J) :
    D = C ↔ CofinalSignedCopy reg D := by
  rw [signed_support_iff reg]
  constructor
  · intro h G hG p hpD
    obtain ⟨f, hc, hm⟩ := h ∅ G (by simp [VaryingSupport]) (by simp) hG p hpD
    exact ⟨f, hc, fun y hy => ⟨(hm y hy).1, (hm y hy).2.1⟩⟩
  · intro hcof F G hvar hlow hhigh p hpD
    have hF : F = ∅ := varyingSupport_empty_of_reachMax_lt reg hvar (fun x hx => no x (hlow x hx))
    subst hF
    obtain ⟨f, hc, hm⟩ := hcof G hhigh p hpD
    refine ⟨f, hc, fun y hy => ⟨(hm y hy).1, (hm y hy).2, ?_⟩⟩
    funext xs l
    apply propext
    constructor <;> rintro ⟨hall, hfact⟩
    · have hnil : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa using hall x hx)
      subst hnil
      have hsh := (fact_shape hfact).2
      simp at hsh
      omega
    · have hnil : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa using hall x hx)
      subst hnil
      have hsh := (fact_shape hfact).2
      simp at hsh
      omega

theorem signed_eq_iff_cofinal_of_jump_eq (eq : J = D) :
    D = C ↔ CofinalSignedCopy reg D :=
  signed_eq_iff_cofinal_of_no_jump_reach reg (fun _ ha => eq ▸ reachMax_lt_D reg ha)

theorem signed_eq_iff_moveFirst_of_jump_eq (eq : J = D) :
    D = C ↔ MoveFirst reg := by
  rw [signed_eq_iff_cofinal_of_jump_eq reg eq, move_first_iff reg, ← cofinal_marked_iff reg eq,
    not_not]

theorem highLoss_iff_rooted_self_positive (w : ¬ Contact D) :
    (∃ F G, HighLoss D F G) ↔
      ∃ H b L, SelfPositiveSupport D H ∧ (∀ x ∈ H, x < D) ∧ b < D ∧
        (∀ x ∈ H, x ≤ b) ∧ D ∈ L ∧ Linked L ∧ (∀ y ∈ L, D ≤ y) ∧
        HighLoss D (insert b H) L := by
  constructor
  · intro hex
    obtain ⟨F, L, hDL, hlink, hloss⟩ := (high_loss_iff_rooted reg w).mp hex
    obtain ⟨H, hsub, hself, b, hbD, _, hHb, hcomp⟩ :=
      highLoss_compress_self_positive reg hloss.1 (botI_lt_leastPosCoreI reg)
    exact ⟨H, b, L, hself, fun x hx => hloss.1 x (hsub hx), hbD, hHb, hDL, hlink,
      hloss.2.1, hcomp L hloss⟩
  · rintro ⟨H, b, L, _, _, _, _, _, _, _, hloss⟩
    exact ⟨insert b H, L, hloss⟩

theorem highLoss_iff_rooted_nonempty_positive_of_cofinal (w : ¬ Contact D)
    (u : CofinalSignedCopy reg D) :
    (∃ F G, HighLoss D F G) ↔
      ∃ H b L, SelfPositiveSupport D H ∧ H.Nonempty ∧ 2 ≤ H.card ∧
        (∀ x ∈ H, x < D) ∧ b < D ∧ (∀ x ∈ H, x ≤ b) ∧
        D ∈ L ∧ Linked L ∧ (∀ y ∈ L, D ≤ y) ∧ HighLoss D (insert b H) L := by
  constructor
  · intro hex
    obtain ⟨H, b, L, hself, hlow, hbD, hHb, hDL, hlink, hhigh, hloss⟩ :=
      (highLoss_iff_rooted_self_positive reg w).mp hex
    rcases H.eq_empty_or_nonempty with rfl | hne
    · have hsing : HighLoss D {b} L := by simpa using hloss
      exact ((cofinalSignedCopy_iff_not_highLoss_singleton reg).mp u b hbD L hhigh hsing).elim
    · exact ⟨H, b, L, hself, hne, hself.card_ge_two reg hne, hlow, hbD, hHb,
        hDL, hlink, hhigh, hloss⟩
  · rintro ⟨H, b, L, _, _, _, _, _, _, _, _, _, hloss⟩
    exact ⟨insert b H, L, hloss⟩

end LogicUnity.CrossRepo.ImageCoreSupportReduction

#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.SelfPositiveSupport.varyingSupport
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.positive_support_self
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.VaryingSupport.min_head
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.VaryingSupport.card_ge_two
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.SelfPositiveSupport.min_head
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.SelfPositiveSupport.card_ge_two
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.varyingSupport_empty_of_reachMax_lt
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.varyingSupport_empty_of_jump_eq
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.selfPositiveSupport_empty_of_no_terminalHead
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.selfPositiveSupport_empty_of_reachMax_lt
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.terminalType_eventually_eq_of_reachMax_lt
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.highLoss_compress_self_positive
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.highLoss_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.no_highLoss_of_cofinal_of_no_terminalHead
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.no_highLoss_of_cofinal_of_reachMax_lt
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.highLoss_iff_not_cofinal_of_no_second_limit_head
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.highLoss_iff_not_cofinal_of_second_limit_ge
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.signed_eq_iff_cofinal_of_no_jump_reach
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.signed_eq_iff_cofinal_of_jump_eq
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.signed_eq_iff_moveFirst_of_jump_eq
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.highLoss_iff_rooted_self_positive
#print axioms LogicUnity.CrossRepo.ImageCoreSupportReduction.highLoss_iff_rooted_nonempty_positive_of_cofinal

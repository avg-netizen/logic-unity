import LogicUnity.CrossRepo.RoadCrossRootGenStage
import LogicUnity.CrossRepo.RoadCrossRootGenWord

/-!
# CROSS-ROOT: words made of different steps

Fix the largest step `L` of a word, with function `G`, over a base of rank `z`. `Mid α r` says
that the rank `r` lies in the window of `G` with number `α` above `z`.
`top_pass`: a word in `L` that adds `β` moves the window from `α` to `α+β`.
`low_pass`: a word in a step whose function fixes the points of `G` stays in the window.
`Pass` is closed under concatenation, repetition and closing. `Pass.close`, `Pass.inner`: the
rank of a closing or interior row over such a word is decided by the parts in `L` alone.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
variable {L M S S' : ℕ → Pat} {G H : O → O} {U V : Pat} {z r p a b α β β' γ : O}

/-- The tail function of a step over a base of rank `z`. -/
noncomputable def tailF (G : O → O) (z : O) : O → O := pre z (fun ξ => G (offset G z + ξ))

theorem tail_adv (j : Jumps L G) (e : (ω:O)^z = z) : Advances L (tailF G z) :=
  tail_advances j e (offset_next j.normal z).symm

theorem tail_zero : tailF G z 0 = z := pre_zero _ _

theorem tail_add (ξ : O) : tailF G z (1+ξ) = G (offset G z + ξ) := pre_add _ _ ξ

theorem tail_eps (j : Jumps L G) (e : (ω:O)^z = z) (α : O) :
    (ω:O)^(tailF G z α) = tailF G z α := by
  rcases eq_or_ne α 0 with rfl|h
  · rw [tail_zero]; exact e
  · obtain ⟨η,rfl⟩ := one_add_form h
    rw [tail_add]; exact j.eps _

/-- The rank `r` lies in the window number `α`. -/
structure Mid (G : O → O) (z α r : O) : Prop where
  lo : tailF G z α ≤ r
  hi : r < tailF G z (α+1)
  eps : (ω:O)^r = r

theorem Mid.start (j : Jumps L G) (e : (ω:O)^z = z) : Mid G z 0 z :=
  ⟨tail_zero.le,by
    conv_lhs => rw [← tail_zero (G:=G) (z:=z)]
    exact (tail_adv j e).normal.strictMono (lt_add_one _),e⟩

theorem Mid.point (j : Jumps L G) (e : (ω:O)^z = z) (α : O) : Mid G z α (tailF G z α) :=
  ⟨le_rfl,(tail_adv j e).normal.strictMono (lt_add_one _),tail_eps j e α⟩

theorem Mid.base (j : Jumps L G) (e : (ω:O)^z = z) (m : Mid G z α r) : z ≤ r := by
  refine le_trans ?_ m.lo
  conv_lhs => rw [← tail_zero (G:=G) (z:=z)]
  exact (tail_adv j e).normal.strictMono.monotone zero_le

/-- The end of a window is a point of `G`. -/
theorem end_mem (α : O) : ∃ η, 1 + η = α + 1 ∧ tailF G z (α+1) = G (offset G z + η) := by
  obtain ⟨η,h⟩ := one_add_form (ξ:=α+1) (by simp)
  exact ⟨η,h.symm,by rw [h,tail_add]⟩

/-- Over a base in window `α`, the step continues with window `α+1`. -/
theorem Mid.shift (j : Jumps L G) (e : (ω:O)^z = z) (m : Mid G z α r) (β : O) (h : 0 < β) :
    tailF G r β = tailF G z (α+β) := by
  have nF := (tail_adv j e).normal
  obtain ⟨η,hη,ev⟩ := end_mem (G:=G) (z:=z) α
  have off : offset G r = offset G z + η := by
    refine le_antisymm ((offset_spec j.normal r).2 (show r < G _ from ev ▸ m.hi)) ?_
    have big : r < G (offset G r) := (offset_spec j.normal r).1
    have ge : offset G z ≤ offset G r :=
      (offset_spec j.normal z).2 ((m.base j e).trans_lt big)
    obtain ⟨ξ,hξ⟩ := exists_add_of_le ge
    rw [hξ] at big ⊢
    rw [← tail_add (G:=G) (z:=z)] at big
    have l : α < 1 + ξ := nF.strictMono.lt_iff_lt.mp (m.lo.trans_lt big)
    have l : 1 + η ≤ 1 + ξ := hη ▸ Order.add_one_le_of_lt l
    exact (add_le_add_iff_left _).mpr ((add_le_add_iff_left _).mp l)
  obtain ⟨ξ,rfl⟩ := one_add_form h.ne'
  rw [tail_add,off,← add_assoc α,← hη,add_assoc,add_assoc,tail_add]

/-- A segment that moves the window by `β`. -/
structure Pass (G : O → O) (z : O) (S : ℕ → Pat) (β : O) : Prop where
  seg : Segment S
  move : ∀ ⦃V : Pat⦄ ⦃α r : O⦄, Block V r → 0 < V.length → Mid G z α r →
    ∃ r', Block (V ++ S (slot V)) r' ∧ Mid G z (α+β) r' ∧ r ≤ r'

/-- **A word in the largest step.** -/
theorem top_pass (j : Jumps L G) (e : (ω:O)^z = z) (h : 0 < β)
    (w : ∀ {F' : O → O}, Advances L F' → Segment S ∧ Acts S F' β) : Pass G z S β := by
  refine ⟨(w (tail_adv j e)).1,fun V α r hV l m => ?_⟩
  have act := (w (tail_adv j m.eps)).2
  have b := act (a:=0) (by rw [tail_zero]; exact hV) l
  rw [zero_add,m.shift j e β h] at b
  refine ⟨_,b,.point j e _,m.hi.le.trans ?_⟩
  exact (tail_adv j e).normal.strictMono.monotone
    ((add_le_add_iff_left α).mpr (Order.one_le_iff_pos.mpr h))

/-- **A word that is a pass for a smaller step.** The function `H` fixes the points of `G` above
the base and the amount is below them. The word may itself mix steps smaller than that of `H`. -/
theorem low_pass (j : Jumps L G) (e : (ω:O)^z = z) (j' : Jumps M H)
    (fx : ∀ p, z < p → p ∈ Set.range G → H p = p) (am : ∀ p, z < p → p ∈ Set.range G → γ < p)
    (w : ∀ r, z ≤ r → (ω:O)^r = r → Pass H r S γ) : Pass G z S 0 := by
  refine ⟨(w z le_rfl e).seg,fun V α r hV l m => ?_⟩
  obtain ⟨r',b,m',ge⟩ := (w r (m.base j e) m.eps).move hV l (.start j' m.eps)
  rw [zero_add] at m'
  refine ⟨r',b,⟨?_,?_,m'.eps⟩,ge⟩
  · rw [add_zero]; exact m.lo.trans ge
  rw [add_zero]
  refine m'.hi.trans ?_
  obtain ⟨ξ,hξ,ev'⟩ := end_mem (G:=H) (z:=r) γ
  obtain ⟨η,_,ev⟩ := end_mem (G:=G) (z:=z) α
  set p := tailF G z (α+1) with hp
  have mem : p ∈ Set.range G := ⟨_,ev.symm⟩
  have zp : z < p := (m.base j e).trans_lt m.hi
  have ep : (ω:O)^p = p := tail_eps j e _
  have pr := isPrincipal_add_omega0_opow p
  rw [ep] at pr
  rw [ev']
  have one : (1:O) < p := one_lt_omega0.trans_le (epsilon_ge ep)
  have o : offset H r ≤ r + 1 :=
    (offset_spec j'.normal r).2 ((lt_add_one r).trans_le j'.normal.strictMono.le_apply)
  have g : γ + 1 < p := pr (am p zp mem) one
  have lt : offset H r + ξ < p :=
    pr (o.trans_lt (pr m.hi one)) (le_add_self.trans_lt (hξ ▸ g))
  exact (j'.normal.strictMono lt).trans_eq (fx p zp mem)

theorem Pass.two (s : Pass G z S β) (t : Pass G z S' β') : Pass G z (Calc.two S S') (β+β') := by
  refine ⟨segment_two s.seg t.seg,fun V α r hV l m => ?_⟩
  obtain ⟨r1,b1,m1,l1⟩ := s.move hV l m
  obtain ⟨r2,b2,m2,l2⟩ := t.move b1 (by rw [List.length_append]; omega) m1
  refine ⟨r2,?_,add_assoc α β β' ▸ m2,l1.trans l2⟩
  rw [two_at]
  exact b2

theorem Pass.times (s : Pass G z S β) (hV : Block V r) (l : 0 < V.length) (m : Mid G z α r) :
    ∀ n : ℕ, ∃ r', Block (Product.sequence V (S (slot V)) n) r' ∧ Mid G z (α+β*(n:O)) r'
  | 0 => ⟨r,by rw [Product.sequence_zero]; exact hV,by rwa [Nat.cast_zero,mul_zero,add_zero]⟩
  | n+1 => by
    obtain ⟨r1,b1,m1⟩ := s.times hV l m n
    obtain ⟨r2,b2,m2,_⟩ := s.move b1 (by rw [Product.sequence,List.length_append]; omega) m1
    refine ⟨r2,?_,?_⟩
    · rw [s.seg.repeat_step l]; exact b2
    · rw [Nat.cast_succ,mul_add_one,← add_assoc]; exact m2

/-- **The closing over a mixed word** has the rank of the closing over its largest part. -/
theorem Pass.close (j : Jumps L G) (e : (ω:O)^z = z) (s : Pass G z S β) (h : 0 < β)
    (hV : Block V r) (l : 0 < V.length) (m : Mid G z α r) :
    Block (closeAt V (S (slot V))) (tailF G z (α+β*ω)) := by
  have nF := (tail_adv j e).normal
  obtain ⟨r1,b1,_⟩ := s.move hV l m
  choose g hg mg using fun n : ℕ => s.times hV l m (2^(n+1))
  have c := Block.close b1 (s.seg.pos (slot_gt l)) hg
  have nH : IsNormal (fun x => tailF G z (α+x)) := nF.comp (isNormal_add_right α)
  have sup : (⨆ n : ℕ, tailF G z (α+β*((2^(n+1) : ℕ) : O))) = tailF G z (α+β*ω) := by
    obtain ⟨_,w⟩ := dyadic_cofinal (b:=β) h
    have q := nH.map_iSup (g:=fun n : ℕ => β*((2^(n+1) : ℕ) : O)) bddAbove_of_small
    rw [← w] at q
    exact q.symm
  have eq : (⨆ n, g n) = tailF G z (α+β*ω) := by
    refine le_antisymm (Ordinal.iSup_le fun n => ?_) ?_
    · refine (mg n).hi.le.trans (nF.strictMono.monotone ?_)
      rw [add_assoc]
      refine (add_le_add_iff_left α).mpr ?_
      calc β*((2^(n+1) : ℕ) : O) + 1 ≤ β*((2^(n+1) : ℕ) : O) + β :=
            (add_le_add_iff_left _).mpr (Order.one_le_iff_pos.mpr h)
        _ = β*((2^(n+1)+1 : ℕ) : O) := by rw [Nat.cast_succ,mul_add_one]
        _ ≤ β*ω := mul_le_mul_right (natCast_lt_omega0 _).le _
    · rw [← sup]
      exact Ordinal.iSup_le fun n => (mg n).lo.trans (Ordinal.le_iSup g n)
  rwa [eq] at c

theorem Pass.cap (j : Jumps L G) (e : (ω:O)^z = z) (s : Pass G z S β) (h : 0 < β) :
    Pass G z (capStep S) (β*ω) := by
  refine ⟨s.seg.cap,fun V α r hV l m => ⟨_,?_,.point j e _,?_⟩⟩
  · rw [cap_eq]; exact s.close j e h hV l m
  · refine m.hi.le.trans ((tail_adv j e).normal.strictMono.monotone ?_)
    refine (add_le_add_iff_left α).mpr ?_
    exact Order.one_le_iff_pos.mpr (mul_pos h omega0_pos)

theorem Pass.capN (j : Jumps L G) (e : (ω:O)^z = z) (s : Pass G z S β) (h : 0 < β) :
    ∀ n : ℕ, Pass G z (Calc.capN S n) (β*(ω:O)^n)
  | 0 => by rw [pow_zero,mul_one]; exact s
  | n+1 => by
    rw [Calc.capN,Function.iterate_succ_apply',pow_succ,← mul_assoc]
    exact (s.capN j e h n).cap j e (mul_pos h (pow_pos omega0_pos n))

/-- **The interior row over a mixed word.** -/
theorem Pass.inner (j : Jumps L G) (e : (ω:O)^z = z) (s : Pass G z S β) (h : 0 < β)
    (hV : Block V r) (l : 0 < V.length) (m : Mid G z α r) :
    Block (closeAt (V ++ S (slot V)) [nodeRow (slot V) (slot (V ++ S (slot V)))])
      (tailF G z (α+β*(ω:O)^(ω:O))) := by
  have nF := (tail_adv j e).normal
  have step := fun n : ℕ => (s.capN j e h n).move hV l m
  obtain ⟨r1,b1,_,_⟩ := step 1
  have h1 : Block ((V ++ S (slot V)) ++ [nodeRow (slot V) (slot (V ++ S (slot V)))]) r1 := by
    rw [capN_step,slot_add] at *
    simpa [Calc.capN,List.append_assoc] using b1
  choose g hg mg _ using fun n : ℕ => step (2^(n+1))
  have c := Block.close h1 (by simp) (g:=g) fun n => by
    have e := seq_gen s.seg l (2^(n+1)-1)
    rw [Nat.sub_add_cancel Nat.one_le_two_pow] at e
    rw [e]; exact hg n
  have mono : Monotone (fun n : ℕ => (ω:O)^n) := monotone_nat_of_le_succ fun n => by
    rw [pow_succ]
    exact Ordinal.le_mul_left _ omega0_pos
  have e2 : (⨆ n : ℕ, (ω:O)^(2^(n+1))) = (ω:O)^(ω:O) := by
    rw [← iSup_pow_natCast omega0_pos]
    exact sup_sub (g:=fun n : ℕ => (ω:O)^n) mono (fun n => 2^(n+1)) (fun n => by
      have := Nat.lt_two_pow_self (n:=n+1)
      omega)
  have nH : IsNormal (fun x : O => tailF G z (α+β*x)) :=
    nF.comp ((isNormal_add_right α).comp (isNormal_mul_right h))
  have sup := nH.map_iSup (g:=fun n : ℕ => (ω:O)^(2^(n+1))) bddAbove_of_small
  rw [e2] at sup
  have eq : (⨆ n, g n) = tailF G z (α+β*(ω:O)^(ω:O)) := by
    refine le_antisymm (Ordinal.iSup_le fun n => ?_) ?_
    · refine (mg n).hi.le.trans (nF.strictMono.monotone ?_)
      rw [add_assoc]
      refine (add_le_add_iff_left α).mpr ?_
      have pr := isPrincipal_add_omega0_opow (ω:O)
      calc β*(ω:O)^(2^(n+1)) + 1 ≤ β*(ω:O)^(2^(n+1)) + β :=
            (add_le_add_iff_left _).mpr (Order.one_le_iff_pos.mpr h)
        _ = β*((ω:O)^(2^(n+1)) + 1) := (mul_add_one _ _).symm
        _ ≤ β*(ω:O)^(ω:O) := by
          refine mul_le_mul_right (pr ?_ ?_).le _
          · rw [← opow_natCast]
            exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 _)
          · conv_lhs => rw [← opow_zero (ω:O)]
            exact (opow_lt_opow_iff_right one_lt_omega0).mpr omega0_pos
    · rw [sup]
      exact Ordinal.iSup_le fun n => (mg n).lo.trans (Ordinal.le_iSup g n)
  rwa [eq] at c

/-- **Rank of a row over a mixed word**, through the index in the largest step. -/
theorem Pass.rank (j : Jumps L G) (e : (ω:O)^z = z) (s : Pass G z S β) (h : 0 < β)
    (hV : Block V z) (l : 0 < V.length) {o : Op} (ho : o ≠ .opn) (om : ω ≤ opAdd o β) :
    Block (opRows o V (S (slot V))) (G (offset G z + opAdd o β)) := by
  have q : tailF G z (opAdd o β) = G (offset G z + opAdd o β) :=
    pre_absorb _ _ (Ordinal.one_add_of_omega0_le om)
  rw [← q]
  cases o with
  | opn => exact absurd rfl ho
  | cls => have b := s.close j e h hV l (.start j e); rwa [zero_add] at b
  | inn => have b := s.inner j e h hV l (.start j e); rwa [zero_add] at b

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

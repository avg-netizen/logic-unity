import LogicUnity.CrossRepo.RoadCrossRootWqoWrd
import LogicUnity.CrossRepo.RoadCrossRootOpsClosed
/-!
# CROSS-ROOT: the terms of the wider class as terms over a family of epsilon numbers

`NA`: the normal epsilon numbers of `WqoWtm`, ordered by their values. `NA.pos`: the place among all epsilon numbers. So the arithmetic of `Compose.Te`
(sum, product, power, comparison) applies.
* `toW`, `back`: normal terms `Tm` and normal terms `Te NA` are the same, with the same values (`toW_spec`, `back_spec`, `back_toW`).
* `AllQ Q t`: all epsilon numbers in `t` have the property `Q`; kept by sum, product and power (`allq_add`, `allq_mulT`, `allq_opowT`).
* `att_back`: for `Q = attA` this is the test `attT`.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
namespace Wide

/-- Normal epsilon numbers. -/
def NA : Type := {a : At // a.Nf}

instance : LinearOrder NA where
  le a b := a.1.val ≤ b.1.val
  lt a b := a.1.val < b.1.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm a b h k := Subtype.ext (At.inj a.1 b.1 a.2 b.2 (le_antisymm h k))
  le_total _ _ := le_total _ _
  toDecidableLE a b := decidable_of_iff (cmpA b.1 a.1 ≠ .lt)
    (show _ ↔ a.1.val ≤ b.1.val by rw [ne_eq,cmpA_lt b.2 a.2,not_lt])
  toDecidableLT a b := decidable_of_iff (cmpA a.1 b.1 = .lt) (cmpA_lt a.2 b.2)

/-- The place among the epsilon numbers. -/
noncomputable def At.pos : At → O
  | .ix c => c.val
  | a => a.val

theorem At.pos_eps : ∀ a : At, ε_ a.pos = a.val
  | .sd => by rw [At.pos]; exact At.sd_fix; simp
  | .ix c => by rw [At.pos,At.ix_fix]
  | .mv i p q c => by rw [At.pos]; exact At.mv_fix i p q c; simp

noncomputable def NA.pos (a : NA) : O := a.1.pos

instance : Fact (StrictMono NA.pos) := ⟨fun a b h => by
  have h : a.1.val < b.1.val := h
  rw [← a.1.pos_eps,← b.1.pos_eps] at h
  exact epsilon_jump.normal.strictMono.lt_iff_lt.mp h⟩

/-- The value of a term. -/
noncomputable abbrev vw (t : Te NA) : O := Te.val NA.pos t
abbrev Nw (t : Te NA) : Prop := Te.Nf NA.pos t

variable {e r t s : Te NA} {a : NA}

theorem vw_ep (a : NA) (r : Te NA) : vw (.ep a r) = a.1.val + vw r := by rw [← a.1.pos_eps]; rfl
theorem vw_atom (a : NA) : vw (.ep a .z) = a.1.val := by rw [vw_ep]; exact add_zero _

/-- A normal term over the family. The proof is not used in the run. -/
def toW : (t : Tm) → t.Nf → Te NA
  | .z, _ => .z
  | .pw e r, h => .pw (toW e h.1) (toW r h.2.1)
  | .at a r, h => .ep ⟨a,h.1⟩ (toW r h.2.1)

/-- The term `Tm`. -/
def back : Te NA → Tm := ofTe Subtype.val

theorem toW_spec : ∀ (t : Tm) (h : t.Nf), Nw (toW t h) ∧ vw (toW t h) = t.val
  | .z, _ => ⟨trivial,by rw [vz]; rfl⟩
  | .pw e r, h => by
    obtain ⟨a,b⟩ := toW_spec e h.1
    obtain ⟨c,d⟩ := toW_spec r h.2.1
    rw [vw] at b d
    exact ⟨⟨a,c,by rw [b,d]; exact h.2.2.1,by rw [b]; exact h.2.2.2⟩,by rw [toW,vw,Te.val,b,d,Tm.val]⟩
  | .at a r, h => by
    obtain ⟨c,d⟩ := toW_spec r h.2.1
    have e : ε_ (NA.pos ⟨a,h.1⟩) = a.val := a.pos_eps
    rw [vw] at d
    exact ⟨⟨c,by rw [d,e]; exact h.2.2⟩,by rw [toW,vw,Te.val,d,e,Tm.val]⟩

theorem back_spec (h : Nw t) : (back t).Nf ∧ (back t).val = vw t :=
  ofTe_spec (fun a => a.2) (fun a => a.1.pos_eps.symm) h

theorem back_toW : ∀ (t : Tm) (h : t.Nf), back (toW t h) = t
  | .z, _ => rfl
  | .pw e r, h => by
    have a := back_toW e h.1
    have b := back_toW r h.2.1
    rw [back] at a b
    rw [toW,back,ofTe,a,b]
  | .at a r, h => by
    have b := back_toW r h.2.1
    rw [back] at b
    rw [toW,back,ofTe,b]

theorem toW_back (h : Nw t) (k : (back t).Nf) : toW (back t) k = t :=
  Te.val_inj (toW_spec _ k).1 h ((toW_spec _ k).2.trans (back_spec h).2)

/-! ## A property of all epsilon numbers in a term -/

section
variable {ι : Type} [LinearOrder ι] {Q : ι → Prop} {e r s t : Te ι}

def AllQ (Q : ι → Prop) : Te ι → Prop
  | .z => True
  | .pw e r => AllQ Q e ∧ AllQ Q r
  | .ep a r => Q a ∧ AllQ Q r

theorem allq_cons : AllQ Q (Te.cons e r) ↔ AllQ Q e ∧ AllQ Q r := by
  unfold Te.cons
  split
  · simp only [AllQ,and_true]
  · rfl

theorem allq_split (h : AllQ Q t) (q : Te.split t = Option.some (e,r)) : AllQ Q e ∧ AllQ Q r := by
  cases t with
  | z => cases q
  | pw a b => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj q); exact h
  | ep D b => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj q); exact ⟨⟨h.1,trivial⟩,h.2⟩

theorem allq_place (h : AllQ Q e) (k : AllQ Q s) : AllQ Q (Te.place e s) := by
  unfold Te.place
  split
  · exact allq_cons.mpr ⟨h,trivial⟩
  · split_ifs
    · exact k
    · exact allq_cons.mpr ⟨h,k⟩

theorem allq_add : ∀ {s t : Te ι}, AllQ Q s → AllQ Q t → AllQ Q (Te.add s t)
  | .z, _, _, k => k
  | .pw _ _, _, h, k => allq_place h.1 (allq_add h.2 k)
  | .ep _ _, _, h, k => allq_place ⟨h.1,trivial⟩ (allq_add h.2 k)

theorem allq_pow (h : AllQ Q e) : AllQ Q (Te.pow e) := allq_cons.mpr ⟨h,trivial⟩

theorem allq_one : AllQ Q Te.one := allq_pow (e:=.z) trivial

theorem allq_lead (h : AllQ Q t) : AllQ Q (Te.lead t) := by
  unfold Te.lead
  split
  · trivial
  next e r q => exact (allq_split h q).1

theorem allq_mulPow (h : AllQ Q s) (k : AllQ Q t) : AllQ Q (Te.mulPow s t) := by
  unfold Te.mulPow
  split_ifs
  · exact h
  · exact allq_pow (allq_add (allq_lead h) k)

theorem allq_mulGo (h : AllQ Q t) : ∀ {s : Te ι}, AllQ Q s → AllQ Q (Te.mulGo t s)
  | .z, _ => trivial
  | .pw _ _, k => allq_add (allq_mulPow h k.1) (allq_mulGo h k.2)
  | .ep _ _, k => allq_add (allq_mulPow h ⟨k.1,trivial⟩) (allq_mulGo h k.2)

theorem allq_mulT (h : AllQ Q t) (k : AllQ Q s) : AllQ Q (Te.mulT t s) := by
  unfold Te.mulT
  split_ifs
  · trivial
  · exact allq_mulGo h k

theorem allq_sub : ∀ {a : Te ι} (d : Te ι), AllQ Q a → AllQ Q (Te.sub a d)
  | .z, _, _ => trivial
  | .pw e r, d, h => by
    unfold Te.sub
    split
    · exact h
    · split_ifs
      · exact allq_sub _ h.2
      · exact h
  | .ep D r, d, h => by
    unfold Te.sub
    split
    · exact h
    · split_ifs
      · exact allq_sub _ h.2
      · exact h

theorem allq_powStep (h : AllQ Q t) (k : AllQ Q e) : AllQ Q (Te.powStep t e) := by
  unfold Te.powStep
  split_ifs
  · exact h
  · exact allq_pow (allq_pow (allq_sub _ k))
  · exact allq_pow (allq_mulPow (allq_lead h) k)

theorem allq_powGo (h : AllQ Q t) : ∀ {s : Te ι}, AllQ Q s → AllQ Q (Te.powGo t s)
  | .z, _ => allq_one
  | .pw _ _, k => allq_mulT (allq_powStep h k.1) (allq_powGo h k.2)
  | .ep _ _, k => allq_mulT (allq_powStep h ⟨k.1,trivial⟩) (allq_powGo h k.2)

theorem allq_opowT (h : AllQ Q t) (k : AllQ Q s) : AllQ Q (Te.opowT t s) := by
  unfold Te.opowT
  split_ifs
  · exact allq_one
  · trivial
  · exact allq_one
  · exact allq_powGo h k

end

/-- All epsilon numbers in the term are attained. -/
abbrev AllW : Te NA → Prop := AllQ fun a => attA a.1 = true

theorem att_back : ∀ {t : Te NA}, attT (back t) = true ↔ AllW t
  | .z => by rw [back,ofTe,attT]; exact iff_of_true rfl trivial
  | .pw e r => by
    have a := att_back (t:=e)
    have b := att_back (t:=r)
    rw [back] at a b
    rw [back,ofTe,attT,Bool.and_eq_true,a,b]; rfl
  | .ep x r => by
    have b := att_back (t:=r)
    rw [back] at b
    rw [back,ofTe,attT,Bool.and_eq_true,b]; rfl

theorem all_toW {t : Tm} (h : t.Nf) : AllW (toW t h) ↔ attT t = true := by rw [← att_back,back_toW]

theorem allW_small (h : Nw t) (l : vw t < ε₀) : AllW t := by
  obtain ⟨a,b⟩ := back_spec h
  exact att_back.mp (att_small a (b.trans_lt l))

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

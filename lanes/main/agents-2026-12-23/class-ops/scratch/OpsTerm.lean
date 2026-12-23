import LogicUnity.CrossRepo.RoadCrossRootLeafSame
import LogicUnity.CrossRepo.RoadCrossRootUniqTotal
import LogicUnity.CrossRepo.RoadCrossRootBasesArith

/-!
# CROSS-ROOT: normal terms for the ranks of the joint class

The well-formed descriptions, ordered by rank (`Ix`, with a decidable order), are the letters of the terms `Te Ix`:
`z`, `pw e r` = ω^e + r, `ep D r` = D.rank + r. Unlike in `Ot`, a normal term is unique for its value (`Te.val_inj`).
* `toTe`: the normal term of a normal `Ot`, with the same value.
* `Dig x`: `x` is below `powerLimit`, or `x = D.rank + n` with `D` attained and `n` a number.
* `InZ t`: every exponent of `t` satisfies `Dig`.
* **`OrdZ.good`**: the rank of a tape of `OrdZ` is the value of a normal `InZ` term.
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
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_sound noteFor_complete Clear)
variable {U V P Q : Pat} {D E : Desc} {x y a b : O} {n k : ℕ}

/-! ## The letters -/

/-- A well-formed description. -/
structure Ix where
  d : Desc
  ok : d.Ok

theorem Ix.ext' {D E : Ix} (h : D.d = E.d) : D = E := by
  cases D; cases E; cases h; rfl

theorem cmpG_lt (D E : Ix) : cmpG D.d E.d = .lt ↔ D.d.rank < E.d.rank := (cmpG_spec D.ok E.ok).eq_lt
theorem cmpG_eq (D E : Ix) : cmpG D.d E.d = .eq ↔ D.d.rank = E.d.rank := (cmpG_spec D.ok E.ok).eq_eq
theorem cmpG_gt (D E : Ix) : cmpG D.d E.d = .gt ↔ E.d.rank < D.d.rank := (cmpG_spec D.ok E.ok).eq_gt

/-- The order of the ranks, decided by `cmpG`. -/
instance : LinearOrder Ix where
  le D E := D.d.rank ≤ E.d.rank
  lt D E := D.d.rank < E.d.rank
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm D E h k := Ix.ext' (Desc.unique D.ok E.ok (le_antisymm h k))
  le_total _ _ := le_total _ _
  toDecidableLE D E := decidable_of_iff (cmpG D.d E.d ≠ .gt)
    (show _ ↔ D.d.rank ≤ E.d.rank by rw [ne_eq,cmpG_gt,not_lt])
  toDecidableLT D E := decidable_of_iff (cmpG D.d E.d = .lt) (cmpG_lt D E)
  toDecidableEq D E := decidable_of_iff (cmpG D.d E.d = .eq)
    ((cmpG_eq D E).trans ⟨fun h => Ix.ext' (Desc.unique D.ok E.ok h),fun h => by rw [h]⟩)

/-- The index: the rank is the epsilon number at this place. -/
noncomputable def Ix.pos (D : Ix) : O := match D.d with
  | .low f => f.repr
  | .idx c => cnfVal εF c

theorem Ix.rank_eq (D : Ix) : ε_ D.pos = D.d.rank := by
  rcases D with ⟨_|_,_⟩ <;> rfl

instance : Fact (StrictMono Ix.pos) := ⟨fun D E h => by
  have h : D.d.rank < E.d.rank := h
  rw [← D.rank_eq,← E.rank_eq] at h
  exact base_step.normal.strictMono.lt_iff_lt.mp h⟩

/-- The value of a term. -/
noncomputable abbrev vl (t : Te Ix) : O := Te.val Ix.pos t
/-- Normal terms. -/
abbrev Nz (t : Te Ix) : Prop := Te.Nf Ix.pos t

theorem vl_ep (D : Ix) (r : Te Ix) : vl (.ep D r) = D.d.rank + vl r := by
  rw [← D.rank_eq]; rfl

theorem vl_atom (D : Ix) : vl (.ep D .z) = D.d.rank := by rw [vl_ep]; exact add_zero _

theorem atom_nz (D : Ix) : Nz (.ep D .z) := Te.nf_atom D

/-! ## From `Ot` and from the terms below `powerLimit` -/

/-- **The normal term of a normal `Ot`.** -/
def toTe : (t : Ot) → t.Nf → Te Ix
  | .z, _ => .z
  | .ep D r, h => .ep ⟨D,h.1⟩ (toTe r h.2.1)
  | .pw e r, h => Te.cons (toTe e h.1) (toTe r h.2.1)

theorem toTe_spec : ∀ (t : Ot) (h : t.Nf), Nz (toTe t h) ∧ vl (toTe t h) = t.val
  | .z, _ => ⟨trivial,rfl⟩
  | .ep D r, h => by
    obtain ⟨a,b⟩ := toTe_spec r h.2.1
    refine ⟨⟨a,?_⟩,by rw [toTe,vl_ep,b]; rfl⟩
    have e := Ix.rank_eq ⟨D,h.1⟩
    rw [e]
    exact b.trans_lt h.2.2
  | .pw e r, h => by
    obtain ⟨a,b⟩ := toTe_spec e h.1
    obtain ⟨c,d⟩ := toTe_spec r h.2.1
    refine ⟨Te.nf_cons a c ?_,by rw [toTe,vl,Te.val_cons]; rw [vl] at b d; rw [b,d]; rfl⟩
    rw [vl] at b d
    rw [b,d]
    exact h.2.2

def ofTmZ : Compose.Tm → Te Ix
  | .z => .z
  | .pw e r => .pw (ofTmZ e) (ofTmZ r)
  | .ep f r => .ep ⟨.low f,trivial⟩ (ofTmZ r)

theorem ofTmZ_spec : ∀ {t : Compose.Tm}, t.Nf → Nz (ofTmZ t) ∧ vl (ofTmZ t) = t.val
  | .z, _ => ⟨trivial,rfl⟩
  | .pw e r, h => by
    obtain ⟨u,v⟩ := ofTmZ_spec h.1
    obtain ⟨u',v'⟩ := ofTmZ_spec h.2.1
    rw [vl] at v v'
    exact ⟨⟨u,u',by rw [v,v']; exact h.2.2.1,by rw [v]; exact h.2.2.2⟩,by rw [ofTmZ,vl,Te.val,v,v']; rfl⟩
  | .ep f r, h => by
    obtain ⟨u,v⟩ := ofTmZ_spec h.1
    rw [vl] at v
    exact ⟨⟨u,by rw [v]; exact h.2⟩,by rw [ofTmZ,vl,Te.val,v]; rfl⟩

/-! ## The condition on exponents -/

/-- An exponent that occurs: small, or an attained epsilon number and a number. -/
def Dig (x : O) : Prop := x < powerLimit ∨ ∃ D : Desc, D.Ok ∧ Att D ∧ ∃ n : ℕ, x = D.rank + n

theorem limit_core : (ω:O)^ω < coreBound := by
  have h := nonote_repr_lt_coreBound indexBound
  rwa [indexBound_repr] at h

theorem att_of_low (ok : D.Ok) (h : D.rank < powerLimit) : ∃ f : NONote, D = .low f ∧ f.repr < (ω:O)^(ω:O) := by
  cases D with
  | low f => exact ⟨f,rfl,base_step.normal.strictMono.lt_iff_lt.mp h⟩
  | idx c =>
    have a : cnfVal εF c < (ω:O)^(ω:O) := base_step.normal.strictMono.lt_iff_lt.mp h
    exact absurd ok.2.2.ge (not_le.mpr (a.trans limit_core))

theorem rank_limit (D : Desc) : Order.IsSuccLimit D.rank := by
  rw [← D.rank_eps]
  exact isSuccLimit_opow_left isSuccLimit_omega0 (by rw [← D.rank_eps]; exact (opow_pos _ omega0_pos).ne')

theorem rank_add_nat {n : ℕ} (h : D.rank = x + n) : n = 0 := by
  rcases n with _|n
  · rfl
  have l := rank_limit D
  rw [h,Nat.cast_succ,← add_assoc] at l
  exact absurd l (Order.not_isSuccLimit_add_one _)

/-- **An epsilon number is a digit exactly if its description is attained.** -/
theorem dig_rank (ok : D.Ok) : Dig D.rank ↔ Att D := by
  constructor
  · rintro (h|⟨E,oe,he,n,h⟩)
    · obtain ⟨f,e,h⟩ := att_of_low ok h; rw [e]; exact .inl h
    · obtain rfl := rank_add_nat h
      rw [Nat.cast_zero,add_zero] at h
      rw [Desc.unique ok oe h]; exact he
  · exact fun h => .inr ⟨D,ok,h,0,by rw [Nat.cast_zero,add_zero]⟩

theorem Dig.succ (h : Dig x) : Dig (x+1) := by
  rcases h with h|⟨D,ok,h,n,rfl⟩
  · exact .inl (powerLimit_add h (one_lt_omega0.trans (omega0_lt_epsilon _)))
  · exact .inr ⟨D,ok,h,n+1,by rw [Nat.cast_succ,add_assoc]⟩

theorem Dig.zero : Dig 0 := .inl (epsilon_pos _)

/-- **Terms all of whose exponents occur.** -/
def InZ : Te Ix → Prop
  | .z => True
  | .pw e r => Dig (vl e) ∧ InZ r
  | .ep D r => Dig D.d.rank ∧ InZ r

theorem inz_ep {D : Ix} {r : Te Ix} : InZ (.ep D r) ↔ Att D.d ∧ InZ r := by
  rw [InZ,dig_rank D.ok]

theorem inz_cons {e r : Te Ix} : InZ (Te.cons e r) ↔ Dig (vl e) ∧ InZ r := by
  unfold Te.cons
  split
  · rw [InZ,vl_atom]
  · rfl

theorem inz_place {e s : Te Ix} (h : Dig (vl e)) (k : InZ s) : InZ (Te.place e s) := by
  unfold Te.place
  split
  · exact inz_cons.mpr ⟨h,trivial⟩
  · split_ifs
    · exact k
    · exact inz_cons.mpr ⟨h,k⟩

/-- **Sums stay inside.** -/
theorem inz_add : ∀ {s t : Te Ix}, InZ s → InZ t → InZ (Te.add s t)
  | .z, _, _, k => k
  | .pw _ _, _, h, k => inz_place h.1 (inz_add h.2 k)
  | .ep D r, _, h, k => inz_place (by rw [vl_atom]; exact h.1) (inz_add h.2 k)

theorem inz_one : InZ Te.one :=
  (inz_cons (e:=.z) (r:=.z)).mpr ⟨Dig.zero,trivial⟩

theorem inz_lead : ∀ {t : Te Ix}, InZ t → Dig (vl (Te.lead t))
  | .z, _ => .zero
  | .pw _ _, h => h.1
  | .ep D _, h => by
    change Dig (vl (.ep D .z))
    rw [vl_atom]; exact h.1

theorem inz_low : ∀ {t : Te Ix}, vl t < powerLimit → InZ t
  | .z, _ => trivial
  | .pw e r, h => ⟨.inl (lt_of_le_of_lt ((right_le_opow _ one_lt_omega0).trans le_self_add) h),
      inz_low (lt_of_le_of_lt le_add_self h)⟩
  | .ep D r, h => by
    rw [vl_ep] at h
    exact ⟨.inl (lt_of_le_of_lt le_self_add h),inz_low (lt_of_le_of_lt le_add_self h)⟩

theorem low_term (h : x < powerLimit) : ∃ t : Te Ix, Nz t ∧ InZ t ∧ vl t = x := by
  obtain ⟨t,a,rfl⟩ := Compose.Tm.term_exists h
  obtain ⟨u,v⟩ := ofTmZ_spec a
  exact ⟨_,u,inz_low (v.trans_lt h),v⟩

theorem inz_times {t : Te Ix} (n : Nz t) (h : InZ t) : ∃ s : Te Ix, Nz s ∧ InZ s ∧ vl s = vl t * ω := by
  by_cases c : t = .z
  · subst c; exact ⟨.z,trivial,trivial,(zero_mul _).symm⟩
  have p : 0 < vl t := pos_iff_ne_zero.mpr fun e => c (Te.val_eq_zero e)
  obtain ⟨n1,v1⟩ := Te.one_spec (κ:=Ix.pos)
  obtain ⟨u,v⟩ := Te.mulPow_spec n n1 p
  refine ⟨_,u,?_,by rw [vl,v,v1,opow_one]⟩
  have ne : (Te.one : Te Ix) ≠ .z := by rintro e; cases e
  unfold Te.mulPow
  rw [if_neg ne]
  refine inz_cons.mpr ⟨?_,trivial⟩
  obtain ⟨nl,_⟩ := Te.lead_spec n p
  have q := (Te.add_spec nl n1).2
  rw [vl,q,v1]
  exact (inz_lead h).succ

/-- **The rank of a tape of `OrdZ` is the value of a normal term with `InZ`.** -/
theorem OrdZ.good (h : OrdZ P) : ∃ t : Te Ix, Nz t ∧ InZ t ∧ HasRankRaw P (vl t) := by
  induction h with
  | @base U h =>
    obtain ⟨s,rfl,h⟩ := h
    obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
    have r := s.reads h
    exact ⟨.ep ⟨D,r.ok⟩ .z,atom_nz _,inz_ep.mpr ⟨Tr.att s (D:=D) h,trivial⟩,by rw [vl_atom]; exact r.block.rank⟩
  | @block U x h =>
    obtain ⟨t,a,b,rfl⟩ := low_term h.bound
    exact ⟨t,a,b,h.block.rank⟩
  | @clear P v c =>
    obtain ⟨_,_,r⟩ := noteFor_sound (noteFor_complete v c)
    obtain ⟨t,a,b,e⟩ := low_term (Compose.small_limit (note_lt _))
    exact ⟨t,a,b,e ▸ r⟩
  | add u v s d iu iv =>
    obtain ⟨t,a,b,r⟩ := iu
    obtain ⟨t',a',b',r'⟩ := iv
    obtain ⟨p,q⟩ := Te.add_spec a a'
    exact ⟨_,p,inz_add b b',by rw [vl,q]; exact add_isolated u.valid s v.valid d r r'⟩
  | times u s d l iu =>
    obtain ⟨t,a,b,r⟩ := iu
    obtain ⟨s',p,q,e⟩ := inz_times a b
    exact ⟨s',p,q,by rw [e]; exact omega_pointer_rank l u.valid s d r⟩
  | back q v w iq =>
    obtain ⟨t,a,b,r⟩ := iq
    have ur := unary_rank w r
    split_ifs at ur
    · obtain ⟨p,q⟩ := Te.add_spec a (Te.one_spec (κ:=Ix.pos)).1
      exact ⟨_,p,inz_add b inz_one,by rw [vl,q,(Te.one_spec (κ:=Ix.pos)).2]; exact ur⟩
    · exact ⟨t,a,b,ur⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdZ.good

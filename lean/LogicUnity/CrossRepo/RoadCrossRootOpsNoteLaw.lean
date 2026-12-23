import LogicUnity.CrossRepo.RoadCrossRootOpsBlockCall

/-!
# CROSS-ROOT: the sequences of names below ε₀ and those of `ONote`

* **`CNam.fs_mathlib`**, `CNam.fs_note`, **`CNam.fs_ofN`**: for every limit below ε₀, `u[n]` is entry `2^(n+1) - 1 + shift` of mathlib's sequence, where `shift ∈ {0,1}` is a program on notations and does not depend on `n`.
* `fs_www`: at `ω^(ω^ω)` the entry is `ω^(ω^(2^(n+1)+1))`; so the rule `(ω^x)[n] = ω^(x[n])` fails. `shift_values`.
* `CNam.tapeP`, **`CNam.ofN`**: programs from notations to tapes and names. **`CNam.noteIso`**: names below ε₀ and `NONote` are the same order with the same ordinals (the inverse of `ofN` is only stated to exist).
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Order (IsSuccLimit)
open Tm
variable {a b c d e r s x y z : O} {i j k m n : ℕ}

/-! ## The shift for ranks -/

/-- **The shift for a rank** `… + ω^a`: that of `a`. It is 0 or 1. -/
def shift : ONote → ℕ
  | .zero => 0
  | .oadd a _ b => if b = .zero then lateN a else shift b

theorem late_le : ∀ o, lateN o ≤ 1
  | .zero => Nat.zero_le _
  | .oadd a _ b => by
    unfold lateN; split_ifs
    · exact le_rfl
    · exact late_le a
    · exact late_le b
theorem shift_le : ∀ o, shift o ≤ 1
  | .zero => Nat.zero_le _
  | .oadd a _ b => by
    unfold shift; split_ifs
    · exact late_le a
    · exact shift_le b

noncomputable def sh0 (x : O) : ℕ := shift (nt x).1
theorem sh0_le (x : O) : sh0 x ≤ 1 := shift_le _
theorem sh0_add (h : ω^e+r < ε₀) (hr : r < ω^(e+1)) (r0 : r ≠ 0) : sh0 (ω^e+r) = sh0 r := by
  obtain ⟨a,m,b,q,w⟩ := nt_add h hr r0
  rcases w with ⟨-,w⟩|w
  · rw [sh0,sh0,q,w]; rfl
  · rw [sh0,sh0,q,w]; rfl
theorem sh0_pow (h : e < ε₀) : sh0 (ω^e) = lt0 e := by rw [sh0,nt_pow h]; rfl

/-- **The sequence**: entry `2^(n+1) - 1 + shift` of mathlib's. -/
noncomputable def T0 (x : O) (n : ℕ) : O := mf x (2^(n+1)-1+sh0 x)
theorem T0_add (h : ω^e+r < ε₀) (hr : r < ω^(e+1)) (l : IsSuccLimit r) (n : ℕ) : T0 (ω^e+r) n = ω^e + T0 r n := by
  rw [T0,T0,sh0_add h hr (lim_ne l),mf_add h hr l]
theorem T0_succ (h : e < ε₀) (n : ℕ) : T0 (ω^(e+1)) n = ω^e*((2^(n+1) : ℕ) : O) := by
  rw [T0,sh0_pow (succ0 h),(lt0_succ (succ0 h)).1,mf_succ h,Nat.add_zero,two_sub]
theorem T0_pow (h : e < ε₀) (l : IsSuccLimit e) (n : ℕ) : T0 (ω^e) n = ω^S0 e n := by rw [T0,sh0_pow h,mf_pow h l,S0]

namespace CNam
variable {u v w p : CNam}

/-- The first power of a name and the rest. -/
theorem name_dec (h : u ≠ 0) : ∃ (e : O) (p v : CNam), p.ord = ω^e ∧ u = p+v ∧ v.ord < ω^(e+1) ∧ Indec p ∧ ∀ q ∈ p.parts, v.leadP ≤ q := by
  obtain ⟨e,r,eq,hr,-⟩ := lead_dec (ord_ne.mp h)
  have hu := u.ord_lt
  obtain ⟨p,hp⟩ := ord_onto (x:=ω^e) (lt_of_le_of_lt (by rw [eq]; exact le_self_add) hu)
  obtain ⟨v,hv⟩ := ord_onto (x:=r) (lt_of_le_of_lt (by rw [eq]; exact le_add_self) hu)
  have ip : Indec p := indec_pow.mpr ⟨e,hp⟩
  refine ⟨e,p,v,hp,ord_inj (by rw [ord_add,hp,hv,eq]),hv ▸ hr,ip,fun q m => ?_⟩
  rw [parts_indec ip] at m
  obtain rfl := List.mem_singleton.mp m
  by_cases z : v = 0
  · rw [z,headP_zero]; exact zero_le' _
  · rw [le_ord,ord_head z,hp]
    refine opow_le_opow_right omega0_pos (Order.lt_add_one_iff.mp ?_)
    exact (lt_opow_iff_log_lt one_lt_omega0 (ord_ne.mp z)).mp (hv ▸ hr)

/-- **The law.** For every limit name below ε₀ the sequence is a subsequence of mathlib's: `u[n]` is entry `2^(n+1) - 1 + shift`. -/
theorem fs_mathlib (h : u.ord < ε₀) (l : u.kindC = .limit) (n : ℕ) : (fs u n).ord = mf u.ord (2^(n+1)-1+sh0 u.ord) := by
  change _ = T0 u.ord n
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    have lo := (u.kindC_spec _).mp l
    obtain ⟨e,p,v,hp,rfl,hv,ip,q⟩ := name_dec (limit_iff.mp l).1
    rw [ord_add,hp] at h
    have he : e < ε₀ := eps0_of_pow (le_self_add.trans_lt h)
    by_cases z : v = 0
    · subst z
      rw [add_zero] at l lo ⊢
      rw [hp]
      have lo : IsSuccLimit (ω^e) := by rw [← hp]; exact lo
      rcases ord_kinds e with rfl|⟨d,rfl⟩|le
      · exact absurd rfl (lim_exp lo)
      · obtain ⟨g,hg⟩ := ord_onto (x:=ω^d) ((opow_le_opow_right omega0_pos (lt_add_one d).le).trans_lt (hp ▸ p.ord_lt))
        have ig : Indec g := indec_pow.mpr ⟨d,hg⟩
        obtain rfl : p = g.mulW := ord_inj (by rw [ord_mulW,hp,hg,opow_add_one])
        rw [fs_mulW_indec ig,T0_succ ((lt_add_one d).trans he),ord_nsmul,hg]
      · rw [fs_pow_lim he le hp,T0_pow he le]
    · have lv : IsSuccLimit v.ord := lim_tail (by rw [← ord_add]; exact lo) (ord_ne.mp z)
      have kv : v.kindC = .limit := (v.kindC_spec _).mpr lv
      have small : v < p+v := by
        refine lt_of_le_of_ne (le_add_left' _ _) fun w => ?_
        have := (Ordinal.add_eq_right_iff_mul_omega0_le (a:=p.ord) (b:=v.ord)).mp (by rw [← ord_add,← w])
        rw [hp,← opow_add_one] at this; exact this.not_gt hv
      rw [fs_add kv q,ord_add,ord_add,hp,T0_add h hv lv,ih v small (le_add_self.trans_lt h) kv]

/-- The law on notations: for a notation `o` in normal form with the sequence `f`. -/
theorem fs_note {o : ONote} {f : ℕ → ONote} (N : o.NF) (e : u.ord = o.repr) (hf : o.fundamentalSequence = .inr f) (n : ℕ) :
    (fs u n).ord = (f (2^(n+1)-1+shift o)).repr := by
  have p := o.fundamentalSequence_has_prop
  rw [hf] at p
  rw [fs_mathlib (by rw [e]; exact note_lt ⟨o,N⟩) ((u.kindC_spec _).mpr (by rw [e]; exact p.1)),e,mf_repr N,ent_inr hf,sh0,nt_eq N]

/-! ## Names and notations -/

/-- **The literal tape of `ω^o`**, `o` a notation. -/
def tapeP (o : ONote) : Pat := stem ++ pTape (ofNote o)
theorem tapeW_ok {o : ONote} (N : o.NF) : Reaches (family epsStep 0) (tapeP o) ∧ HasRankRaw (tapeP o) (ω^o.repr) := by
  obtain ⟨a,b⟩ := ofNote_spec N
  have l : o.repr < ε₀ := note_lt ⟨o,N⟩
  refine ⟨place_reach a (by rw [b]; exact l),?_⟩
  rw [← b]; exact (pTape_block a (low0 (by rw [b]; exact l))).rank
theorem tapeW_in {o : ONote} (N : o.NF) : OrdK (tapeP o) := .path (n:=0) (tapeW_ok N).1

/-- **A program from notations to names**: the sum of the names of the tapes `ω^a`. -/
def ofN : ONote → CNam
  | .zero => 0
  | .oadd a m b => (m:ℕ) • (if h : a.NF then ofTape (tapeP a) (tapeW_in h) else 0) + ofN b
theorem ord_ofN : ∀ {o : ONote}, o.NF → (ofN o).ord = o.repr
  | .zero,_ => ord_zero
  | .oadd a m b,h => by
    rw [ofN,dif_pos h.fst,ord_add,ord_nsmul,ord_ofTape _ (tapeW_ok h.fst).2,ord_ofN h.snd]; rfl

/-- **The names below ε₀ and `NONote`** are the same linear order, with the same ordinals. The map from notations is the program `ofN`; its inverse is only stated to exist. -/
noncomputable def noteIso : NONote ≃o {u : CNam // u.ord < ε₀} :=
  StrictMono.orderIsoOfSurjective (fun f => ⟨ofN f.1,by rw [ord_ofN f.2]; exact note_lt f⟩)
    (fun f g l => lt_ord.mpr (by rw [ord_ofN f.2,ord_ofN g.2]; exact l))
    (fun u => ⟨nt u.1.ord,Subtype.ext (ord_inj (by rw [ord_ofN (nt _).2,nt_repr u.2]))⟩)
theorem noteIso_ord (f : NONote) : (noteIso f).1 = ofN f.1 ∧ (noteIso f).1.ord = f.repr := ⟨rfl,ord_ofN f.2⟩

theorem ofN_kind {o : ONote} (N : o.NF) : (ofN o).kindC = .limit ↔ ∃ f, o.fundamentalSequence = .inr f := by
  rw [(ofN o).kindC_spec]
  constructor
  · intro l; exact ent_lim (by rw [← ord_ofN N]; exact l)
  · rintro ⟨f,q⟩
    have p := o.fundamentalSequence_has_prop
    rw [q] at p; rw [ord_ofN N]; exact p.1

/-- **The two sequences on programs**: `fs (ofN o) n = ofN (f (2^(n+1) - 1 + shift o))`. -/
theorem fs_ofN {o : ONote} {f : ℕ → ONote} (N : o.NF) (hf : o.fundamentalSequence = .inr f) (n : ℕ) :
    fs (ofN o) n = ofN (f (2^(n+1)-1+shift o)) := by
  have p := o.fundamentalSequence_has_prop
  rw [hf] at p
  exact ord_inj (by rw [fs_note N (ord_ofN N) hf,ord_ofN ((p.2.1 _).2.2 N)])
end CNam

/-! ## Values -/

/-- `ω^x` for a notation. -/
def oneW (a : ONote) : ONote := .oadd a 1 0
/-- The shift is 0 at `ω, ω^ω, ω^(ω^3)` and 1 at `ω^(ω^ω), ω^(ω^(ω^2))`: it is not a function of the last exponent alone. -/
theorem shift_values : shift (oneW 1) = 0 ∧ shift (oneW (oneW 1)) = 0 ∧ shift (oneW (oneW (oneW 1))) = 1 ∧
    shift (oneW (oneW (oneW (.ofNat 2)))) = 1 ∧ shift (oneW (oneW (oneW (.ofNat 3)))) = 0 ∧
    shift (oneW (oneW (.oadd 0 1 0 + oneW (oneW 1)))) = 1 ∧ shift (oneW (.oadd (oneW 1) 1 (oneW 1))) = 0 := by decide

open CNam in
/-- **At `ω^(ω^ω)` the entry is `ω^(ω^(2^(n+1)+1))`**, not `ω^(ω^(2^(n+1)))`: the rule `(ω^x)[n] = ω^(x[n])` fails. -/
theorem fs_www {u : CNam} (h : u.ord = ω^(ω^(ω:O))) (n : ℕ) : (fs u n).ord = ω^(ω^((2^(n+1)+1 : ℕ) : O)) := by
  have N1 : (oneW 1).NF := ONote.NF.oadd_zero _ _
  haveI := N1
  have N2 : (oneW (oneW 1)).NF := ONote.NF.oadd_zero _ _
  haveI := N2
  have N3 : (oneW (oneW (oneW 1))).NF := ONote.NF.oadd_zero _ _
  have e : u.ord = (oneW (oneW (oneW 1))).repr := by rw [h]; simp [oneW,ONote.repr]
  rw [fs_note (f:=fun i => .oadd (.oadd (.oadd 0 i.succPNat 0) 1 0) 1 0) N3 e rfl,shift_values.2.2.1,two_sub]
  simp [ONote.repr]
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fs_mathlib
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fs_ofN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.noteIso_ord
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fs_www

import LogicUnity.CrossRepo.RoadCrossRootOpsCall
import LogicUnity.CrossRepo.RoadCrossRootOpsUpper
import LogicUnity.CrossRepo.RoadCrossRootTool

/-!
# CROSS-ROOT: the sequences of `ONote` as a system on the ordinals below ε₀

* `mf x i`: entry `i` of mathlib's `ONote.fundamentalSequence` at the notation of `x < ε₀`, as an ordinal. `mf_add`, `mf_succ`, `mf_pow`: its three rules.
* **`mf_bach`**: Bachmann's property, which mathlib does not have. **`sys0`**: the sequences form an `FSys` on the ordinals below ε₀.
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
variable {a b c d e r v x y : O} {i j k m n : ℕ}

/-! ## Entries of a notation -/

/-- Entry `i` of mathlib's `ONote.fundamentalSequence`; the predecessor at successors, 0 at 0. -/
noncomputable def ent (o : ONote) (i : ℕ) : O :=
  match o.fundamentalSequence with
  | .inl none => 0
  | .inl (some a) => a.repr
  | .inr f => (f i).repr

theorem ent_inr {o : ONote} {f : ℕ → ONote} (h : o.fundamentalSequence = .inr f) (i : ℕ) : ent o i = (f i).repr := by rw [ent,h]
theorem ent_lim {o : ONote} (l : IsSuccLimit o.repr) : ∃ f, o.fundamentalSequence = .inr f := by
  have p := o.fundamentalSequence_has_prop
  rcases h : o.fundamentalSequence with (_|a)|f
  · rw [h] at p; rw [show o = 0 from p] at l; exact absurd rfl (lim_ne l)
  · rw [h] at p; exact absurd ⟨a.repr,by rw [← Order.succ_eq_add_one]; exact p.1⟩ (lim_nsucc l)
  · exact ⟨f,rfl⟩
theorem ent_zero {o : ONote} (h : o.fundamentalSequence = .inl none) : o = 0 := by
  have p := o.fundamentalSequence_has_prop; rw [h] at p; exact p

theorem ent_tail {a b : ONote} {f : ℕ → ONote} (h : b.fundamentalSequence = .inr f) (m : ℕ+) (i : ℕ) :
    ent (.oadd a m b) i = ω^a.repr*((m:ℕ):O) + ent b i := by
  rw [ent_inr h,ent_inr (f:=fun i => .oadd a m (f i)) (by rw [ONote.fundamentalSequence,h])]
  rfl

/-- The entry at the last power. -/
theorem ent_last {a : ONote} (h : a ≠ 0) (m : ℕ+) (i : ℕ) :
    ent (.oadd a m 0) i = ω^a.repr*((m.natPred:ℕ):O) + ent (.oadd a 1 0) i := by
  have z : ONote.fundamentalSequence 0 = .inl none := rfl
  have one : PNat.natPred 1 = 0 := rfl
  rcases e : a.fundamentalSequence with (_|a')|f
  · exact absurd (ent_zero e) h
  all_goals
    rw [ent,ent,ONote.fundamentalSequence,ONote.fundamentalSequence,z,e,one]
    rcases q : m.natPred with _|k
    · simp
    · simp [ONote.repr]

theorem ent_succ {a a' : ONote} (h : a.fundamentalSequence = .inl (some a')) (i : ℕ) : ent (.oadd a 1 0) i = ω^a'.repr*((i+1 : ℕ) : O) := by
  have z : ONote.fundamentalSequence 0 = .inl none := rfl
  have one : PNat.natPred 1 = 0 := rfl
  rw [ent,ONote.fundamentalSequence,z,h,one]; simp [ONote.repr]
theorem ent_pow {a : ONote} {f : ℕ → ONote} (h : a.fundamentalSequence = .inr f) (i : ℕ) : ent (.oadd a 1 0) i = ω^ent a i := by
  have z : ONote.fundamentalSequence 0 = .inl none := rfl
  have one : PNat.natPred 1 = 0 := rfl
  rw [ent_inr h,ent,ONote.fundamentalSequence,z,h,one]; simp [ONote.repr]

/-! ## The sequences on ordinals -/

/-- The notation of an ordinal below ε₀ (0 for the others). -/
noncomputable def nt (x : O) : NONote := open Classical in if h : x < ε₀ then (Tm.note_exists h).choose else 0
theorem nt_repr (h : x < ε₀) : (nt x).1.repr = x := by rw [nt,dif_pos h]; exact (Tm.note_exists h).choose_spec
theorem nt_eq {o : ONote} (h : o.NF) : (nt o.repr).1 = o := by
  haveI := h; haveI := (nt o.repr).2
  exact ONote.repr_inj.mp (nt_repr (note_lt ⟨o,h⟩))

/-- **mathlib's sequences on ordinals.** -/
noncomputable def mf (x : O) (i : ℕ) : O := ent (nt x).1 i
theorem mf_repr {o : ONote} (h : o.NF) (i : ℕ) : mf o.repr i = ent o i := by rw [mf,nt_eq h]

theorem eps0_pow (h : x < ε₀) : (ω:O)^x < ε₀ := by
  rw [← omega0_opow_epsilon 0]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr h
theorem eps0_of_pow (h : (ω:O)^x < ε₀) : x < ε₀ := (right_le_opow x one_lt_omega0).trans_lt h
theorem lt_pow0 (h : x < ε₀) : x < ω^x := by
  by_contra! w; exact (epsilon_zero_le_of_omega0_opow_le w).not_gt h
theorem add0 (h : x < ε₀) (k : y < ε₀) : x+y < ε₀ := by
  have p := isPrincipal_add_omega0_opow (ε₀:O); rw [omega0_opow_epsilon] at p; exact p h k
theorem succ0 (h : x < ε₀) : x+1 < ε₀ := add0 h (one_lt_omega0.trans (omega0_lt_epsilon 0))

theorem mf_succ (h : e < ε₀) (i : ℕ) : mf (ω^(e+1)) i = ω^e*((i+1 : ℕ) : O) := by
  have h1 : e+1 < ε₀ := succ0 h
  haveI := (nt (e+1)).2
  have N : (ONote.oadd (nt (e+1)).1 1 0).NF := inferInstance
  have p := (nt (e+1)).1.fundamentalSequence_has_prop
  have E : (ω:O)^(e+1) = (ONote.oadd (nt (e+1)).1 1 0).repr := by simp [ONote.repr,nt_repr h1]
  rw [E,mf_repr N]
  rcases q : (nt (e+1)).1.fundamentalSequence with (_|a)|f
  · have := congrArg ONote.repr (ent_zero q); rw [nt_repr h1] at this; simp at this
  · rw [q] at p
    have := p.1; rw [nt_repr h1,Order.succ_eq_add_one] at this
    rw [ent_succ q,one_inj this]
  · rw [q] at p; have := p.1; rw [nt_repr h1] at this; exact absurd ⟨e,rfl⟩ (lim_nsucc this)

theorem mf_pow (h : e < ε₀) (l : IsSuccLimit e) (i : ℕ) : mf (ω^e) i = ω^mf e i := by
  haveI := (nt e).2
  have N : (ONote.oadd (nt e).1 1 0).NF := inferInstance
  have E : (ω:O)^e = (ONote.oadd (nt e).1 1 0).repr := by simp [ONote.repr,nt_repr h]
  obtain ⟨f,q⟩ := ent_lim (o:=(nt e).1) (by rwa [nt_repr h])
  rw [E,mf_repr N,ent_pow q,mf]

/-- The notation of `ω^e + r`. -/
theorem nt_add (h : ω^e+r < ε₀) (hr : r < ω^(e+1)) (r0 : r ≠ 0) :
    ∃ a m b, (nt r).1 = .oadd a m b ∧ ((a.repr = e ∧ (nt (ω^e+r)).1 = .oadd a (m+1) b) ∨ ((nt (ω^e+r)).1 = .oadd (nt e).1 1 (.oadd a m b))) := by
  have he : e < ε₀ := eps0_of_pow (le_self_add.trans_lt h)
  have rl : r < ε₀ := le_add_self.trans_lt h
  have er := nt_repr rl
  have nr := (nt r).2
  rcases q : (nt r).1 with _|⟨a,m,b⟩
  · rw [q] at er; exact absurd er.symm r0
  rw [q] at er nr
  refine ⟨a,m,b,rfl,?_⟩
  have ae : a.repr ≤ e := by
    refine Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (lt_of_le_of_lt ?_ hr))
    rw [← er]; exact ONote.omega0_le_oadd a m b
  rcases ae.eq_or_lt with rfl|l
  · refine .inl ⟨rfl,?_⟩
    have N : (ONote.oadd a (m+1) b).NF := ONote.NF.oadd nr.fst _ nr.snd'
    have E : ω^a.repr+r = (ONote.oadd a (m+1) b).repr := by
      rw [← er]; simp only [ONote.repr,PNat.add_coe,PNat.one_coe]
      rw [← add_assoc,Nat.add_comm (m:ℕ) 1,Nat.cast_add,mul_add,Nat.cast_one,mul_one]
    rw [E,nt_eq N]
  · refine .inr ?_
    have N : (ONote.oadd (nt e).1 1 (.oadd a m b)).NF := ONote.NF.oadd (nt e).2 _ (by rw [nt_repr he]; exact ONote.NF.below_of_lt l nr)
    have E : ω^e+r = (ONote.oadd (nt e).1 1 (.oadd a m b)).repr := by
      rw [ONote.repr,er,nt_repr he]; simp
    rw [E,nt_eq N]

theorem mf_add (h : ω^e+r < ε₀) (hr : r < ω^(e+1)) (l : IsSuccLimit r) (i : ℕ) : mf (ω^e+r) i = ω^e + mf r i := by
  have rl : r < ε₀ := le_add_self.trans_lt h
  have he : e < ε₀ := eps0_of_pow (le_self_add.trans_lt h)
  obtain ⟨a,m,b,q,w⟩ := nt_add h hr (lim_ne l)
  have R : IsSuccLimit (ONote.oadd a m b).repr := by rw [← q,nt_repr rl]; exact l
  obtain ⟨g,hg⟩ := ent_lim R
  rcases w with ⟨rfl,w⟩|w
  · rw [mf,mf,w,q]
    rcases hb : b.fundamentalSequence with (_|b')|f
    · obtain rfl := ent_zero hb
      have a0 : a ≠ 0 := by
        rintro rfl
        have z : ONote.fundamentalSequence 0 = .inl none := rfl
        rw [ONote.fundamentalSequence,z] at hg
        rcases q : m.natPred with _|k <;> rw [q] at hg <;> cases hg
      rw [ent_last a0,ent_last a0 m,← add_assoc]
      congr 1
      have : (m+1).natPred = 1+m.natPred := by
        have := m.natPred_add_one; have k := (m+1).natPred_add_one; rw [PNat.add_coe,PNat.one_coe] at k; omega
      rw [this,Nat.cast_add,mul_add,Nat.cast_one,mul_one]
    · rw [ONote.fundamentalSequence,hb] at hg; cases hg
    · rw [ent_tail hb,ent_tail hb,← add_assoc]
      congr 1
      rw [PNat.add_coe,PNat.one_coe,Nat.add_comm (m:ℕ) 1,Nat.cast_add,mul_add,Nat.cast_one,mul_one]
  · rw [mf,mf,w,q,ent_tail hg,nt_repr he]; simp

theorem mf_adds (r0 : r < ω^(e+1)) (l : IsSuccLimit r) (i : ℕ) : ∀ k : ℕ, ω^e*(k:O)+r < ε₀ → mf (ω^e*(k:O)+r) i = ω^e*(k:O) + mf r i
  | 0,_ => by simp
  | k+1,h => by
    have E : ω^e*((k+1:ℕ):O)+r = ω^e+(ω^e*(k:O)+r) := by rw [Nat.add_comm k 1,Nat.cast_add,mul_add,Nat.cast_one,mul_one,add_assoc]
    rw [E] at h ⊢
    have small : ω^e*(k:O)+r < ω^(e+1) := isPrincipal_add_omega0_opow (e+1)
      (by rw [opow_add_one]; exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos _ omega0_pos)) r0
    rw [mf_add h small (Ordinal.isSuccLimit_add _ l) i,mf_adds r0 l i k (le_add_self.trans_lt h),
      Nat.add_comm k 1,Nat.cast_add,mul_add,Nat.cast_one,mul_one,add_assoc]

/-! ## They form a system with Bachmann's property -/

theorem lead_dec (h : x ≠ 0) : ∃ e r : O, x = ω^e+r ∧ r < ω^(e+1) ∧ r < x+1 := by
  have a := opow_log_le_self ω h
  have b : x < ω^(log ω x+1) := by rw [← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 x
  have q := Ordinal.add_sub_cancel_of_le a
  have c : x-ω^log ω x ≤ x := Ordinal.sub_le_self _ _
  exact ⟨_,_,q.symm,c.trans_lt b,Order.lt_add_one_iff.mpr c⟩

theorem mf_props (h : x < ε₀) (l : IsSuccLimit x) :
    (∀ i, mf x i < x) ∧ StrictMono (mf x) ∧ ∀ y, y < x → ∃ i, y < mf x i := by
  have er := nt_repr h
  obtain ⟨f,q⟩ := ent_lim (o:=(nt x).1) (by rwa [er])
  have p := (nt x).1.fundamentalSequence_has_prop
  rw [q] at p
  obtain ⟨_,g,s⟩ := p
  rw [er] at s
  have v : ∀ i, mf x i = (f i).repr := fun i => by rw [mf,ent_inr q]
  refine ⟨fun i => ?_,strictMono_nat_of_lt_succ fun i => ?_,fun y hy => ?_⟩
  · rw [v]; exact lt_of_lt_of_eq (ONote.lt_def.mp (g i).2.1) er
  · rw [v,v]; exact ONote.lt_def.mp (g i).1
  · obtain ⟨i,w⟩ := s y hy; exact ⟨i,by rw [v]; exact w⟩

theorem lim_tail (l : IsSuccLimit (a+r)) (h : r ≠ 0) : IsSuccLimit r := by
  rcases ord_kinds r with rfl|⟨y,rfl⟩|q
  · exact absurd rfl h
  · exact absurd ⟨a+y,(add_assoc _ _ _).symm⟩ (lim_nsucc l)
  · exact q

theorem lim_exp (l : IsSuccLimit ((ω:O)^e)) : e ≠ 0 := by
  rintro rfl; rw [opow_zero] at l; exact lim_nsucc l ⟨0,(zero_add _).symm⟩

/-- **Bachmann's property for mathlib's sequences.** -/
theorem mf_bach : ∀ {x y : O} {n : ℕ}, x < ε₀ → IsSuccLimit x → IsSuccLimit y → mf x n < y → y < x → mf x n ≤ mf y 0 := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro y n h l ly p q
    obtain ⟨e,r,rfl,hr,-⟩ := lead_dec (lim_ne l)
    have he : e < ε₀ := eps0_of_pow (le_self_add.trans_lt h)
    have hy := q.trans h
    by_cases r0 : r = 0
    · subst r0
      rw [add_zero] at h l q p ⊢
      rcases ord_kinds e with rfl|⟨d,rfl⟩|le
      · exact absurd rfl (lim_exp l)
      · have hd : d < ε₀ := (lt_add_one d).trans he
        rw [mf_succ hd] at p ⊢
        have s := Ordinal.add_sub_cancel_of_le p.le
        have s0 : y-ω^d*((n+1 : ℕ) : O) ≠ 0 := by
          intro z; rw [z,add_zero] at s; exact p.ne s
        have small : y-ω^d*((n+1 : ℕ) : O) < ω^(d+1) := (Ordinal.sub_le_self _ _).trans_lt q
        have lr := lim_tail (s ▸ ly) s0
        rw [← s] at hy ⊢
        rw [mf_adds small lr 0 _ hy]; exact le_self_add
      · rw [mf_pow he le] at p ⊢
        obtain ⟨d,r,rfl,hr,-⟩ := lead_dec (lim_ne ly)
        have hd : d < ε₀ := eps0_of_pow (le_self_add.trans_lt hy)
        have dl : mf e n ≤ d := Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (p.trans (by
          have := add_lt_add_right hr (ω^d)
          refine isPrincipal_add_omega0_opow (d+1) ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one d)) hr)))
        have dr : d < e := (opow_lt_opow_iff_right one_lt_omega0).mp (le_self_add.trans_lt q)
        by_cases r0 : r = 0
        · subst r0
          rw [add_zero] at ly p ⊢
          have dl := (opow_lt_opow_iff_right one_lt_omega0).mp p
          rcases ord_kinds d with rfl|⟨c,rfl⟩|ld
          · exact absurd rfl (lim_exp ly)
          · rw [mf_succ ((lt_add_one c).trans hd)]
            simpa using opow_le_opow_right omega0_pos (Order.lt_add_one_iff.mp dl)
          · rw [mf_pow hd ld]
            exact opow_le_opow_right omega0_pos (ih e (lt_pow0 he |>.trans_le (by simp)) he le ld dl dr)
        · rw [mf_add hy hr (lim_tail ly r0)]
          exact (opow_le_opow_right omega0_pos dl).trans le_self_add
    · have lr := lim_tail l r0
      rw [mf_add h hr lr] at p ⊢
      have w : ω^e ≤ y := le_self_add.trans p.le
      have s := Ordinal.add_sub_cancel_of_le w
      have c1 : mf r n < y-ω^e := by rw [← s] at p; exact lt_of_add_lt_add_left p
      have c2 : y-ω^e < r := by rw [← s] at q; exact lt_of_add_lt_add_left q
      have ls := lim_tail (s ▸ ly) (lt_of_le_of_lt zero_le c1).ne'
      have rl : r < ω^e+r := by
        refine lt_of_le_of_ne le_add_self fun z => ?_
        -- `ω^e + r = r` is impossible for `r < ω^(e+1)`
        have := (Ordinal.add_eq_right_iff_mul_omega0_le (a:=ω^e) (b:=r)).mp z.symm
        rw [← opow_add_one] at this; exact this.not_gt hr
      rw [← s] at hy ⊢
      rw [mf_add hy (c2.trans hr) ls]
      exact add_le_add_right (ih r rl (rl.trans h) lr ls c1 c2) _

/-- **mathlib's fundamental sequences form a system with Bachmann's property** on the ordinals below ε₀. -/
theorem sys0 : FSys {x : O | x < ε₀} mf where
  down h l := l.trans_lt h
  lt h l := (mf_props h l).1
  mono h l := (mf_props h l).2.1
  sup h l := (mf_props h l).2.2 _
  bach h l := mf_bach h l
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.sys0

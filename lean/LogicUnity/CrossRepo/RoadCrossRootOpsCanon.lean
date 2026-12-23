import LogicUnity.CrossRepo.RoadCrossRootOpsTape

/-!
# CROSS-ROOT: a canonical tape for every tape of the joint class

* `inzB`: a program that decides `InZ` on normal terms (`inzB_iff`); it reads only the term. `attB` decides `Att`.
* `termE P h`: the normal term of the tape `P`, where `h` says that the search ends; `termZ P p` for `p : OrdZ P`.
* `canonE P h : Option Pat` answers exactly on `OrdZ` (`canonE_class`). `canonZ P p : Pat` for `p : OrdZ P`:
  **`canonZ_in`** (in `OrdZ`), **`canonZ_rank`** (same rank), **`canonZ_iff`** (equal ranks exactly for equal values),
  **`canonZ_idem`** (its own value).
There is no computed bound for the search in `termE`; `h` and `p` are proofs and are not used in the run.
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
variable {U V W P Q R : Pat} {D E : Desc} {x y a b : O} {n k : ℕ} {t s e r : Te Ix}

/-! ## The condition is decided on the term -/

mutual
def printB : ℕ → Expr → Bool
  | _, .seed => true
  | i, .move j a b s => decide (i ≤ j) && printB j a && printB j b && printS j s
def printS : ℕ → Cnf → Bool
  | _, [] => true
  | _, (none,_)::_ => false
  | i, (some u,_)::t => printB i u && printS i t
end

mutual
theorem printB_iff : ∀ (w : Expr) (i : ℕ), printB i w = true ↔ Printable i w
  | .seed, _ => by simp [printB,Printable]
  | .move j a b s, i => by
    simp only [printB,Printable,Bool.and_eq_true,decide_eq_true_eq,printB_iff a,printB_iff b,printS_iff s,and_assoc]
theorem printS_iff : ∀ (c : Cnf) (i : ℕ), printS i c = true ↔ PrintableSum i c
  | [], _ => by simp [printS,PrintableSum]
  | (none,_)::_, _ => by simp [printS,PrintableSum]
  | (some u,_)::t, i => by simp only [printS,PrintableSum,Bool.and_eq_true,printB_iff u,printS_iff t]
end

mutual
def heldB : Expr → Bool
  | .seed => true
  | .move i u v s => (heldB u && heldB v && heldBS s) && (!s.isEmpty || printB 0 (.move i u v []))
def heldBS : Cnf → Bool
  | [] => true
  | (none,_)::t => heldBS t
  | (some w,_)::t => heldB w && heldBS t
end

mutual
theorem heldB_iff : ∀ w : Expr, heldB w = true ↔ Held w
  | .seed => by simp [heldB,Held]
  | .move i u v s => by
    simp only [heldB,Held,Bool.and_eq_true,Bool.or_eq_true,heldB_iff u,heldB_iff v,heldBS_iff s,printB_iff,and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    cases s <;> simp
theorem heldBS_iff : ∀ c : Cnf, heldBS c = true ↔ HeldS c
  | [] => by simp [heldBS,HeldS]
  | (none,_)::t => by simp only [heldBS,HeldS,heldBS_iff t]
  | (some w,_)::t => by simp only [heldBS,HeldS,Bool.and_eq_true,heldB_iff w,heldBS_iff t]
end

/-- The last exponent of a notation is not zero. -/
def limB : ONote → Bool
  | .zero => false
  | .oadd .zero _ .zero => false
  | .oadd _ _ .zero => true
  | .oadd _ _ (.oadd e n a) => limB (.oadd e n a)

theorem oadd_low (e : ONote) (n : ℕ+) (a : ONote) : 0 < (ONote.oadd e n a).repr := ONote.oadd_pos e n a

theorem limB_iff : ∀ f : ONote, f.NF → (limB f = true ↔ Order.IsSuccLimit f.repr)
  | .zero, _ => by
    rw [limB]
    exact iff_of_false (by simp) (fun h => h.ne_bot rfl)
  | .oadd .zero m .zero, _ => by
    rw [limB]
    refine iff_of_false (by simp) ?_
    have e : (ONote.oadd .zero m .zero).repr = ((m:ℕ):O) := by simp [ONote.repr]
    rw [e]
    obtain ⟨k,hk⟩ : ∃ k : ℕ, (m:ℕ) = k+1 := ⟨m-1,by have := m.pos; omega⟩
    rw [hk,Nat.cast_succ]
    exact Order.not_isSuccLimit_add_one _
  | .oadd (.oadd e' n' a') m .zero, h => by
    refine iff_of_true rfl ?_
    change Order.IsSuccLimit ((ω:O)^(ONote.oadd e' n' a').repr*((m:ℕ):O)+0)
    rw [add_zero]
    refine isSuccLimit_mul_left (isSuccLimit_opow_left isSuccLimit_omega0 ?_) (by exact_mod_cast m.pos)
    exact (oadd_low _ _ _).ne'
  | .oadd e m (.oadd e' n' a'), h => by
    rw [limB,limB_iff _ h.snd]
    change _ ↔ Order.IsSuccLimit ((ω:O)^e.repr*((m:ℕ):O)+(ONote.oadd e' n' a').repr)
    constructor
    · exact isSuccLimit_add _
    · intro l
      rcases Ordinal.zero_or_succ_or_isSuccLimit (ONote.oadd e' n' a').repr with z|⟨c,hc⟩|z
      · exact absurd z (oadd_low _ _ _).ne'
      · rw [← hc,Order.succ_eq_add_one,← add_assoc] at l
        exact absurd l (Order.not_isSuccLimit_add_one _)
      · exact z

def attB : Desc → Bool
  | .low f => decide (f < indexBound) || limB f.1
  | .idx c => heldBS c

/-- **`Att` is decided by reading the description.** -/
theorem attB_iff (D : Desc) : attB D = true ↔ Att D := by
  cases D with
  | low f => rw [attB,Att,Bool.or_eq_true,decide_eq_true_eq,Compose.low_index,limB_iff f.1 f.2]; rfl
  | idx c => exact heldBS_iff c

/-- All letters are small. -/
def lowB : Te Ix → Bool
  | .z => true
  | .pw e r => lowB e && lowB r
  | .ep D r => (match D.d with | .low f => decide (f < indexBound) | .idx _ => false) && lowB r

theorem lowB_iff : ∀ t : Te Ix, lowB t = true ↔ vl t < powerLimit
  | .z => iff_of_true rfl (epsilon_pos _)
  | .pw e r => by
    rw [lowB,Bool.and_eq_true,lowB_iff e,lowB_iff r]
    exact ⟨fun h => powerLimit_add (powerLimit_omega h.1) h.2,fun h =>
      ⟨lt_of_le_of_lt ((right_le_opow _ one_lt_omega0).trans le_self_add) h,lt_of_le_of_lt le_add_self h⟩⟩
  | .ep D r => by
    have q : (match D.d with | .low f => decide (f < indexBound) | .idx _ => false) = true ↔ D.d.rank < powerLimit := by
      constructor
      · intro h
        split at h
        next f e =>
          rw [e]
          exact base_step.normal.strictMono (Compose.low_index.mp (of_decide_eq_true h))
        next => cases h
      · intro h
        obtain ⟨f,e,h⟩ := att_of_low D.ok h
        rw [e]
        exact decide_eq_true (Compose.low_index.mpr h)
    rw [lowB,Bool.and_eq_true,q,lowB_iff r,vl_ep]
    exact ⟨fun h => powerLimit_add h.1 h.2,fun h =>
      ⟨lt_of_le_of_lt le_self_add h,lt_of_le_of_lt le_add_self h⟩⟩

/-- The term of a number. -/
def numB : Te Ix → Bool
  | .z => true
  | .pw .z r => numB r
  | _ => false

theorem numB_iff : ∀ t : Te Ix, numB t = true ↔ ∃ n, t = numT n
  | .z => iff_of_true rfl ⟨0,rfl⟩
  | .pw .z r => by
    rw [numB,numB_iff r]
    constructor
    · rintro ⟨n,rfl⟩; exact ⟨n+1,rfl⟩
    · rintro ⟨_|n,h⟩
      · cases h
      · injection h with _ h; exact ⟨n,h⟩
  | .pw (.pw _ _) _ => by
    refine iff_of_false (by simp [numB]) ?_
    rintro ⟨_|n,h⟩
    · cases h
    · injection h with h _; cases h
  | .pw (.ep _ _) _ => by
    refine iff_of_false (by simp [numB]) ?_
    rintro ⟨_|n,h⟩
    · cases h
    · injection h with h _; cases h
  | .ep _ _ => by
    refine iff_of_false (by simp [numB]) ?_
    rintro ⟨_|n,h⟩ <;> cases h

/-- An attained epsilon number and a number. -/
def epB : Te Ix → Bool
  | .ep D r => attB D.d && numB r
  | _ => false

theorem epB_iff : ∀ t : Te Ix, epB t = true ↔ ∃ (D : Ix) (m : ℕ), Att D.d ∧ t = .ep D (numT m)
  | .z => iff_of_false (by simp [epB]) (by rintro ⟨_,_,_,h⟩; cases h)
  | .pw _ _ => iff_of_false (by simp [epB]) (by rintro ⟨_,_,_,h⟩; cases h)
  | .ep D r => by
    rw [epB,Bool.and_eq_true,attB_iff,numB_iff]
    constructor
    · rintro ⟨a,m,rfl⟩; exact ⟨D,m,a,rfl⟩
    · rintro ⟨E,m,a,h⟩
      injection h with h k
      subst h; exact ⟨a,m,k⟩

def digB (e : Te Ix) : Bool := lowB e || epB e

/-- **The condition on an exponent is decided on its term.** -/
theorem digB_iff (n : Nz e) : digB e = true ↔ Dig (vl e) := by
  rw [digB,Bool.or_eq_true,lowB_iff,epB_iff]
  refine or_congr_right ?_
  constructor
  · rintro ⟨D,m,a,rfl⟩
    exact ⟨D.d,D.ok,a,m,by rw [vl_ep,(numT_spec m).2]⟩
  · rintro ⟨D,ok,h,m,q⟩
    refine ⟨⟨D,ok⟩,m,h,Te.val_inj n (nz_rank_add ⟨D,ok⟩ m) ?_⟩
    change vl e = vl _
    rw [vl_ep,(numT_spec m).2]; exact q

def inzB : Te Ix → Bool
  | .z => true
  | .pw e r => digB e && inzB r
  | .ep D r => attB D.d && inzB r

/-- **Whether the value of a normal term is a rank in `OrdZ` is decided by reading the term.** -/
theorem inzB_iff : ∀ {t : Te Ix}, Nz t → (inzB t = true ↔ InZ t)
  | .z, _ => iff_of_true rfl trivial
  | .pw e r, n => by rw [inzB,Bool.and_eq_true,digB_iff n.1,inzB_iff n.2.1]; rfl
  | .ep D r, n => by rw [inzB,Bool.and_eq_true,attB_iff,inzB_iff n.1,inz_ep]

/-! ## The term of a tape -/

/-- The normal term of a tape on which the search ends; no answer outside `OrdZ`. -/
def termE (P : Pat) (h : Ends P) : Option (Te Ix) :=
  match e : readF P h with
  | none => none
  | some t => some (toTe t (readF_sound h e).nf)

theorem termE_some {h : Ends P} (e : termE P h = some t) :
    Nz t ∧ InZ t ∧ OrdZ P ∧ HasRankRaw P (vl t) := by
  unfold termE at e
  split at e
  next => cases e
  next u q =>
    obtain rfl := Option.some.inj e
    obtain ⟨a,b⟩ := toTe_spec u (readF_sound h q).nf
    have z : OrdZ P := (readF_iffZ h).mp (by rw [q]; rfl)
    have r : HasRankRaw P (vl (toTe u (readF_sound h q).nf)) := by rw [b]; exact (readF_sound h q).rank
    exact ⟨a,(inz_iff a).mpr ⟨P,z,r⟩,z,r⟩

theorem termE_class (h : Ends P) : (termE P h).isSome = true ↔ OrdZ P := by
  refine ⟨fun k => ?_,fun k => ?_⟩
  · obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp k
    exact (termE_some e).2.2.1
  · obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp ((readF_iffZ h).mpr k)
    unfold termE
    split
    next q => rw [e] at q; cases q
    next => rfl

/-- **The normal term of a tape of `OrdZ`.** -/
def termZ (P : Pat) (p : OrdZ P) : Te Ix := (termE P p.ends).get ((termE_class _).mpr p)

theorem termZ_eq (p : OrdZ P) : termE P p.ends = some (termZ P p) := (Option.some_get _).symm

theorem termZ_spec (p : OrdZ P) : Nz (termZ P p) ∧ InZ (termZ P p) ∧ HasRankRaw P (vl (termZ P p)) := by
  obtain ⟨a,b,_,d⟩ := termE_some (termZ_eq p)
  exact ⟨a,b,d⟩

/-- The term depends only on the rank. -/
theorem termZ_unique (p : OrdZ P) (n : Nz t) (r : HasRankRaw P (vl t)) : termZ P p = t :=
  Te.val_inj (termZ_spec p).1 n (hasRankRaw_unique (termZ_spec p).2.2 r)

/-- **Reading what was written.** -/
theorem termZ_tape (n : Nz t) (p : OrdZ (tapeZ t)) : termZ (tapeZ t) p = t :=
  termZ_unique p n (tapeZ_rank t).2

/-! ## The canonical tape -/

/-- **The canonical tape of a tape of `OrdZ`.** -/
def canonZ (P : Pat) (p : OrdZ P) : Pat := tapeZ (termZ P p)

/-- The same for a tape on which the search ends, with the answer "no". -/
def canonE (P : Pat) (h : Ends P) : Option Pat := (termE P h).map tapeZ

theorem canonE_class (h : Ends P) : (canonE P h).isSome = true ↔ OrdZ P := by
  rw [canonE,Option.isSome_map,termE_class]

theorem canonE_eq (h : Ends P) (p : OrdZ P) : canonE P h = some (canonZ P p) := by
  rw [canonE,show termE P h = some (termZ P p) from termZ_eq p]; rfl

/-- **The canonical tape is in the class.** -/
theorem canonZ_in (p : OrdZ P) : OrdZ (canonZ P p) :=
  tapeZ_in (termZ_spec p).1 (termZ_spec p).2.1

/-- **It has the same rank.** -/
theorem canonZ_rank (p : OrdZ P) : HasRankRaw P x ↔ HasRankRaw (canonZ P p) x := by
  have a := (termZ_spec p).2.2
  have b := (tapeZ_rank (termZ P p)).2
  exact ⟨fun h => hasRankRaw_unique a h ▸ b,fun h => hasRankRaw_unique b h ▸ a⟩

/-- **Equal ranks exactly for equal values.** -/
theorem canonZ_iff (p : OrdZ P) (q : OrdZ Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    x = y ↔ canonZ P p = canonZ Q q := by
  constructor
  · rintro rfl
    have e : vl (termZ Q q) = x := hasRankRaw_unique (termZ_spec q).2.2 hy
    rw [canonZ,canonZ,termZ_unique p (termZ_spec q).1 (by rw [e]; exact hx)]
  · intro e
    have h := (canonZ_rank p).mp hx
    rw [e] at h
    exact hasRankRaw_unique h ((canonZ_rank q).mp hy)

/-- The tape of a normal term with `InZ` is canonical. -/
theorem canonZ_tape (n : Nz t) (p : OrdZ (tapeZ t)) : canonZ (tapeZ t) p = tapeZ t := by
  rw [canonZ,termZ_tape n]

/-- **The value is its own value.** -/
theorem canonZ_idem (p : OrdZ P) (q : OrdZ (canonZ P p)) : canonZ (canonZ P p) q = canonZ P p :=
  canonZ_tape (termZ_spec p).1 q

/-! ## Writing a term of `Ot` -/

/-- **The program from `Ot`.** -/
def tapeO (t : Ot) (h : t.Nf) : Pat := tapeZ (toTe t h)

/-- For **every** normal term: a valid tape with the term as its rank. -/
theorem tapeO_rank {t : Ot} (h : t.Nf) : Valid (tapeO t h) ∧ HasRankRaw (tapeO t h) t.val := by
  have q := tapeZ_rank (toTe t h)
  rwa [(toTe_spec t h).2] at q

/-- **It lies in `OrdZ` exactly if the value is a rank in `OrdZ`**, and `inzB` decides this. -/
theorem tapeO_iff {t : Ot} (h : t.Nf) : (OrdZ (tapeO t h) ↔ ∃ P, OrdZ P ∧ HasRankRaw P t.val) ∧
    (OrdZ (tapeO t h) ↔ inzB (toTe t h) = true) := by
  have n := (toTe_spec t h).1
  rw [tapeO,tapeZ_iff n,ot_ranks h,inzB_iff n]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- Equal values exactly for equal tapes. -/
theorem tapeO_inj {t u : Ot} (h : t.Nf) (k : u.Nf) : t.val = u.val ↔ tapeO t h = tapeO u k := by
  constructor
  · intro e
    rw [tapeO,tapeO,Te.val_inj (toTe_spec t h).1 (toTe_spec u k).1
      (((toTe_spec t h).2.trans e).trans (toTe_spec u k).2.symm)]
  · intro e
    have q := (tapeO_rank h).2
    rw [e] at q
    exact hasRankRaw_unique q (tapeO_rank k).2

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonZ_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeO_iff

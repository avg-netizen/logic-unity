import LogicUnity.CrossRepo.RoadCrossRootUniqOut

/-!
# CROSS-ROOT: words with links to the last letter only

`Fl d o j w`: in the word `w`, whose positions have the numbers `j, j+1, …`, every link points to the last
letter before it (`o` is the last letter before `w`). `flat_lo`: the sum of such a word has finite exponents only.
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
open Script
variable {d i j n : ℕ} {o : Option ℕ} {S x s a : Script} {L : ℕ → Prop}

/-- Every link points to the last letter. -/
def Fl (d : ℕ) : Option ℕ → ℕ → Word → Prop
  | _, _, [] => True
  | o, j, p::t => (p < d ∧ Fl d (some j) (j+1) t) ∨ (d ≤ p ∧ o = some p ∧ Fl d o (j+1) t)

/-- References in `L`, loops with count one. -/
def Cl (L : ℕ → Prop) : Script → Prop
  | .nil => True
  | .say q => L q
  | .seq s t => Cl L s ∧ Cl L t
  | .loop s a => Cl L s ∧ a = .say 0

/-- The same at the top, the loops without the reference `o`. -/
def Op1 (L : ℕ → Prop) (o : Option ℕ) : Script → Prop
  | .nil => True
  | .say q => L q ∨ o = some q
  | .seq s t => Op1 L o s ∧ Op1 L o t
  | .loop s a => Cl L (.loop s a)

theorem Cl.op : ∀ {S : Script}, Cl L S → Op1 L o S
  | .nil, _ => trivial
  | .say _, h => .inl h
  | .seq _ _, h => ⟨h.1.op,h.2.op⟩
  | .loop _ _, h => h

theorem sel_dead (hi : ¬ L i) : ∀ {s : Script}, Cl L s → (Script.select i true s).live = false
  | .nil, _ => rfl
  | .say p, h => by
    have : p ≠ i := fun e => hi (e ▸ h)
    simp [Script.select,this,Script.live]
  | .seq _ _, h => by simp [Script.select,Script.live,sel_dead hi h.1,sel_dead hi h.2]
  | .loop _ _, h => by simp [Script.select,Script.live,sel_dead hi h.1]

theorem sel_cl : ∀ {s : Script}, Cl L s → Cl L (Script.select i false s)
  | .nil, _ => trivial
  | .say p, h => by rw [Script.select]; split_ifs; exacts [h,trivial]
  | .seq _ _, h => ⟨sel_cl h.1,sel_cl h.2⟩
  | .loop _ _, h => ⟨sel_cl h.1,h.2⟩

theorem process_loop (hi : ¬ L i) (h : Cl L (.loop s a)) :
    process i x (.loop s a) = .seq x (.loop (Script.select i false s) (.say 0)) := by
  obtain ⟨h,rfl⟩ := h
  rw [process]
  simp [Script.live,sel_dead hi h]

/-- The letter `i` takes its links. -/
theorem process_let (hi : ¬ L i) : ∀ {S x : Script}, Op1 L (some i) S → Cl L x → Cl L (process i x S)
  | .nil, _, _, hx => hx
  | .say q, x, h, hx => by
    rw [process]
    split_ifs with e
    · exact ⟨hx,rfl⟩
    · exact ⟨hx,h.resolve_right fun k => e (Option.some.inj k).symm⟩
  | .seq _ _, _, h, hx => by rw [process]; exact process_let hi h.2 (process_let hi h.1 hx)
  | .loop s a, x, h, hx => by rw [process_loop hi h]; exact ⟨hx,sel_cl h.1,rfl⟩

/-- A number without references. -/
theorem process_link (hi : ¬ L i) (ho : o ≠ some i) : ∀ {S x : Script}, Op1 L o S → Op1 L o x →
    Op1 L o (process i x S)
  | .nil, _, _, hx => hx
  | .say q, x, h, hx => by
    rw [process]
    split_ifs with e
    · subst e; exact absurd h (not_or.mpr ⟨hi,ho⟩)
    · exact ⟨hx,h⟩
  | .seq _ _, _, h, hx => by rw [process]; exact process_link hi ho h.2 (process_link hi ho h.1 hx)
  | .loop s a, x, h, hx => by rw [process_loop hi h]; exact ⟨hx,sel_cl h.1,rfl⟩

theorem read_fl (hL : ∀ q, L q → q < d) : ∀ (w : Word) {o : Option ℕ} {j : ℕ}, Fl d o j w →
    (∀ p ∈ w, p < d → L p) → d ≤ j → (∀ q, o = some q → q < j) → Op1 L o (Script.read j w)
  | [], _, _, _, _, _, _ => trivial
  | p::t, o, j, h, k, l, m => by
    have hj : ¬ L j := fun q => absurd (hL j q) (not_lt.mpr l)
    have k' : ∀ p ∈ t, p < d → L p := fun p q => k p (List.mem_cons_of_mem _ q)
    rw [Script.read]
    rcases h with ⟨a,h⟩|⟨_,e,h⟩
    · exact (process_let hj (read_fl hL t h k' (by omega) fun q e => by
        obtain rfl := Option.some.inj e; omega) (show Cl L (.say p) from k p List.mem_cons_self a)).op
    · refine process_link hj (fun q => ?_) (read_fl hL t h k' (by omega) fun q e => (m q e).trans (Nat.lt_succ_self _))
        (.inr e)
      exact (m j q).ne rfl

theorem Op1.cl : ∀ {S : Script}, Op1 L none S → Cl L S
  | .nil, _ => trivial
  | .say _, h => h.resolve_right fun q => by cases q
  | .seq _ _, h => ⟨h.1.cl,h.2.cl⟩
  | .loop _ _, h => h

/-! ## Finite exponents -/

theorem fin1_iff (e : NONote) : fin1 e = true ↔ e.repr < (ω:O) := by
  obtain ⟨e,h⟩ := e
  unfold fin1
  change (natOf e).isSome = true ↔ e.repr < (ω:O)
  cases e with
  | zero => exact ⟨fun _ => omega0_pos,fun _ => rfl⟩
  | oadd a n b =>
    cases a with
    | zero =>
      have hb : b.repr = 0 := by
        have := h.snd'.repr_lt
        change b.repr < (ω:O)^(0:O) at this
        rw [opow_zero] at this
        exact Order.lt_one_iff.mp this
      obtain rfl : b = .zero := by
        haveI := h.snd
        haveI : ONote.zero.NF := ONote.NF.zero
        exact ONote.repr_inj.mp (hb.trans rfl)
      refine ⟨fun _ => ?_,fun _ => rfl⟩
      change (ω:O)^(0:O)*((n:ℕ):O)+0 < _
      rw [opow_zero,one_mul,add_zero]; exact natCast_lt_omega0 _
    | oadd a' n' b' =>
      refine ⟨fun q => by simp [natOf] at q,fun q => absurd q (not_lt.mpr ?_)⟩
      have p : (1:O) ≤ (ONote.oadd a' n' b').repr :=
        Order.one_le_iff_pos.mpr (lt_of_lt_of_le (opow_pos _ omega0_pos) (ONote.omega0_le_oadd a' n' b'))
      calc (ω:O) = ω^(1:O) := (opow_one _).symm
        _ ≤ ω^(ONote.oadd a' n' b').repr := opow_le_opow_right omega0_pos p
        _ ≤ _ := ONote.omega0_le_oadd _ n b

theorem loS_iff : ∀ c : Cnf, loS c = true ↔ ∀ o e, (o,e) ∈ c → fin1 e = true ∧ ∀ w, o = some w → loB w = true
  | [] => ⟨fun _ _ _ m => absurd m List.not_mem_nil,fun _ => rfl⟩
  | (o,e)::t => by
    have q := loS_iff t
    constructor
    · intro h o' e' m
      have h' : (fin1 e = true ∧ ∀ w, o = some w → loB w = true) ∧ loS t = true := by
        cases o with
        | none =>
          rw [loS,Bool.and_eq_true_iff] at h
          exact ⟨⟨h.1,fun _ q => by cases q⟩,h.2⟩
        | some w =>
          rw [loS,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at h
          exact ⟨⟨h.1.2,fun _ q => Option.some.inj q ▸ h.1.1⟩,h.2⟩
      rcases List.mem_cons.mp m with m|m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj m; exact h'.1
      · exact q.mp h'.2 _ _ m
    · intro h
      have a := h o e List.mem_cons_self
      have b := q.mpr fun o e m => h o e (List.mem_cons_of_mem _ m)
      cases o with
      | none => rw [loS,a.1,b]; rfl
      | some w => rw [loS,a.2 w rfl,a.1,b]; rfl

theorem mem_addOnto {o o' : Option Expr} {e e' : NONote} {ys : Cnf} : ∀ {xs : Cnf},
    (o',e') ∈ cnfAddOnto o e ys xs → (o',e') ∈ xs ∨ (o',e') ∈ ys
  | [], h => .inr h
  | (o1,e1)::t, h => by
    unfold cnfAddOnto at h
    split at h
    · exact .inr h
    · rcases List.mem_cons.mp h with h|h
      · exact .inl (h ▸ List.mem_cons_self)
      · exact (mem_addOnto h).imp_left (List.mem_cons_of_mem _)

theorem loS_add {c c' : Cnf} (h : loS c = true) (h' : loS c' = true) : loS (cnfAdd c c') = true := by
  unfold cnfAdd
  split
  · exact h
  · refine (loS_iff _).mpr fun o e m => ?_
    rcases mem_addOnto m with m|m
    · exact (loS_iff _).mp h o e m
    · exact (loS_iff _).mp h' o e m

theorem loS_mul {c : Cnf} {f : NONote} (h : loS c = true) (hf : f.repr < (ω:O)) : loS (cnfMulPow c f) = true := by
  unfold cnfMulPow
  split
  · rfl
  next o e t =>
    split_ifs
    · have a := (loS_iff _).mp h o e List.mem_cons_self
      refine (loS_iff _).mpr fun o' e' m => ?_
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      refine ⟨(fin1_iff _).mpr ?_,a.2⟩
      rw [NONote.repr_add]
      exact isPrincipal_add_omega0 ((fin1_iff _).mp a.1) hf
    · exact h

theorem script_lo (kids : Fin d → Expr) (hk : ∀ p (h : p < d), L p → loB (kids ⟨p,h⟩) = true) :
    ∀ {S : Script}, Cl L S → loS (scriptToCnf d kids S) = true
  | .nil, _ => rfl
  | .say p, h => by
    have z : fin1 0 = true := rfl
    rw [scriptToCnf]
    split_ifs with l
    · rw [loS,hk p l h,z]; rfl
    · rw [loS,z]; rfl
  | .seq _ _, h => by rw [scriptToCnf]; exact loS_add (script_lo kids hk h.1) (script_lo kids hk h.2)
  | .loop s a, h => by
    obtain ⟨h,rfl⟩ := h
    rw [scriptToCnf]
    refine loS_mul (script_lo kids hk h) ?_
    rw [PointerCover.Stack.cnf,show (NONote.ofNat 1).repr = ((1:ℕ):O) from ONote.repr_ofNat 1]
    exact natCast_lt_omega0 1

/-- **The sum of a word with links to the last letter only has finite exponents.** -/
theorem flat_lo {w : Word} (kids : Fin d → Expr) (h : Fl d none d w)
    (hk : ∀ p (h : p < d), p ∈ w → loB (kids ⟨p,h⟩) = true) :
    loS (scriptToCnf d kids (Script.read d w)) = true := by
  let L : ℕ → Prop := fun q => q < d ∧ q ∈ w
  exact script_lo (L:=L) kids (fun p l q => hk p l q.2)
    (read_fl (L:=L) (fun q m => m.1) w h (fun p m l => ⟨l,m⟩) le_rfl fun _ q => by cases q).cl

/-! ## The normal form keeps the exponents -/

theorem lo_leading {s : Cnf} (h : loS s = true) : loB (leading s) = true := by
  cases s with
  | nil => rfl
  | cons a t =>
    obtain ⟨o,e⟩ := a
    cases o with
    | none => rfl
    | some w => exact ((loS_iff _).mp h _ _ List.mem_cons_self).2 w rfl

mutual
theorem lo_tidy : ∀ w : Expr, loB w = true → loB (tidy w) = true
  | .seed, _ => rfl
  | .move i u v s, h => by
    simp only [loB,Bool.and_eq_true_iff] at h
    have a := lo_tidy u h.1.1
    have b := lo_tidy v h.1.2
    have c := lo_tidyS s h.2
    rw [tidy]
    unfold Mixed.Normal.collapse
    dsimp only
    split_ifs
    · exact b
    · exact lo_leading c
    · simp only [loB,a,b,c]; rfl
theorem lo_tidyS : ∀ c : Cnf, loS c = true → loS (tidySum c) = true
  | [], _ => rfl
  | (none,e)::t, h => by
    simp only [loS,Bool.and_eq_true_iff] at h
    rw [tidySum,loS,h.1,lo_tidyS t h.2]; rfl
  | (some w,e)::t, h => by
    simp only [loS,Bool.and_eq_true_iff] at h
    rw [tidySum,loS,lo_tidy w h.1.1,h.1.2,lo_tidyS t h.2]; rfl
end

mutual
theorem lo_fr : ∀ w : Expr, loB w = true → frB w = true
  | .seed, _ => rfl
  | .move i u v s, h => by
    simp only [loB,Bool.and_eq_true_iff] at h
    simp only [frB,lo_fr u h.1.1,lo_fr v h.1.2,lo_frS s h.2,h.1.1,h.1.2]; simp
theorem lo_frS : ∀ c : Cnf, loS c = true → frS c = true
  | [], _ => rfl
  | (none,e)::t, h => by
    simp only [loS,Bool.and_eq_true_iff] at h
    rw [frS]; exact lo_frS t h.2
  | (some w,e)::t, h => by
    simp only [loS,Bool.and_eq_true_iff] at h
    rw [frS,lo_fr w h.1.1,lo_frS t h.2]; rfl
end

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

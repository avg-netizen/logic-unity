import LogicUnity.CrossRepo.RoadCrossRootIncSame

/-!
# CROSS-ROOT: words with index letters over a base with the same head
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {U : Pat} {i n : ℕ} {u v : Expr} {s : Cnf} {f : NONote}

/-! ## Digits of Codex's exact sums -/

theorem mem_addOnto {o₂ : Option Expr} {e₂ : NONote} {ys : Cnf} {d : Option Expr × NONote} :
    ∀ xs : Cnf, d ∈ cnfAddOnto o₂ e₂ ys xs → d ∈ xs ∨ d ∈ ys
  | [], h => .inr h
  | (o₁,e₁)::t, h => by
    rw [cnfAddOnto] at h
    split at h
    · exact .inr h
    · rcases List.mem_cons.mp h with rfl|h
      · exact .inl List.mem_cons_self
      · rcases mem_addOnto t h with a|a
        · exact .inl (List.mem_cons_of_mem _ a)
        · exact .inr a

theorem mem_add {xs ys : Cnf} {d : Option Expr × NONote} (h : d ∈ cnfAdd xs ys) :
    d ∈ xs ∨ d ∈ ys := by
  cases ys with
  | nil => exact .inl h
  | cons hd t => exact mem_addOnto xs h

/-- A property of the expressions occurring in the digits of a sum. -/
def Digs (Q : Expr → Prop) (c : Cnf) : Prop := ∀ o e, (o,e) ∈ c → ∀ w, o = some w → Q w

theorem Digs.add {Q : Expr → Prop} {xs ys : Cnf} (a : Digs Q xs) (b : Digs Q ys) :
    Digs Q (cnfAdd xs ys) := by
  intro o e m w ow
  rcases mem_add m with h|h
  · exact a o e h w ow
  · exact b o e h w ow

/-- The NONote one. -/
def nOne : NONote := wDigit 0

theorem nOne_repr : nOne.repr = 1 := by
  rw [nOne,wDigit_repr]
  norm_num

theorem nOne_pos : (0:NONote) < nOne := by
  change (0:NONote).repr < nOne.repr
  rw [nOne_repr]
  exact zero_lt_one

theorem mulPow_one (o : Option Expr) (e : NONote) (t : Cnf) :
    cnfMulPow ((o,e)::t) nOne = [(o,e+nOne)] := by
  change (if (0:NONote) < nOne then [(o,e+nOne)] else (o,e)::t) = _
  rw [if_pos nOne_pos]

theorem Digs.mulOne {Q : Expr → Prop} {xs : Cnf} (a : Digs Q xs) : Digs Q (cnfMulPow xs nOne) := by
  cases xs with
  | nil => exact a
  | cons hd t =>
    obtain ⟨o,e⟩ := hd
    rw [mulPow_one]
    intro o' e' m w ow
    obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    exact a o' e List.mem_cons_self w ow

theorem Digs.print {c : Cnf} (a : Digs (Printable i) c)
    (b : ∀ e, (none,e) ∈ c → 0 < e.repr) : PrintSum i c := by
  induction c with
  | nil => trivial
  | cons hd t ih =>
    obtain ⟨o,e⟩ := hd
    have at' : Digs (Printable i) t := fun o' e' m => a o' e' (List.mem_cons_of_mem _ m)
    have bt : ∀ e, (none,e) ∈ t → 0 < e.repr := fun e' m => b e' (List.mem_cons_of_mem _ m)
    cases o with
    | none => exact ⟨b e List.mem_cons_self,ih at' bt⟩
    | some w => exact ⟨a _ e List.mem_cons_self w rfl,ih at' bt⟩

theorem Digs.clean {c : Cnf} (a : Digs (Clean F) c) : CleanSum F c := by
  induction c with
  | nil => trivial
  | cons hd t ih =>
    obtain ⟨o,e⟩ := hd
    have at' : Digs (Clean F) t := fun o' e' m => a o' e' (List.mem_cons_of_mem _ m)
    cases o with
    | none => exact ih at'
    | some w => exact ⟨a _ e List.mem_cons_self w rfl,ih at'⟩

theorem Digs.stage {c : Cnf} (a : Digs (fun w => lastStage w ≤ n) c) : lastSum c ≤ n := by
  induction c with
  | nil => exact Nat.zero_le n
  | cons hd t ih =>
    obtain ⟨o,e⟩ := hd
    have at' : Digs (fun w => lastStage w ≤ n) t :=
      fun o' e' m => a o' e' (List.mem_cons_of_mem _ m)
    cases o with
    | none => exact ih at'
    | some w =>
      rw [lastSum]
      exact max_le (a _ e List.mem_cons_self w rfl) (ih at')

theorem digs_of_printable : ∀ c : Cnf, PrintableSum i c → Digs (Printable i) c
  | [], _ => fun _ _ m => absurd m List.not_mem_nil
  | (none,_)::_, h => h.elim
  | (some w,e)::t, h => by
    intro o' e' m w' ow
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      obtain rfl := Option.some.inj ow
      exact h.1
    · exact digs_of_printable t h.2 o' e' m w' ow

theorem no_none_of_printable : ∀ c : Cnf, PrintableSum i c → ∀ e, (none,e) ∉ c
  | [], _ => fun _ m => absurd m List.not_mem_nil
  | (none,_)::_, h => h.elim
  | (some w,e)::t, h => by
    intro e' m
    rcases List.mem_cons.mp m with eq|m
    · cases (Prod.mk.inj eq).1
    · exact no_none_of_printable t h.2 e' m

theorem digs_of_clean : ∀ c : Cnf, CleanSum F c → Digs (Clean F) c
  | [], _ => fun _ _ m => absurd m List.not_mem_nil
  | (none,_)::t, h => by
    intro o' e' m w' ow
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      cases ow
    · exact digs_of_clean t h o' e' m w' ow
  | (some w,e)::t, h => by
    intro o' e' m w' ow
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      obtain rfl := Option.some.inj ow
      exact h.1
    · exact digs_of_clean t h.2 o' e' m w' ow

theorem digs_of_stage : ∀ c : Cnf, lastSum c ≤ n → Digs (fun w => lastStage w ≤ n) c
  | [], _ => fun _ _ m => absurd m List.not_mem_nil
  | (none,_)::t, h => by
    intro o' e' m w' ow
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      cases ow
    · exact digs_of_stage t h o' e' m w' ow
  | (some w,e)::t, h => by
    rw [lastSum,max_le_iff] at h
    intro o' e' m w' ow
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      obtain rfl := Option.some.inj ow
      exact h.1
    · exact digs_of_stage t h.2 o' e' m w' ow
local notation "εF" => (fun a : O => ε_ a)

/-! ## Letters: images of sources -/

/-- Every code is a letter: a source without a level stands for the seed. -/
def ltr (s : Src) : Src := if s.lv4.isSome = true then s else .seed

theorem ltr_ok (s : Src) : (ltr s).lv4.isSome = true := by
  unfold ltr
  split_ifs with h
  · exact h
  · rfl

def LX (s : Src) : Pat := Src.im4 epsStep (ltr s)

noncomputable def Lr (s : Src) : O := (ltr s).term.rank εF

def Lw (s : Src) : Expr := form (ltr s).term

theorem LX_block (s : Src) : Block (LX s) (Lr s) ∧ 0 < Lr s :=
  ⟨(src_base (ltr_ok s)).1,src_pos (ltr_ok s)⟩

theorem Lw_data (s : Src) : Clean εF (Lw s) ∧ (Lw s).WF εF ∧ (Lw s).val εF = Lr s :=
  form_data epsilon_jump _

theorem Lw_print (s : Src) : Printable 0 (Lw s) := form_printable (Src.legal _)

/-! ## The increment of a word as an exact sum -/

def repAdd (c : Cnf) : ℕ → Cnf
  | 0 => c
  | m+1 => cnfAdd (repAdd c m) c

theorem repAdd_spec {c : Cnf} (sc : cnfSorted εF c) : ∀ m : ℕ,
    cnfSorted εF (repAdd c m) ∧ cnfVal εF (repAdd c m) = cnfVal εF c * ((m+1 : ℕ) : O)
  | 0 => ⟨sc,by rw [Nat.zero_add,Nat.cast_one,mul_one]; rfl⟩
  | m+1 => by
    obtain ⟨a,b⟩ := repAdd_spec sc m
    obtain ⟨x,y⟩ := cnfAdd_spec epsilon_jump a sc
    exact ⟨x,by rw [repAdd,y,b,Nat.cast_succ (m+1),mul_add_one]⟩

theorem Digs.rep {Q : Expr → Prop} {c : Cnf} (a : Digs Q c) : ∀ m, Digs Q (repAdd c m)
  | 0 => a
  | m+1 => (Digs.rep a m).add a

/-- The increment of a word, computed by Codex's exact arithmetic on sums. -/
def incCnf : SegE (Option Src) → Cnf
  | .atom none => [(none,0)]
  | .atom (some i) => [(some (Lw i),0)]
  | .cat a b => cnfAdd (incCnf a) (incCnf b)
  | .rep a m => repAdd (incCnf a) m
  | .cap a => cnfMulPow (incCnf a) nOne

theorem zero_repr : (0:NONote).repr = 0 := rfl

theorem incCnf_spec : ∀ e : SegE (Option Src),
    cnfSorted εF (incCnf e) ∧ cnfVal εF (incCnf e) = e.inc (advWeights Lr)
  | .atom none => by
    refine ⟨⟨trivial,trivial⟩,?_⟩
    change (ω:O)^(0:NONote).repr + 0 = 1
    rw [zero_repr,opow_zero,add_zero]
  | .atom (some i) => by
    refine ⟨⟨⟨(Lw_data i).2.1,trivial⟩,trivial⟩,?_⟩
    change (ω:O)^((Lw i).val εF + (0:NONote).repr) + 0 = Lr i
    rw [zero_repr,add_zero,add_zero,Expr.val_eps epsilon_jump,(Lw_data i).2.2]
  | .cat a b => by
    obtain ⟨sa,va⟩ := incCnf_spec a
    obtain ⟨sb,vb⟩ := incCnf_spec b
    obtain ⟨x,y⟩ := cnfAdd_spec epsilon_jump sa sb
    exact ⟨x,by rw [incCnf,y,va,vb]; rfl⟩
  | .rep a m => by
    obtain ⟨sa,va⟩ := incCnf_spec a
    obtain ⟨x,y⟩ := repAdd_spec sa m
    exact ⟨x,by rw [incCnf,y,va]; rfl⟩
  | .cap a => by
    obtain ⟨sa,va⟩ := incCnf_spec a
    obtain ⟨x,y⟩ := cnfMulPow_spec sa nOne
    exact ⟨x,by rw [incCnf,y,va,nOne_repr,opow_one]; rfl⟩

theorem incCnf_digs {Q : Expr → Prop} (h : ∀ i, Q (Lw i)) : ∀ e, Digs Q (incCnf e)
  | .atom none => by
    intro o e m w ow
    obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    cases ow
  | .atom (some i) => by
    intro o e m w ow
    obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    obtain rfl := Option.some.inj ow
    exact h i
  | .cat a b => (incCnf_digs h a).add (incCnf_digs h b)
  | .rep a m => (incCnf_digs h a).rep m
  | .cap a => (incCnf_digs h a).mulOne

theorem inc_pos : ∀ e : SegE (Option Src), 0 < e.inc (advWeights Lr)
  | .atom none => zero_lt_one
  | .atom (some i) => (LX_block i).2
  | .cat a b => (inc_pos a).trans_le le_self_add
  | .rep a m => mul_pos (inc_pos a) (by exact_mod_cast Nat.succ_pos m : (0:O) < ((m+1 : ℕ) : O))
  | .cap a => mul_pos (inc_pos a) omega0_pos

/-- The single digit `inc e · ω`. -/
def deltaCnf (e : SegE (Option Src)) : Cnf := cnfMulPow (incCnf e) nOne

theorem delta_form (e : SegE (Option Src)) :
    ∃ o e₀, deltaCnf e = [(o,e₀ + nOne)] := by
  cases h : incCnf e with
  | nil =>
    have v := (incCnf_spec e).2
    rw [h] at v
    exact absurd (v.symm ▸ inc_pos e : (0:O) < cnfVal εF []) (lt_irrefl _)
  | cons hd t =>
    obtain ⟨o,e₀⟩ := hd
    exact ⟨o,e₀,by rw [deltaCnf,h,mulPow_one]⟩

theorem delta_spec (e : SegE (Option Src)) :
    cnfSorted εF (deltaCnf e) ∧ cnfVal εF (deltaCnf e) = e.inc (advWeights Lr) * ω := by
  obtain ⟨x,y⟩ := cnfMulPow_spec (incCnf_spec e).1 nOne
  exact ⟨x,by rw [deltaCnf,y,(incCnf_spec e).2,nOne_repr,opow_one]⟩

/-- The sum of the answer: the sum of the base plus `inc e · ω`. -/
def ansSum (s : Cnf) (e : SegE (Option Src)) : Cnf := cnfAdd s (deltaCnf e)

theorem ans_spec (ss : cnfSorted εF s) (e : SegE (Option Src)) :
    cnfSorted εF (ansSum s e) ∧
      cnfVal εF (ansSum s e) = cnfVal εF s + e.inc (advWeights Lr) * ω := by
  obtain ⟨x,y⟩ := cnfAdd_spec epsilon_jump ss (delta_spec e).1
  exact ⟨x,by rw [ansSum,y,(delta_spec e).2]⟩

theorem ans_none (ps : PrintableSum i s) (e : SegE (Option Src)) :
    ∀ e', (none,e') ∈ ansSum s e → 0 < e'.repr := by
  intro e' m
  rcases mem_add m with h|h
  · exact absurd h (no_none_of_printable s ps e')
  · obtain ⟨o,e₀,hd⟩ := delta_form e
    rw [hd] at h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    rw [NONote.repr_add,nOne_repr]
    exact lt_of_lt_of_le zero_lt_one le_add_self

/-! ## Properness of the answer -/

theorem le_section (g : Jumps T F) (a b x : O) : x ≤ sectionAfter F a b x :=
  le_add_self.trans (level_normal g.normal g.eps a b).strictMono.le_apply

/-- A digit `ω^(w + f)` with `f` positive is not an epsilon number. -/
theorem digit_lt_eps (g : Jumps T F) (w : Expr) (pos : 0 < f.repr) {E : O}
    (hE : (ω:O)^E = E) (le : (ω:O)^(w.val F + f.repr) ≤ E) :
    (ω:O)^(w.val F + f.repr) < E := by
  refine lt_of_le_of_ne le fun eq => ?_
  have h1 : (1:O) ≤ f.repr := Order.one_le_iff_pos.mpr pos
  have two : (2:O) ≤ (ω:O)^f.repr := by
    have a : (ω:O) ≤ (ω:O)^f.repr := by simpa using opow_le_opow_right omega0_pos h1
    exact (by exact_mod_cast (Ordinal.natCast_lt_omega0 2).le : (2:O) ≤ ω).trans a
  have y_lt : w.val F + f.repr < (ω:O)^(w.val F + f.repr) := by
    calc w.val F + f.repr < w.val F + w.val F :=
          (add_lt_add_iff_left _).mpr
            ((nonote_repr_lt_coreBound f).trans_le (w.val_ge_coreBound g))
      _ = w.val F * 2 := by rw [show (2:O) = 1 + 1 by norm_num,mul_add,mul_one]
      _ ≤ w.val F * (ω:O)^f.repr := mul_le_mul' le_rfl two
      _ = (ω:O)^(w.val F + f.repr) := by rw [opow_add,Expr.val_eps g]
  rw [← eq] at hE
  exact y_lt.ne' ((opow_right_inj one_lt_omega0).mp hE)

theorem proper_ans (pr : Proper εF 0 u v s) (ss : cnfSorted εF s) (e : SegE (Option Src)) :
    Proper εF 0 u v (ansSum s e) := by
  have g := epsilon_jump
  have j := support g 0
  obtain ⟨_,vs⟩ := ans_spec ss e
  have mono : headVal εF 0 u v s ≤ headVal εF 0 u v (ansSum s e) := by
    change sectionAfter (stage εF 0) (u.val εF) (v.val εF) (cnfVal εF s) ≤
      sectionAfter (stage εF 0) (u.val εF) (v.val εF) (cnfVal εF (ansSum s e))
    rw [vs]
    exact (section_normal j.normal j.eps _ _).strictMono.monotone le_self_add
  refine ⟨pr.coeff.trans_le mono,?_⟩
  have big : cnfVal εF (ansSum s e) ≤ headVal εF 0 u v (ansSum s e) :=
    le_section j (u.val εF) (v.val εF) _
  have dl : cnfVal εF (deltaCnf e) < headVal εF 0 u v (ansSum s e) := by
    have le : cnfVal εF (deltaCnf e) ≤ headVal εF 0 u v (ansSum s e) := by
      refine le_trans ?_ big
      rw [vs,(delta_spec e).2]
      exact le_add_self
    obtain ⟨o,e₀,hd⟩ := delta_form e
    rw [hd,cnfVal_cons] at le ⊢
    change (ω:O)^optExp εF o (e₀ + nOne) + 0 ≤ _ at le
    change (ω:O)^optExp εF o (e₀ + nOne) + 0 < _
    rw [add_zero] at le ⊢
    cases o with
    | none =>
      exact (small_lt_core (e₀ + nOne)).trans_le (Expr.val_ge_coreBound g _)
    | some w =>
      refine digit_lt_eps g w ?_ (Expr.val_eps g (.move 0 u v (ansSum s e))) le
      rw [NONote.repr_add,nOne_repr]
      exact lt_of_lt_of_le zero_lt_one le_add_self
  rw [vs,← (delta_spec e).2]
  exact Expr.val_add_principal g (.move 0 u v (ansSum s e)) (pr.last.trans_le mono) dl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

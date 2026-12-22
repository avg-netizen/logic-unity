import LogicUnity.CrossRepo.RoadCrossRootIncSame

/-!
# CROSS-ROOT: words with index letters over a base with the same head

The limit lane's `jump_expr_close` gives the rank of a closing row over any word in one
step, its index steps by letter blocks, and closings: `G (offset G z + inc e · ω)`. Here the
letters are images of sources, the increment is computed symbolically by Codex's exact
arithmetic on sums (`cnfAdd`, `cnfMulPow`), and the answer over a base described by a head
`move 0 u v s` is the head `move 0 u v (cnfAdd s (inc e · ω))`, compiled by `nameHead`.

* `mem_addOnto`, `Digs`: the digits of an exact sum come from its arguments.
* `incCnf`, `incCnf_spec`, `deltaCnf`, `ansSum`, `ans_spec`: the increment as a sum.
* `digit_lt_eps`, `proper_ans`: the answer is a proper head.
* `word_rank`, `word_named`: the rank law and the name; no condition on the rank of the base.
* `wCode`, `wCode_spec`: a code for words with letters.
* `wordG`, `wordG_law`, `wordG_names`: the program; the class `WordG` is a decidable
  condition on the tape.
* `wordG_mixed`, `word_letter`, `word_first`: membership.
* `allCode9`, `all_law9`, `limitLaw_of_rest9`.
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
/-! ## The rank law and the name -/

/-- **The rank over a base with the same head, for words with index letters.** -/
theorem word_rank {p q : Src} (e : SegE (Option Src)) (lp : p.lv4.isSome = true)
    (lq : q.lv4.isSome = true)
    (k : describe (epsStep 5) (stem ++ U) = some (.move 0 u v s))
    (eu : u.val εF = p.term.rank εF) (ev : v.val εF = q.term.rank εF) :
    HasRankRaw (stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U)))
      (headVal εF 0 u v (ansSum s e)) := by
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  have j := linked_level hV hW g
  obtain ⟨z,hU,eU,lU⟩ := mixed_base (U:=U) (by
    change (describe (epsStep 5) (stem ++ U)).isSome = true
    rw [k]
    rfl)
  obtain ⟨_,rz,cl,_⟩ := describe_in g k
  obtain rfl := hasRankRaw_unique hU.rank rz
  have c1 := jump_expr_close j LX_block e hU eU lU
  have hz : Expr.val εF (.move 0 u v s) =
      level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF)) (p.term.rank εF) +
          cnfVal εF s) := by
    rw [← eu,← ev]
    rfl
  have r := c1.rank
  rw [hz,offset_point j.normal,add_assoc,absorb_mul (inc_pos e),add_assoc] at r
  have tgt : headVal εF 0 u v (ansSum s e) =
      level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF)) (p.term.rank εF) +
          (cnfVal εF s + e.inc (advWeights Lr) * ω)) := by
    rw [← eu,← ev,← (ans_spec cl.2.2.2.2 e).2]
    rfl
  rw [tgt]
  exact r

/-- The root at which the answer is named. -/
def rootW (w : Expr) (e : SegE (Option Src)) : ℕ := max (lastStage w) (lastSum (deltaCnf e))

/-- **The answer is named by the compiler.** -/
theorem word_named {P : Pat} (k : describe (epsStep 5) P = some (.move 0 u v s))
    (e : SegE (Option Src)) :
    ∃ c, Hits (nameHead epsStep 0 u v (ansSum s e) (rootW (.move 0 u v s) e)) c ∧
      denotes epsStep (rootW (.move 0 u v s) e,c) (headVal εF 0 u v (ansSum s e)) ∧
      headVal εF 0 u v (ansSum s e) < height εF := by
  have g := epsilon_jump
  obtain ⟨_,_,cl,_⟩ := describe_in g k
  obtain ⟨pr,cu,cv,cs,ss⟩ := cl
  obtain ⟨_,pu,pv,ps⟩ := described_printable g k
  have a : lastStage (.move 0 u v s) ≤ rootW (.move 0 u v s) e := le_max_left _ _
  conv at a => lhs; rw [lastStage]
  simp only [max_le_iff] at a
  have dp : Digs (Printable 0) (ansSum s e) :=
    (digs_of_printable s ps).add (incCnf_digs Lw_print e).mulOne
  have dc : Digs (Clean εF) (ansSum s e) :=
    (digs_of_clean s cs).add (incCnf_digs (fun i => (Lw_data i).1) e).mulOne
  have dn : Digs (fun w => lastStage w ≤ rootW (.move 0 u v s) e) (ansSum s e) :=
    (digs_of_stage s a.2.2.2).add (digs_of_stage (deltaCnf e) (le_max_right _ _))
  obtain ⟨c,h,_,d,lt⟩ := nameHead_hits g pu cu pv cv (dp.print (ans_none ps e)) dc.clean
    (ans_spec ss e).1 (proper_ans pr ss e) a.2.1 a.2.2.1 dn.stage (Nat.zero_le _)
  exact ⟨c,h,d,lt⟩

/-! ## A code for words with letters -/

def wdec : ℕ → Option Src
  | 0 => none
  | c+1 => some (Src.ofNat c c)

def wenc : Option Src → ℕ
  | none => 0
  | some s => s.code + 1

theorem wdec_enc : ∀ o : Option Src, wdec (wenc o) = o
  | none => rfl
  | some s => by
    change some (Src.ofNat s.code s.code) = some s
    rw [Src.ofNat_code s _ le_rfl]

def wCode : SegE (Option Src) → ℕ
  | .atom o => 4 * wenc o
  | .cat x y => 4 * Nat.pair (wCode x) (wCode y) + 1
  | .rep x m => 4 * Nat.pair (wCode x) m + 2
  | .cap x => 4 * wCode x + 3

theorem wCode_spec : ∀ (e : SegE (Option Src)) (f : ℕ), wCode e ≤ f →
    SegE.ofNat wdec f (wCode e) = e
  | .atom o, f, h => by
    cases f with
    | zero =>
      rw [wCode] at h
      have z : wenc o = 0 := by omega
      rw [wCode,z,SegE.ofNat]
      have := wdec_enc o
      rw [z] at this
      rw [this]
    | succ f =>
      have m : (4 * wenc o) % 4 = 0 := by omega
      have d : (4 * wenc o) / 4 = wenc o := by omega
      rw [wCode,SegE.ofNat,m,d]
      simp only
      rw [wdec_enc]
  | .cat x y, f, h => by
    cases f with
    | zero => simp [wCode] at h
    | succ f =>
      have m : (4 * Nat.pair (wCode x) (wCode y) + 1) % 4 = 1 := by omega
      have d : (4 * Nat.pair (wCode x) (wCode y) + 1) / 4 =
          Nat.pair (wCode x) (wCode y) := by omega
      have l1 := Nat.left_le_pair (wCode x) (wCode y)
      have l2 := Nat.right_le_pair (wCode x) (wCode y)
      rw [wCode] at h
      rw [wCode,SegE.ofNat,m,d]
      simp only [Nat.unpair_pair]
      rw [wCode_spec x f (by omega),wCode_spec y f (by omega)]
  | .rep x k, f, h => by
    cases f with
    | zero => simp [wCode] at h
    | succ f =>
      have m : (4 * Nat.pair (wCode x) k + 2) % 4 = 2 := by omega
      have d : (4 * Nat.pair (wCode x) k + 2) / 4 = Nat.pair (wCode x) k := by omega
      have l1 := Nat.left_le_pair (wCode x) k
      rw [wCode] at h
      rw [wCode,SegE.ofNat,m,d]
      simp only [Nat.unpair_pair]
      rw [wCode_spec x f (by omega)]
  | .cap x, f, h => by
    cases f with
    | zero => simp [wCode] at h
    | succ f =>
      have m : (4 * wCode x + 3) % 4 = 3 := by omega
      have d : (4 * wCode x + 3) / 4 = wCode x := by omega
      rw [wCode] at h
      rw [wCode,SegE.ofNat,m,d]
      simp only
      rw [wCode_spec x f (by omega)]

/-! ## The program -/

section program

/-- One attempt: sources `p`, `q` for the step and a word `e` in the step and the index steps
by source images. -/
def tryW (P : Pat) (n : ℕ) (p q : Src) (e : SegE (Option Src)) : Option Address :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P))) then
    (describe (epsStep 5) (stem ++ baseOf P)).bind fun w =>
      (headZero w).bind fun h =>
        if cmpExpr h.1 (form p.term) = .eq ∧ cmpExpr h.2.1 (form q.term) = .eq then
          ((nameHead epsStep 0 h.1 h.2.1 (ansSum h.2.2 e) (rootW w e)).run n).map
            fun c => (rootW w e,c)
        else none
  else none

def bodyW (P : Pat) (n c : ℕ) : Option Address :=
  tryW P n (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1)
    (SegE.ofNat wdec c.unpair.2.unpair.2 c.unpair.2.unpair.2)

/-- **The program for closing rows over a word with index letters, over a base with the same
head.** -/
def wordG : LimitCode := fun P n _ => firstSome (bodyW P n) n

end program

theorem tryW_sound {p q : Src} {n : ℕ} {e : SegE (Option Src)} {P : Pat} {i : Address} {x : O}
    (tg : Target P x) (h : tryW P n p q e = some i) : denotes epsStep i x := by
  unfold tryW at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P)))
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lp,lq,eP⟩ := c
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hd,hh,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := headZero_some hh
  by_cases d : cmpExpr hd.1 (form p.term) = .eq ∧ cmpExpr hd.2.1 (form q.term) = .eq
  swap
  · rw [if_neg d] at h
    cases h
  rw [if_pos d] at h
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨eu,ev⟩ := same_vals hw d.1 d.2
  obtain ⟨c',hit,dn,_⟩ := word_named hw e
  obtain rfl := trial_value hit hc
  have rP := word_rank e lp lq hw eu ev
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact dn

theorem wordG_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {s : Answers}
    {i : Address} (h : wordG P n s = some i) : denotes epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryW_sound tg hc

/-- **The class: a decidable condition on the tape.** A closing row over a word in the
inscribed step of two sources and its index steps by source images, with closings, over a
base whose description is a head of stage zero with the position and coefficient of the
step. No rank hypothesis. -/
def WordG (P : Pat) : Prop :=
  ∃ (U : Pat) (p q : Src) (e : SegE (Option Src)) (u v : Expr) (s : Cnf),
    p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
    P = stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U)) ∧
    describe (epsStep 5) (stem ++ U) = some (.move 0 u v s) ∧
    cmpExpr u (form p.term) = .eq ∧ cmpExpr v (form q.term) = .eq

theorem wordG_solves {P : Pat} (K : WordG P) :
    ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, (wordG P n s).isSome = true := by
  obtain ⟨U,p,q,e,u,v,s,lp,lq,eP,k,cu,cv⟩ := K
  obtain ⟨c',⟨n₁,hit⟩,_⟩ := word_named k e
  have bU : baseOf P = U := by rw [eP,baseOf_close]
  let c := Nat.pair p.code (Nat.pair q.code (wCode e))
  refine ⟨max n₁ (c+1),fun n hn s' => ?_⟩
  have l1 : n₁ ≤ n := le_of_max_le_left hn
  refine firstSome_hits (c:=c) ?_ (by omega)
  unfold bodyW
  simp only [c,Nat.unpair_pair]
  rw [Src.ofNat_code p _ le_rfl,Src.ofNat_code q _ le_rfl,wCode_spec e _ le_rfl]
  unfold tryW
  rw [bU,if_pos ⟨lp,lq,eP⟩,k]
  change (if cmpExpr u (form p.term) = .eq ∧ cmpExpr v (form q.term) = .eq then
    ((nameHead epsStep 0 u v (ansSum s e) (rootW (.move 0 u v s) e)).run n).map
      fun c => (rootW (Expr.move 0 u v s) e,c) else none).isSome = true
  rw [if_pos ⟨cu,cv⟩,(nameHead epsStep 0 u v _ _).stays l1 hit]
  rfl

/-- **The program is a limit law on its class.** -/
theorem wordG_law : LimitLawOn WordG wordG :=
  ⟨fun _ _ tg _ _ _ _ _ h => wordG_safe tg h,
    fun _ _ _ _ K => by
      obtain ⟨k,h⟩ := wordG_solves K
      exact ⟨k,fun n hn s _ _ => h n hn s⟩⟩

/-- On the class the parent is a target, and the program returns a name of its rank. -/
theorem wordG_names {P : Pat} (K : WordG P) :
    ∃ x, Target P x ∧ ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, ∃ i, wordG P n s = some i ∧
      denotes epsStep i x := by
  have g := epsilon_jump
  obtain ⟨k₀,h⟩ := wordG_solves K
  obtain ⟨U,p,q,e,u,v,s,lp,lq,eP,k,cu,cv⟩ := K
  obtain ⟨eu,ev⟩ := same_vals k cu cv
  obtain ⟨_,_,_,lt⟩ := word_named k e
  have rP := word_rank e lp lq k eu ev
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  obtain ⟨z,hU,eU,lU⟩ := mixed_base (U:=U) (by
    change (describe (epsStep 5) (stem ++ U)).isSome = true
    rw [k]
    rfl)
  have vd : Valid (stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U))) :=
    (jump_expr_close (linked_level hV hW g) LX_block e hU eU lU).root.valid
  rw [← eP] at rP vd
  have tg : Target P _ := ⟨vd,rP,lt⟩
  refine ⟨_,tg,k₀,fun n hn s' => ?_⟩
  obtain ⟨i,ei⟩ := Option.isSome_iff_exists.mp (h n hn s')
  exact ⟨i,ei,wordG_safe tg ei⟩

/-! ## Membership -/

/-- **Membership.** Any word with letters; sources `p`, `q`; the base is the row part of any
legal Mixed tape whose normal form is a head of stage zero with the forms of `p` and `q`. -/
theorem wordG_mixed {p q : Src} (e : SegE (Option Src)) (lp : p.lv4.isSome = true)
    (lq : q.lv4.isSome = true) {M : Mixed} (lg : M.legal)
    (fm : form M = .move 0 (form p.term) (form q.term) s) :
    WordG (stem ++ closeAt (M.rows epsStep)
      (e.den (advAtoms (gStep p q) LX) (slot (M.rows epsStep)))) := by
  have g := epsilon_jump
  have k : describe (epsStep 5) (stem ++ M.rows epsStep) =
      some (.move 0 (form p.term) (form q.term) s) := by
    rw [← fm]
    exact describe_out g lg
  exact ⟨_,p,q,e,_,_,s,lp,lq,rfl,k,cmp_refl g (form_data g p.term).2.1,
    cmp_refl g (form_data g q.term).2.1⟩

/-- Every word with letters over the Mixed tape `move seed seed` with one child and index
word `[0]`, and over `move seed seed`, is in the class. -/
theorem word_letter (e : SegE (Option Src)) :
    WordG (stem ++ closeAt (letterSrc.rows epsStep)
      (e.den (advAtoms (gStep .seed .seed) LX) (slot (letterSrc.rows epsStep)))) :=
  wordG_mixed (s:=[(some .seed,0)]) e rfl rfl letterSrc_legal rfl

theorem word_first (e : SegE (Option Src)) :
    WordG (stem ++ closeAt (first.rows epsStep)
      (e.den (advAtoms (gStep .seed .seed) LX) (slot (first.rows epsStep)))) :=
  wordG_mixed (s:=[]) e rfl rfl first_legal rfl

/-! ## The combined program -/

def allCode9 : LimitCode := orCode allCode8 wordG

def Covered9 (P : Pat) : Prop := Covered8 P ∨ WordG P

theorem all_law9 : LimitLawOn Covered9 allCode9 := all_law8.or wordG_law

theorem limitLaw_of_rest9 {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ Covered9 P) f) :
    LimitLaw (orCode allCode9 f) := by
  refine limitLaw_iff.mpr ((all_law9.or h).mono fun P n => ?_)
  by_cases c : Covered9 P
  · exact .inl c
  · exact .inr ⟨n,c⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.incCnf_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.proper_ans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.word_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.word_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.wCode_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.wordG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.wordG_names
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.wordG_mixed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.word_letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.word_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law9
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest9

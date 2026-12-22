import LogicUnity.CrossRepo.RoadCrossRootIncSum

/-!
# CROSS-ROOT: closing rows over a Mixed base with the same head, with no window

Round 1's clauses need the rank of the base within a finite point of a chain reading base.
Here the base is any tape that Codex's `describe` parses to a head `move 0 u v s` with the
position and coefficient of the step. The rank of the closing row over a word `e` is then
the value of `move 0 u v (s ++ [ω^(ht e + 1)])`. That value is not the rank of a Mixed tape
(every digit of a Mixed index word is at least the seed), so `qiName` cannot be called on a
source; the answer is compiled by `nameHead` (module `RoadCrossRootIncSum`).

* `cnfVal_snoc`, `proper_snoc`, `chain_snoc`: sums with one more digit below the seed.
* `offset_point`, `same_rank`: the rank law, with no condition on the rank of the base.
* `snoc_named`: the compiler names the extended head. `snoc_not_mixed`: its value is the
  rank of no legal Mixed term.
* `sameG`, `sameG_law`, `sameG_names`: the program; the class `SameG` is a decidable
  condition on the tape.
* `sameG_mixed`, `same_letter`, `same_first`: membership.
* `allCode8`, `all_law8`, `limitLaw_of_rest8`.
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

variable {T : ℕ → Pat} {F : O → O} {U : Pat} {i : ℕ} {u v : Expr} {s : Cnf} {f : NONote}

/-! ## Sums with one more digit below the seed -/

theorem cnfVal_snoc (F : O → O) (f : NONote) : ∀ s : Cnf,
    cnfVal F (s ++ [(none,f)]) = cnfVal F s + (ω:O)^f.repr
  | [] => by
    change (ω:O)^f.repr + 0 = 0 + (ω:O)^f.repr
    rw [add_zero,zero_add]
  | (o,e)::t => by
    rw [List.cons_append,cnfVal_cons,cnfVal_cons,cnfVal_snoc F f t,add_assoc]

theorem lastSum_snoc (f : NONote) : ∀ s : Cnf, lastSum (s ++ [(none,f)]) = lastSum s
  | [] => rfl
  | (none,_)::t => by
    rw [List.cons_append,lastSum,lastSum,lastSum_snoc f t]
  | (some _,_)::t => by
    rw [List.cons_append,lastSum,lastSum,lastSum_snoc f t]

theorem printSum_snoc (pos : 0 < f.repr) : ∀ s : Cnf, PrintableSum i s →
    PrintSum i (s ++ [(none,f)])
  | [], _ => ⟨pos,trivial⟩
  | (none,_)::_, h => h.elim
  | (some _,_)::t, h => ⟨h.1,printSum_snoc pos t h.2⟩

theorem cleanSum_snoc (f : NONote) : ∀ s : Cnf, CleanSum F s → CleanSum F (s ++ [(none,f)])
  | [], _ => trivial
  | (none,_)::t, h => cleanSum_snoc f t h
  | (some _,_)::t, h => ⟨h.1,cleanSum_snoc f t h.2⟩

theorem allWF_snoc (f : NONote) : ∀ s : Cnf, cnfAllWF F s → cnfAllWF F (s ++ [(none,f)])
  | [], _ => trivial
  | (none,_)::t, h => allWF_snoc f t h
  | (some _,_)::t, h => ⟨h.1,allWF_snoc f t h.2⟩

theorem chain_snoc (g : Jumps T F) (f : NONote) : ∀ s : Cnf, PrintableSum i s →
    cnfChain F s → cnfChain F (s ++ [(none,f)])
  | [], _, _ => trivial
  | (none,_)::_, h, _ => h.elim
  | [(some w,e)], _, _ => by
    refine ⟨?_,trivial⟩
    change f.repr ≤ w.val F + e.repr
    exact ((nonote_repr_lt_coreBound f).le.trans (w.val_ge_coreBound g)).trans le_self_add
  | (some w,e)::(o,e')::t, h, c => ⟨c.1,chain_snoc g f ((o,e')::t) h.2 c.2⟩

/-- A proper head stays proper when a digit below the seed is appended to its sum. -/
theorem proper_snoc (g : Jumps T F) (f : NONote) (pr : Proper F i u v s) :
    Proper F i u v (s ++ [(none,f)]) := by
  have j := support g i
  have mono : headVal F i u v s ≤ headVal F i u v (s ++ [(none,f)]) := by
    change sectionAfter (stage F i) (u.val F) (v.val F) (cnfVal F s) ≤
      sectionAfter (stage F i) (u.val F) (v.val F) (cnfVal F (s ++ [(none,f)]))
    rw [cnfVal_snoc]
    exact (section_normal j.normal j.eps _ _).strictMono.monotone le_self_add
  refine ⟨pr.coeff.trans_le mono,?_⟩
  rw [cnfVal_snoc]
  exact Expr.val_add_principal g (.move i u v (s ++ [(none,f)])) (pr.last.trans_le mono)
    ((small_lt_core f).trans_le (Expr.val_ge_coreBound g _))

/-! ## The index of a point -/

theorem offset_point {G : O → O} (nG : IsNormal G) (c : O) : offset G (G c) = c + 1 := by
  have e := offset_next nG (G c)
  rw [next_at nG] at e
  exact nG.strictMono.injective e

/-- The digit `ω^(h+1)`. -/
def wDigit (h : ℕ) : NONote := NONote.ofNat (h+1)

theorem wDigit_repr (h : ℕ) : (wDigit h).repr = ((h+1 : ℕ) : O) := ONote.repr_ofNat (h+1)

theorem wDigit_pow (h : ℕ) : (ω:O)^(wDigit h).repr = (ω:O)^(h+1) := by
  rw [wDigit_repr,Ordinal.opow_natCast]

theorem wDigit_pos (h : ℕ) : 0 < (wDigit h).repr := by
  rw [wDigit_repr]
  exact_mod_cast Nat.succ_pos h

/-! ## The rank law over a Mixed base with the same head -/

/-- **The rank over a base with the same head.** If the base is described by a head
`move 0 u v s` whose position and coefficient have the ranks of the sources `p`, `q`, the
closing row over any word in the inscribed step of `p`, `q` has the value of the head
`move 0 u v (s ++ [ω^(ht e + 1)])`. No condition on the rank of the base. -/
theorem same_rank {p q : Src} (e : SegE Unit) (lp : p.lv4.isSome = true)
    (lq : q.lv4.isSome = true)
    (k : describe (epsStep 5) (stem ++ U) = some (.move 0 u v s))
    (eu : u.val (fun a => ε_ a) = p.term.rank (fun a => ε_ a))
    (ev : v.val (fun a => ε_ a) = q.term.rank (fun a => ε_ a)) :
    HasRankRaw (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U)))
      (headVal (fun a => ε_ a) 0 u v (s ++ [(none,wDigit e.ht)])) := by
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  have j := linked_level hV hW g
  obtain ⟨z,hU,eU,lU⟩ := mixed_base (U:=U) (by
    change (describe (epsStep 5) (stem ++ U)).isSome = true
    rw [k]
    rfl)
  obtain ⟨_,rz,_,_⟩ := describe_in g k
  obtain rfl := hasRankRaw_unique hU.rank rz
  obtain ⟨c1,_⟩ := expr_twin j e hU eU lU
  have hz : Expr.val (fun a => ε_ a) (.move 0 u v s) =
      level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a) (q.term.rank (fun a => ε_ a))
        (offset (level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a)
          (q.term.rank (fun a => ε_ a))) (p.term.rank (fun a => ε_ a)) +
          cnfVal (fun a => ε_ a) s) := by
    rw [← eu,← ev]
    rfl
  have r := c1.rank
  rw [hz,offset_point j.normal,add_assoc,one_add_wpow,add_assoc] at r
  have tgt : headVal (fun a => ε_ a) 0 u v (s ++ [(none,wDigit e.ht)]) =
      level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a) (q.term.rank (fun a => ε_ a))
        (offset (level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a)
          (q.term.rank (fun a => ε_ a))) (p.term.rank (fun a => ε_ a)) +
          (cnfVal (fun a => ε_ a) s + (ω:O)^(e.ht+1))) := by
    rw [← eu,← ev,← wDigit_pow,← cnfVal_snoc]
    rfl
  rw [tgt]
  exact r
/-! ## The name, from Codex's compiler -/

theorem cmp_eq_val (g : Jumps T F) {u w : Expr} (hu : u.WF F) (hw : w.WF F)
    (c : cmpExpr u w = .eq) : u.val F = w.val F := by
  have x := cmpExpr_spec g hu hw
  rw [c] at x
  exact x

theorem cmp_refl (g : Jumps T F) {u : Expr} (hu : u.WF F) : cmpExpr u u = .eq := by
  have x := cmpExpr_spec g hu hu
  cases c : cmpExpr u u with
  | eq => rfl
  | lt =>
    rw [c] at x
    exact absurd x (lt_irrefl _)
  | gt =>
    rw [c] at x
    exact absurd x (lt_irrefl _)

/-- **The head with one more digit below the seed is named.** If a tape is described by
`move 0 u v s`, the compiler names the value of `move 0 u v (s ++ [ω^f])` at the root given
by the stages of the description. -/
theorem snoc_named (g : Jumps T F) {P : Pat} (k : describe (T 5) P = some (.move 0 u v s))
    (pos : 0 < f.repr) :
    ∃ c, Hits (nameHead T 0 u v (s ++ [(none,f)]) (lastStage (.move 0 u v s))) c ∧
      accepts T (lastStage (.move 0 u v s),c) = true ∧
      denotes T (lastStage (.move 0 u v s),c) (headVal F 0 u v (s ++ [(none,f)])) ∧
      headVal F 0 u v (s ++ [(none,f)]) < height F := by
  obtain ⟨_,_,cl,_⟩ := describe_in g k
  obtain ⟨pr,cu,cv,cs,ss⟩ := cl
  obtain ⟨_,pu,pv,ps⟩ := described_printable g k
  have a : lastStage (.move 0 u v s) ≤ lastStage (.move 0 u v s) := le_rfl
  conv at a => lhs; rw [lastStage]
  simp only [max_le_iff] at a
  exact nameHead_hits g pu cu pv cv (printSum_snoc pos s ps) (cleanSum_snoc f s cs)
    ⟨allWF_snoc f s ss.1,chain_snoc g f s ps ss.2⟩ (proper_snoc g f pr) a.2.1 a.2.2.1
    (by rw [lastSum_snoc]; exact a.2.2.2) a.1

theorem not_printable_snoc (f : NONote) : ∀ s : Cnf, ¬ PrintableSum i (s ++ [(none,f)])
  | [], h => h
  | (none,_)::_, h => h
  | (some _,_)::t, h => not_printable_snoc f t h.2

/-- **The answer is not the rank of a Mixed tape.** So the clause cannot be "write a Mixed
source and call `qiName`": the value of the extended head is the rank of no legal Mixed
term. The description of the base is enough, but the answer has to be compiled as an
expression with a digit below the seed. -/
theorem snoc_not_mixed (g : Jumps T F) {P : Pat}
    (k : describe (T 5) P = some (.move 0 u v s)) (f : NONote) (M : Mixed) (lg : M.legal) :
    M.rank F ≠ headVal F 0 u v (s ++ [(none,f)]) := by
  intro eq
  obtain ⟨_,_,cl,_⟩ := describe_in g k
  obtain ⟨pr,cu,cv,cs,ss⟩ := cl
  obtain ⟨_,_,_,ps⟩ := described_printable g k
  have cl' : Clean F (.move 0 u v (s ++ [(none,f)])) :=
    ⟨proper_snoc g f pr,cu,cv,cleanSum_snoc f s cs,allWF_snoc f s ss.1,chain_snoc g f s ps ss.2⟩
  obtain ⟨cm,_,vm⟩ := form_data g M
  have same := unique g cm cl' (vm.trans eq)
  have pm : Printable 0 (form M) := form_printable lg
  rw [same] at pm
  exact not_printable_snoc f s pm.2.2.2

/-! ## The program -/

/-- The position, coefficient and sum of a head of stage zero. -/
def headZero : Expr → Option (Expr × Expr × Cnf)
  | .move 0 u v s => some (u,v,s)
  | _ => none

theorem headZero_some {w : Expr} {h : Expr × Expr × Cnf} (e : headZero w = some h) :
    w = .move 0 h.1 h.2.1 h.2.2 := by
  cases w with
  | seed => cases e
  | move i u v s =>
    cases i with
    | zero =>
      obtain rfl : (u,v,s) = h := Option.some.inj e
      rfl
    | succ i => cases e

section program

/-- One attempt: sources `p`, `q` and a word `e`. The base is parsed by Codex's `describe`;
if its description is a head of stage zero whose position and coefficient have the values of
the sources, the answer is the name of the head with the digit `ω^(ht e + 1)` appended. -/
def tryS (P : Pat) (n : ℕ) (p q : Src) (e : SegE Unit) : Option Address :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) then
    (describe (epsStep 5) (stem ++ baseOf P)).bind fun w =>
      (headZero w).bind fun h =>
        if cmpExpr h.1 (form p.term) = .eq ∧ cmpExpr h.2.1 (form q.term) = .eq then
          ((nameHead epsStep 0 h.1 h.2.1 (h.2.2 ++ [(none,wDigit e.ht)]) (lastStage w)).run n).map
            fun c => (lastStage w,c)
        else none
  else none

def bodyS (P : Pat) (n c : ℕ) : Option Address :=
  tryS P n (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1)
    (SegE.ofNat (fun _ => ()) c.unpair.2.unpair.2 c.unpair.2.unpair.2)

/-- **The program for closing rows over a base with the same head.** No comparison of names
and no chain twin: the answer is compiled from the description of the base. -/
def sameG : LimitCode := fun P n _ => firstSome (bodyS P n) n

end program

/-- The values of the description's position and coefficient. -/
theorem same_vals {p q : Src} {P : Pat}
    (k : describe (epsStep 5) P = some (.move 0 u v s))
    (cu : cmpExpr u (form p.term) = .eq) (cv : cmpExpr v (form q.term) = .eq) :
    u.val (fun a => ε_ a) = p.term.rank (fun a => ε_ a) ∧
      v.val (fun a => ε_ a) = q.term.rank (fun a => ε_ a) := by
  have g := epsilon_jump
  obtain ⟨_,_,_,wf⟩ := describe_in g k
  obtain ⟨wu,wv,_,_⟩ := wf
  obtain ⟨_,wp,ep⟩ := form_data g p.term
  obtain ⟨_,wq,eq⟩ := form_data g q.term
  exact ⟨(cmp_eq_val g wu wp cu).trans ep,(cmp_eq_val g wv wq cv).trans eq⟩

theorem tryS_sound {p q : Src} {n : ℕ} {e : SegE Unit} {P : Pat} {i : Address} {x : O}
    (tg : Target P x) (h : tryS P n p q e = some i) : denotes epsStep i x := by
  have g := epsilon_jump
  unfold tryS at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))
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
  obtain ⟨c',hit,_,dn,_⟩ := snoc_named g hw (wDigit_pos e.ht)
  obtain rfl := trial_value hit hc
  have rP := same_rank e lp lq hw eu ev
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact dn

theorem sameG_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {s : Answers}
    {i : Address} (h : sameG P n s = some i) : denotes epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryS_sound tg hc

/-- **The class: a decidable condition on the tape, with no rank hypothesis.** A closing row
over a word in the inscribed step of two sources, over a base whose description is a head of
stage zero with the position and the coefficient of the step. -/
def SameG (P : Pat) : Prop :=
  ∃ (U : Pat) (p q : Src) (e : SegE Unit) (u v : Expr) (s : Cnf),
    p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
    P = stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U)) ∧
    describe (epsStep 5) (stem ++ U) = some (.move 0 u v s) ∧
    cmpExpr u (form p.term) = .eq ∧ cmpExpr v (form q.term) = .eq

theorem sameG_solves {P : Pat} (K : SameG P) :
    ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, (sameG P n s).isSome = true := by
  obtain ⟨U,p,q,e,u,v,s,lp,lq,eP,k,cu,cv⟩ := K
  have g := epsilon_jump
  obtain ⟨c',⟨n₁,hit⟩,_⟩ := snoc_named g k (wDigit_pos e.ht)
  have bU : baseOf P = U := by rw [eP,baseOf_close]
  let c := Nat.pair p.code (Nat.pair q.code (segCode e))
  refine ⟨max n₁ (c+1),fun n hn s' => ?_⟩
  have l1 : n₁ ≤ n := le_of_max_le_left hn
  refine firstSome_hits (c:=c) ?_ (by omega)
  unfold bodyS
  simp only [c,Nat.unpair_pair]
  rw [Src.ofNat_code p _ le_rfl,Src.ofNat_code q _ le_rfl,segCode_spec e _ le_rfl]
  unfold tryS
  rw [bU,if_pos ⟨lp,lq,eP⟩,k]
  change (if cmpExpr u (form p.term) = .eq ∧ cmpExpr v (form q.term) = .eq then
    ((nameHead epsStep 0 u v (s ++ [(none,wDigit e.ht)]) (lastStage (.move 0 u v s))).run n).map
      fun c => (lastStage (Expr.move 0 u v s),c) else none).isSome = true
  rw [if_pos ⟨cu,cv⟩,(nameHead epsStep 0 u v _ _).stays l1 hit]
  rfl

/-- **The program is a limit law on its class.** -/
theorem sameG_law : LimitLawOn SameG sameG :=
  ⟨fun _ _ tg _ _ _ _ _ h => sameG_safe tg h,
    fun _ _ _ _ K => by
      obtain ⟨k,h⟩ := sameG_solves K
      exact ⟨k,fun n hn s _ _ => h n hn s⟩⟩

/-- On the class the parent is a target, and the program returns a name of its rank. -/
theorem sameG_names {P : Pat} (K : SameG P) :
    ∃ x, Target P x ∧ ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, ∃ i, sameG P n s = some i ∧
      denotes epsStep i x := by
  have g := epsilon_jump
  obtain ⟨k₀,h⟩ := sameG_solves K
  obtain ⟨U,p,q,e,u,v,s,lp,lq,eP,k,cu,cv⟩ := K
  obtain ⟨eu,ev⟩ := same_vals k cu cv
  obtain ⟨_,_,_,_,lt⟩ := snoc_named g k (wDigit_pos e.ht)
  have rP := same_rank e lp lq k eu ev
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  obtain ⟨z,hU,eU,lU⟩ := mixed_base (U:=U) (by
    change (describe (epsStep 5) (stem ++ U)).isSome = true
    rw [k]
    rfl)
  have vd : Valid (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) :=
    (expr_twin (linked_level hV hW g) e hU eU lU).1.root.valid
  rw [← eP] at rP vd
  have tg : Target P _ := ⟨vd,rP,lt⟩
  refine ⟨_,tg,k₀,fun n hn s' => ?_⟩
  obtain ⟨i,ei⟩ := Option.isSome_iff_exists.mp (h n hn s')
  exact ⟨i,ei,sameG_safe tg ei⟩

/-! ## Membership -/

/-- **Membership.** Any word; sources `p`, `q`; the base is the row part of any legal Mixed
tape whose normal form is a head of stage zero with the forms of `p` and `q`. -/
theorem sameG_mixed {p q : Src} (e : SegE Unit) (lp : p.lv4.isSome = true)
    (lq : q.lv4.isSome = true) {M : Mixed} (lg : M.legal)
    (fm : form M = .move 0 (form p.term) (form q.term) s) :
    SameG (stem ++ closeAt (M.rows epsStep)
      (e.den (fun _ => gStep p q) (slot (M.rows epsStep)))) := by
  have g := epsilon_jump
  have k : describe (epsStep 5) (stem ++ M.rows epsStep) =
      some (.move 0 (form p.term) (form q.term) s) := by
    rw [← fm]
    exact describe_out g lg
  exact ⟨_,p,q,e,_,_,s,lp,lq,rfl,k,cmp_refl g (form_data g p.term).2.1,
    cmp_refl g (form_data g q.term).2.1⟩

/-- **A base far outside every finite window.** Over the Mixed tape
`move seed seed` with one child `seed` and index word `[0]` (rank the `C`-th point of
`level C ε C` after `C`), the closing row over every word in the first inscribed step is in
the class. -/
theorem same_letter (e : SegE Unit) :
    SameG (stem ++ closeAt (letterSrc.rows epsStep)
      (e.den (fun _ => gStep .seed .seed) (slot (letterSrc.rows epsStep)))) :=
  sameG_mixed (s:=[(some .seed,0)]) e rfl rfl letterSrc_legal rfl

/-- The base of the tape `transFirst` misses, by this route. -/
theorem same_first (e : SegE Unit) :
    SameG (stem ++ closeAt (first.rows epsStep)
      (e.den (fun _ => gStep .seed .seed) (slot (first.rows epsStep)))) :=
  sameG_mixed (s:=[]) e rfl rfl first_legal rfl

/-! ## The combined program -/

def allCode8 : LimitCode := orCode allCode7 sameG

def Covered8 (P : Pat) : Prop := Covered7 P ∨ SameG P

theorem all_law8 : LimitLawOn Covered8 allCode8 := all_law7.or sameG_law

theorem limitLaw_of_rest8 {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ Covered8 P) f) :
    LimitLaw (orCode allCode8 f) := by
  refine limitLaw_iff.mpr ((all_law8.or h).mono fun P n => ?_)
  by_cases c : Covered8 P
  · exact .inl c
  · exact .inr ⟨n,c⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.proper_snoc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.same_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.snoc_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.snoc_not_mixed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.sameG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.sameG_names
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.sameG_mixed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.same_letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.same_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law8
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest8

import LogicUnity.CrossRepo.RoadCrossRootSameLaw
/-!
# CROSS-ROOT: one recursive class of tapes, mixed words at every depth

`Tr`: trees over the leaves. A row puts a word over a tree. `Sp`: a step, the ε-step or an
inscribed step whose position and coefficient are trees. `Wd`: words over any steps, with letters
that are trees; a closing is marked with the largest step of its word. A row `big` also names a
part or letter `X` of its word that is at least the base; its rank is computed over `X`, because
one pass of the word goes above `X` (`Moves.row`). `Tr.desc` computes a description. `Tr.reads`: every described tree is a block of exactly the described rank.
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
variable {U V X : Pat} {D E : Desc} {i n : ℕ} {o : Op} {c d : Cnf} {u v w : Expr} {G : O → O}
variable {z r p α β : O} {L : ℕ → Pat} {k k' : Key}

/-- A step on the way to a cut: into the first or second word, or under a closing row; last `s`: the
cut of an earlier marked word. -/
inductive Dir
  | l | r | c | s
  deriving DecidableEq

mutual
inductive Tr
  | leaf (U : Pat) (n : ℕ)
  | src (p : Src)
  | stub (U : Tr)
  | row (o : Op) (U : Tr) (s : Sp) (w : Wd)
  | big (o : Op) (U X : Tr) (s : Sp) (w : Wd)
inductive Sp
  | eps
  | ins (i : ℕ) (p q : Tr)
inductive Wd
  | one (s : Sp)
  | put (s : Sp) (X : Tr)
  | sm (s : Sp) (X : Pat) (n : ℕ)
  | cat (a b : Wd)
  | cap (s : Sp) (a : Wd)
  | inn (s : Sp) (a : Wd)
  | ptr (s : Sp) (a b : Wd)
  | ovr (s : Sp) (a : Wd) (X : Pat) (n : ℕ)
  | nst (s : Sp) (a b c : Wd)
  | hi (s : Sp) (w : Wd) (N : ℕ)
  | mk (s : Sp) (w : Wd) (p : List Dir) (v : ℕ)
end

/-- The number of new starts closed on the way to a cut; with `o`, the start of the word is not new. -/
def Wd.dep : Wd → List Dir → Bool → Option ℕ
  | .cat _ _, [], _ => some 0
  | .cat a _, .l::p, o => a.dep p o
  | .cat _ b, .r::p, _ => b.dep p false
  | .cap _ a, .c::p, o => (a.dep p true).map fun d => if o = true then d else d+1
  | _, _, _ => none
/-- The number of starts, less one, that enclose a cut inside a closed word. -/
def Wd.depT : Wd → List Dir → Option ℕ
  | .cat a _, .l::p => a.depT p
  | .cap _ a, .c::p => a.dep p true
  | _, _ => none

/-- For a cut inside a closed word: the number of enclosing starts, less one, and the number of rows
to the cut that the word already has. -/
def Wd.dS : Wd → List Dir → Option (ℕ × ℕ)
  | .cat a _, .l::p => a.dS p
  | .cap _ a, .c::p => match a.dep p true with
    | some m => some (m,0)
    | none => a.dS p
  | .mk _ w p v, [.s] => (w.dS p).map fun t => (t.1,t.2+v+1)
  | _, _ => none

/-- The number of pieces after the first, along the right side. -/
def Wd.wide : Wd → ℕ
  | .cat _ b => b.wide+1
  | _ => 0

/-- `ω^ω`, the exponent of a pointer into a nested closed row. -/
def towNote : NONote := ⟨.oadd (.oadd 1 1 0) 1 0,.oadd inferInstance 1 ONote.NFBelow.zero⟩

theorem towNote_repr : towNote.repr = (ω:O)^(ω:O) := by
  change ONote.repr (.oadd (.oadd 1 1 0) 1 0) = _
  simp [ONote.repr]

theorem tow_block : Block [nodeRow 3 4,nodeRow 4 5,nodeRow 5 6] ((ω:O)^((ω:O)^(ω:O))) := by
  have h : smallG 3 [nodeRow 3 4,nodeRow 4 5,nodeRow 5 6] = some towNote := by decide +kernel
  rw [← towNote_repr]
  exact smallG_sound h

mutual
def Tr.rows : Tr → Pat
  | .leaf U _ => U
  | .src p => Src.im4 epsStep p
  | .stub U => innRows U.rows
  | .row o U _ w => opRows o U.rows (w.den (slot U.rows))
  | .big o U _ _ w => opRows o U.rows (w.den (slot U.rows))
def Sp.step : Sp → ℕ → Pat
  | .eps => epsStep
  | .ins i p q => stp i p.rows q.rows
def Wd.den : Wd → ℕ → Pat
  | .one s => s.step
  | .put s X => Product.placed s.step X.rows
  | .sm s X _ => Product.placed s.step X
  | .cat a b => two a.den b.den
  | .cap _ a => capStep a.den
  | .inn _ a => innStep a.den
  | .ptr _ a b => ptrStep a.den b.den
  | .ovr _ a X _ => Product.placed a.den X
  | .nst _ a b c => nestS a.den b.den c.den
  | .hi _ w N => if N+2 ≤ w.wide then highS w.parts (w.tl (N+1)) N else w.den
  | .mk _ w p v => if (w.dS p).isSome = true then
      fun j => w.den j ++ rowsTo (w.mkpos p j) (j+(w.den j).length) (v+1) else w.den
/-- The slot of the cut. -/
def Wd.mkpos : Wd → List Dir → ℕ → ℕ
  | .cat a _, [], j => j+(a.den j).length
  | .cat a _, .l::p, j => a.mkpos p j
  | .cat a b, .r::p, j => b.mkpos p (j+(a.den j).length)
  | .cap _ a, .c::p, j => a.mkpos p j
  | .mk _ w p _, .s::_, j => w.mkpos p j
  | _, _, j => j
/-- The pieces of a word along the right side. -/
def Wd.parts : Wd → ℕ → ℕ → Pat
  | .cat a _, 0 => a.den
  | .cat _ b, j+1 => b.parts j
  | _, _ => fun _ => []
/-- What stands after the piece `m`. -/
def Wd.tl : Wd → ℕ → ℕ → Pat
  | .cat _ b, 0 => b.den
  | .cat _ b, m+1 => b.tl m
  | _, _ => fun _ => []
end

theorem Wd.spine_den : ∀ (m : ℕ) (e : Wd), m+1 ≤ e.wide → Calc.two (wdsS e.parts m) (e.tl m) = e.den
  | 0, .cat a b, _ => by rw [wdsS,Wd.parts,Wd.tl,Wd.den]
  | m+1, .cat a b, h => by
    have q := Wd.spine_den m b (Nat.succ_le_succ_iff.mp h)
    have e : (fun j => (Wd.cat a b).parts (j+1)) = b.parts := by funext j; rw [Wd.parts]
    rw [wdsS_cons,e,Wd.parts,Wd.tl,two_assoc,q,Wd.den]
  | _, .one _, h => absurd h (by simp [Wd.wide])
  | _, .put _ _, h => absurd h (by simp [Wd.wide])
  | _, .sm _ _ _, h => absurd h (by simp [Wd.wide])
  | _, .cap _ _, h => absurd h (by simp [Wd.wide])
  | _, .inn _ _, h => absurd h (by simp [Wd.wide])
  | _, .ptr _ _ _, h => absurd h (by simp [Wd.wide])
  | _, .ovr _ _ _ _, h => absurd h (by simp [Wd.wide])
  | _, .nst _ _ _ _, h => absurd h (by simp [Wd.wide])
  | _, .hi _ _ _, h => absurd h (by simp [Wd.wide])
  | _, .mk _ _ _ _, h => absurd h (by simp [Wd.wide])

theorem Wd.mk_den {s : Sp} {w : Wd} {p : List Dir} {v : ℕ} {m : ℕ × ℕ} (h : w.dS p = some m) (j : ℕ) :
    (Wd.mk s w p v).den j = w.den j ++ rowsTo (w.mkpos p j) (j+(w.den j).length) (v+1) := by
  rw [Wd.den,if_pos (by rw [h]; rfl)]

theorem Wd.mk_ext (s : Sp) (w : Wd) (p : List Dir) (v j : ℕ) : ∃ Z, (Wd.mk s w p v).den j = w.den j ++ Z := by
  by_cases h : (w.dS p).isSome = true
  · obtain ⟨m,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,Wd.mk_den h j⟩
  · exact ⟨[],by rw [Wd.den,if_neg h,List.append_nil]⟩

theorem Wd.dS_dep : ∀ (e : Wd) (p : List Dir) {t : ℕ × ℕ} {m : ℕ}, e.dS p = some t →
    e.dep p true = some m → t = (m,0)
  | .cat a b, .l::p, t, m, h, h' => by
    rw [Wd.dS] at h; rw [Wd.dep] at h'; exact a.dS_dep p h h'
  | .cap s a, .c::p, t, m, h, h' => by
    rw [Wd.dep] at h'
    obtain ⟨d,hd,e⟩ := Option.map_eq_some_iff.mp h'
    rw [if_pos rfl] at e
    subst e
    rw [Wd.dS,hd] at h
    exact (Option.some.inj h).symm
  | .mk _ _ _ _, _, _, _, _, h' => by simp [Wd.dep] at h'
  | .cat _ _, [], _, _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, .r::_, _, _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, .c::_, _, _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, .s::_, _, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, [], _, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, .l::_, _, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, .r::_, _, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, .s::_, _, _, h, _ => by simp [Wd.dS] at h
  | .one _, _, _, _, h, _ => by simp [Wd.dS] at h
  | .put _ _, _, _, _, h, _ => by simp [Wd.dS] at h
  | .sm _ _ _, _, _, _, h, _ => by simp [Wd.dS] at h
  | .inn _ _, _, _, _, h, _ => by simp [Wd.dS] at h
  | .ptr _ _ _, _, _, _, h, _ => by simp [Wd.dS] at h
  | .ovr _ _ _ _, _, _, _, h, _ => by simp [Wd.dS] at h
  | .nst _ _ _ _, _, _, _, h, _ => by simp [Wd.dS] at h
  | .hi _ _ _, _, _, _, h, _ => by simp [Wd.dS] at h

/-- Under a closing row the cut is new to the class or has rows already. -/
theorem Wd.dS_cap {s : Sp} {a : Wd} {p : List Dir} {t : ℕ × ℕ} : (Wd.cap s a).dS (.c::p) = some t ↔
    (a.dep p true = some t.1 ∧ t.2 = 0) ∨ a.dS p = some t := by
  rw [Wd.dS]
  cases h : a.dep p true with
  | none => simp
  | some m =>
    constructor
    · intro q; obtain rfl := Option.some.inj q; exact .inl ⟨rfl,rfl⟩
    · rintro (⟨q,z⟩|q)
      · obtain rfl := Option.some.inj q; rw [← z]
      · rw [a.dS_dep p q h]

/-- `dep` with the start of the word old, new or not enclosed (`none`). -/
def Wd.dG (e : Wd) (p : List Dir) : Option Bool → Option ℕ
  | none => e.depT p
  | some o => e.dep p o

/-- The depth left under a closing row. -/
def cdn : Option Bool → ℕ → Option ℕ
  | some false, 0 => none
  | some false, d+1 => some d
  | _, d => some d

theorem Wd.dG_l (a b : Wd) (p : List Dir) (o : Option Bool) : (Wd.cat a b).dG (.l::p) o = a.dG p o := by
  cases o <;> simp only [Wd.dG,Wd.dep,Wd.depT]
theorem Wd.dG_r (a b : Wd) (p : List Dir) (o : Bool) :
    (Wd.cat a b).dG (.r::p) (some o) = b.dG p (some false) := by simp only [Wd.dG,Wd.dep]
theorem Wd.dG_c (s : Sp) (a : Wd) (p : List Dir) (o : Option Bool) {d : ℕ} :
    (Wd.cap s a).dG (.c::p) o = some d ↔ ∃ d', cdn o d = some d' ∧ a.dG p (some true) = some d' := by
  rcases o with _|_|_
  · simp [Wd.dG,Wd.depT,cdn]
  · simp only [Wd.dG,Wd.dep]
    constructor
    · intro h
      obtain ⟨d',h',e⟩ := Option.map_eq_some_iff.mp h
      rw [if_neg Bool.false_ne_true] at e
      subst e
      exact ⟨d',rfl,h'⟩
    · rintro ⟨d',e,h⟩
      cases d with
      | zero => cases e
      | succ d => obtain rfl := Option.some.inj e; rw [h]; rfl
  · simp [Wd.dG,Wd.dep,cdn]

def wr0 : Option Mw → ℕ → Pat
  | none, _ => []
  | some c, j => c.1.1 j

/-- A word before an optional word. -/
def consW (a : Mw) : Option Mw → Mw
  | none => a
  | some c => ⟨(Calc.two a.1.1 c.1.1,c.1.2 ∘ a.1.2),a.2.two c.2⟩

theorem wr0_cons (a : Mw) (W : Option Mw) (j : ℕ) : wr0 (some (consW a W)) j =
    a.1.1 j ++ wr0 W (j+(a.1.1 j).length) := by
  cases W with
  | none => exact (List.append_nil _).symm
  | some c => rfl

theorem consW_ge (a : Mw) (W : Option Mw) (r : O) : a.1.2 r ≤ (consW a W).1.2 r ∧
    ∀ c, W = some c → c.1.2 r ≤ (consW a W).1.2 r := by
  cases W with
  | none => exact ⟨le_rfl,fun _ q => by cases q⟩
  | some c => exact ⟨c.2.le _,fun d q => by obtain rfl := Option.some.inj q; exact c.2.mono (a.2.le r)⟩

theorem inL_cons {A : Mw} {Is : List Itm} {L : ℕ → Lvl} {b c : Mw} {d : ℕ}
    (m : some A = some c ∨ InL d L b c ∨ some c ∈ Is) : InL (d+1) (consL (A,Is ++ [none]) L) b c := by
  rcases m with m|m|m
  · exact .inr ⟨0,Nat.succ_pos _,.inl (Option.some.inj m).symm⟩
  · rcases m with m|⟨i,l,m⟩
    · exact .inl m
    · exact .inr ⟨i+1,Nat.succ_lt_succ l,m⟩
  · exact .inr ⟨0,Nat.succ_pos _,.inr (List.mem_append_left _ m)⟩

theorem lvl_cap {s : Sp} {a : Wd} {A : Mw} {Is : List Itm} {L : ℕ → Lvl} {b : ℕ → Pat} {d j s0 : ℕ}
    (q : a.den j = wr0 (some A) j ++ fr d L b (j+(wr0 (some A) j).length) ++
      itR Is j (j+(wr0 (some A) j).length+(fr d L b (j+(wr0 (some A) j).length)).length)) :
    (Wd.cap s a).den j = wr0 none j ++ fr (d+1) (consL (A,Is ++ [none]) L) b (j+(wr0 none j).length) ++
      itR [] s0 (j+(wr0 none j).length+
        (fr (d+1) (consL (A,Is ++ [none]) L) b (j+(wr0 none j).length)).length) := by
  rw [Wd.den,capStep,q]
  simp only [wr0,fr,consL,itR_append,itR,List.length_append,List.append_assoc,Nat.add_assoc,List.append_nil,
    List.nil_append,List.length_nil,Nat.add_zero]

/-- The rows of a deep pointer over its word. -/
theorem Wd.hi_den {s : Sp} {w : Wd} {N : ℕ} (h : N+2 ≤ w.wide) (j : ℕ) : (Wd.hi s w N).den j =
    w.den j ++ zr (flA w.parts (N+1) j).reverse (j+(w.den j).length) ++
      [nodeRow (stA w.parts (N+2) j) (j+(w.den j).length+(N+2))] := by
  rw [Wd.den,if_pos h,high_flat,Wd.spine_den (N+1) w h]

theorem Wd.hi_ext (s : Sp) (w : Wd) (N j : ℕ) : ∃ Z, (Wd.hi s w N).den j = w.den j ++ Z := by
  by_cases h : N+2 ≤ w.wide
  · exact ⟨_,by rw [Wd.hi_den h,List.append_assoc]⟩
  · exact ⟨[],by rw [Wd.den,if_neg h,List.append_nil]⟩


/-- `X` is the position or the coefficient of the step. -/
def Sp.has (X : Pat) : Sp → Bool
  | .eps => false
  | .ins _ p q => decide (p.rows = X) || decide (q.rows = X)

/-- `X` is a part or a letter of the word. -/
def Wd.has (X : Pat) : Wd → Bool
  | .one s => s.has X
  | .put s Y => s.has X || decide (Y.rows = X)
  | .sm s _ _ => s.has X
  | .cat a b => a.has X || b.has X
  | .cap _ a => a.has X
  | .inn _ a => a.has X
  | .ptr _ a b => a.has X || b.has X
  | .ovr _ a _ _ => a.has X
  | .nst _ a b c => (a.has X || b.has X) || c.has X
  | .hi _ w _ => w.has X
  | .mk _ w _ _ => w.has X

/-- The word is one closed row, with or without an interior pointer. -/
def Wd.shut : Wd → Bool
  | .cap _ _ => true
  | .inn _ _ => true
  | .ptr _ _ _ => true
  | .ovr _ _ _ _ => true
  | .nst _ _ _ _ => true
  | .hi _ _ _ => true
  | .mk _ _ _ _ => true
  | _ => false

/-- The key of a step; `none` is the ε-step. -/
abbrev SKey := Option Key

noncomputable def fnS : SKey → O → O
  | none => εF
  | some k => fn k

def KGoodS : SKey → Prop
  | none => True
  | some k => KGood k

/-- What a sum in the step `k'` becomes in the step `k`. -/
def absorbS (D : Desc) : SKey → SKey → Cnf → Option Cnf
  | none, none, c => some c
  | none, some _, _ => none
  | some k, none, c => if lowLead D k.2.1 k.2.2 c = true then some [] else none
  | some k, some k', c => absorb D k k' c

def sameS : SKey → SKey → Bool
  | none, none => true
  | some k, some k' => sameK k k'
  | _, _ => false

/-- The description of a row over a word with sum `c` in the step `k`. -/
def finS (o : Op) (k : SKey) (D : Desc) (c : Cnf) : Option Desc :=
  if c.isEmpty = true then none else match k with
    | none => (opAmt o c).map D.add
    | some k => finish o k.1 k.2.1 k.2.2 D c

mutual
def Tr.desc : Tr → Option Desc
  | .leaf U n => leafG n U
  | .src p => if p.lv4.isSome = true then some (pureD (form p.term)) else none
  | .stub U => U.desc.map fun D => D.add [(none,omegaNote)]
  | .row o U s w => U.desc.bind fun D => s.key.bind fun k => (w.inc D k).bind fun c =>
      if o = .opn ∧ w.fin k = false then none else finS o k D c
  | .big o U X s w => U.desc.bind fun D => (X.desc.bind asExpr).bind fun x => s.key.bind fun k =>
      (w.inc (pureD x) k).bind fun c => if (o ≠ .opn ∨ w.shut = true ∧ w.fin k = true) ∧
        w.has X.rows = true ∧
        (cmpG D (pureD x) != .gt) = true then finS o k (pureD x) c else none
def Sp.key : Sp → Option SKey
  | .eps => some none
  | .ins i p q => (p.desc.bind asExpr).bind fun u => (q.desc.bind asExpr).map fun v => some (i,u,v)
/-- The sum of a word in the step `k`. -/
def Wd.inc : Wd → Desc → SKey → Option Cnf
  | .one s, D, k => s.key.bind fun k' => absorbS D k k' [(none,0)]
  | .put s X, D, k => s.key.bind fun k' => (X.desc.bind asExpr).bind fun w =>
      absorbS D k k' [(some w,0)]
  | .sm s X n, D, k => s.key.bind fun k' => (smallG n X).bind fun f => absorbS D k k' [(none,f)]
  | .cat a b, D, k => (a.inc D k).bind fun c => (b.inc D k).map fun d => cnfAdd c d
  | .cap s a, D, k => s.key.bind fun k' => (a.inc D k').bind fun c =>
      if c.isEmpty = true then none else absorbS D k k' (cnfMulPow c nOne)
  | .inn s a, D, k => s.key.bind fun k' => (a.inc D k').bind fun c =>
      if c.isEmpty = true then none else absorbS D k k' (cnfMulPow c omegaNote)
  | .ptr s a b, D, k => s.key.bind fun k' => (a.inc D k').bind fun c => (b.inc D k').bind fun d =>
      if (cnfAdd c d).isEmpty = true then none else absorbS D k k' (cnfMulPow (cnfAdd c d) omegaNote)
  | .ovr s a X n, D, k => s.key.bind fun k' => (a.inc D k').bind fun c => (smallG n X).bind fun f =>
      if c.isEmpty = true ∨ f = 0 then none else absorbS D k k' (cnfMulPow c f)
  | .nst s a b c, D, k => s.key.bind fun k' => (a.inc D k').bind fun x => (b.inc D k').bind fun y =>
      (c.inc D k').bind fun z => if (cnfAdd (cnfAdd x y) z).isEmpty = true then none else
        absorbS D k k' (cnfMulPow (cnfAdd (cnfAdd x y) z) towNote)
  | .hi s w N, D, k => s.key.bind fun k' => (w.inc D k').bind fun c =>
      if c.isEmpty = true ∨ ¬ N+2 ≤ w.wide then none else absorbS D k k' (cnfMulPow c (towN N))
  | .mk s w p v, D, k => (w.dS p).bind fun m => s.key.bind fun k' => (w.inc D k').bind fun c =>
      if c.isEmpty = true then none else absorbS D k k' (cnfMulPow c (rpN m.1 (m.2+v)))
/-- The last part of the word is in the step `k`. -/
def Wd.fin : Wd → SKey → Bool
  | .one s, k => (s.key.map (sameS k)).getD false
  | .put s _, k => (s.key.map (sameS k)).getD false
  | .sm s _ _, k => (s.key.map (sameS k)).getD false
  | .cat _ b, k => b.fin k
  | .cap s _, k => (s.key.map (sameS k)).getD false
  | .inn s _, k => (s.key.map (sameS k)).getD false
  | .ptr s _ _, k => (s.key.map (sameS k)).getD false
  | .ovr s _ _ _, k => (s.key.map (sameS k)).getD false
  | .nst s _ _ _, k => (s.key.map (sameS k)).getD false
  | .hi s _ _, k => (s.key.map (sameS k)).getD false
  | .mk s _ _ _, k => (s.key.map (sameS k)).getD false
end

/-! ## The ε-step is below every inscribed step -/

theorem fn_eps_fixed (mem : p ∈ Set.range (fn k)) : ε_ p = p := by
  have e := epsilon_jump
  have jk := support e k.1
  have pv := k.2.2.val_pos e
  have cp := point_ge_core (u:=k.2.1) (v:=k.2.2) (i:=k.1) mem
  have pp : (1:O) < p := by
    have h := nonote_repr_lt_coreBound nOne
    rw [nOne_repr] at h
    exact h.trans_le cp
  rcases Nat.eq_zero_or_pos k.1 with h0|h0
  · have q := base_fix_of_sec (k.2.1.val εF) jk.normal (jk.eps.pos 0) pv mem
    rw [h0] at q
    exact q
  · have q := lower_fixed (i:=0) e pv mem (a':=0) (b':=1) (.inl h0) (zero_lt_one.trans pp) pp
    have j0 := support e 0
    exact base_fix_of_sec 0 j0.normal (j0.eps.pos 0) zero_lt_one ⟨p,q⟩

theorem lead_below (ok : D.Ok) (g : KGood k) (gc : Good c) (h : lowLead D k.2.1 k.2.2 c = true)
    (zp : D.rank < p) (mem : p ∈ Set.range (fn k)) : cnfVal εF c < p := by
  have e := epsilon_jump
  have ji := support e k.1
  have cp := point_ge_core (u:=k.2.1) (v:=k.2.2) (i:=k.1) mem
  rcases c with _|⟨⟨_|w,f⟩,t⟩
  · exact (Expr.val_pos e .seed).trans_le cp
  · exact (none_small gc.sorted).trans_le cp
  · have gw : GoodE w := ⟨gc.sorted.1.1,gc.clean.1,gc.fine _ _ List.mem_cons_self w rfl⟩
    have ep : (ω:O)^p = p := by
      obtain ⟨y,rfl⟩ := mem
      exact ji.eps.atLevel ji.normal _ _ y
    refine not_le.mp fun q => absurd ((le_sum_iff e gc.sorted ep cp).mp q) (not_le.mpr ?_)
    exact under_spec ok g.pos g.coef gw h zp mem

theorem sameS_eq {k k' : SKey} (g : KGoodS k) (g' : KGoodS k') (h : sameS k k' = true) : k' = k := by
  cases k with
  | none => cases k' with
    | none => rfl
    | some k' => cases h
  | some k => cases k' with
    | none => cases h
    | some k' => rw [sameK_eq g g' h]

/-! ## Words -/

/-- What is proved of a word: its sum, its passage through windows, and its end. -/
structure WordOK (G : O → O) (z : O) (S : ℕ → Pat) (c : Cnf) (b : Bool) : Prop where
  good : Good c
  pass : Pass G z S (cnfVal εF c)
  exact : b = true → Exact G z S (cnfVal εF c)

theorem acts_exact (jl : Jumps L G) (ez : (ω:O)^z = z) (h : 0 < β) {S : ℕ → Pat}
    (w : ∀ {F' : O → O}, Advances L F' → Segment S ∧ Acts S F' β) : Exact G z S β := by
  intro V α r hV l m
  have act := (w (tail_adv jl m.eps)).2
  have b := act (a:=0) (by rw [tail_zero]; exact hV) l
  rwa [zero_add,m.shift jl ez β h] at b

theorem absorbS_spec {k k' : SKey} {M : ℕ → Pat} {S : ℕ → Pat} (ok : D.Ok) (g : KGoodS k)
    (g' : KGoodS k') (jl : Jumps L (fnS k)) (j' : Jumps M (fnS k')) (dz : D.rank ≤ z)
    (ez : (ω:O)^z = z) (gc : Good c)
    (w : ∀ r, z ≤ r → (ω:O)^r = r → Pass (fnS k') r S (cnfVal εF c))
    (x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (fnS k') r S (cnfVal εF c))
    (h : absorbS D k k' c = some d) : WordOK (fnS k) z S d (sameS k k') := by
  cases k with
  | none => cases k' with
    | none =>
      obtain rfl := Option.some.inj h
      exact ⟨gc,w z le_rfl ez,fun _ => x z le_rfl ez⟩
    | some k' => cases h
  | some k => cases k' with
    | none =>
      change (if lowLead D k.2.1 k.2.2 c = true then some [] else none) = some d at h
      split at h
      next t =>
        obtain rfl := Option.some.inj h
        exact ⟨.nil,low_pass jl ez j' (fun p _ m => fn_eps_fixed m)
          (fun p a m => lead_below ok g gc t (dz.trans_lt a) m) w,fun q => by cases q⟩
      next => cases h
    | some k' =>
      obtain ⟨a,b⟩ := absorb_spec ok g g' jl j' dz ez gc w h
      refine ⟨a,b,fun s => ?_⟩
      have s : sameK k k' = true := s
      obtain rfl := sameK_eq g g' s
      have h : absorb D k' k' c = some d := h
      rw [absorb,if_pos s] at h
      obtain rfl := Option.some.inj h
      exact x z le_rfl ez

theorem ok_letter (adv : Jumps L G) {S : ℕ → Pat} (h : 0 < β)
    (sp : ∀ {F' : O → O}, Advances L F' → Segment S ∧ Acts S F' β) :
    (∀ r, z ≤ r → (ω:O)^r = r → Pass G r S β) ∧ (∀ r, z ≤ r → (ω:O)^r = r → Exact G r S β) :=
  ⟨fun _ _ er => top_pass adv er h sp,fun _ _ er => acts_exact adv er h sp⟩

/-- A letter whose rank is the value of an expression. -/
theorem letter_put (gw : GoodE w) (b : Block X (w.val εF)) : Good [(some w,(0:NONote))] ∧
    0 < cnfVal εF [(some w,(0:NONote))] ∧ ∀ {L : ℕ → Pat} {F' : O → O}, Advances L F' →
      Segment (Product.placed L X) ∧ Acts (Product.placed L X) F' (cnfVal εF [(some w,(0:NONote))]) := by
  refine ⟨gw.digit 0,by rw [digit_val]; exact w.val_pos epsilon_jump,fun adv => ?_⟩
  rw [digit_val]
  exact ⟨adv.toSegment.placed _,adv.index b⟩

theorem key_fin {s : Sp} {k : SKey} {k' : SKey} (h : s.key = some k') :
    (s.key.map (sameS k)).getD false = sameS k k' := by rw [h]; rfl

/-- From the rank over the base `N` to the description. -/
theorem finS_reads {T : Pat} {k : SKey} (g : KGoodS k) (ok : D.Ok) (gc : Good c)
    (l : 0 < T.length) (h : finS o k D c = some E)
    (key : c.isEmpty ≠ true → ∀ {d : Cnf}, opAmt o c = some d →
      Block T (fnS k (offset (fnS k) D.rank + cnfVal εF d))) : Reads T E := by
  unfold finS at h
  split at h
  · cases h
  next ne =>
  have pc := val_pos_ne ne
  cases k with
  | none =>
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
    have b := key ne hd
    obtain ⟨gd,pd,nd,_⟩ := opAmt_spec hd gc pc
    have om := omega_le_sum pd nd
    obtain ⟨ok,α,x,y⟩ := Desc.add_spec ok gd pd
    refine ⟨?_,ok,l⟩
    have q : offset εF (ε_ α) = α + 1 := offset_point epsilon_jump.normal α
    change Block _ (ε_ (offset εF D.rank + cnfVal εF d)) at b
    rw [x,q,add_assoc,Ordinal.one_add_of_omega0_le om] at b
    rw [y]
    exact b
  | some k =>
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next fine =>
    obtain rfl := Option.some.inj h
    obtain ⟨fine,f3⟩ := Bool.and_eq_true_iff.mp fine
    obtain ⟨f1,f2⟩ := Bool.and_eq_true_iff.mp fine
    obtain ⟨gd,pd,nd,_⟩ := opAmt_spec hd gc pc
    have g : KGood k := g
    obtain ⟨hr,ok⟩ := head_rankS g.pos g.coef (fineB_spec f1 g.pos.fine)
      (fineB_spec f2 g.coef.fine) ok gd (fineSumB_spec f3 gd) pd nd
    refine ⟨?_,ok,l⟩
    rw [← hr]
    exact key ne hd

/-- A row over a word that passes. -/
theorem word_row {k : SKey} {S : ℕ → Pat} {b : Bool} (jl : Jumps L (fnS k))
    (w : WordOK (fnS k) D.rank S c b) (hU : Block U D.rank) (l : 0 < U.length)
    (no : o = .opn → b = true) (ne : c.isEmpty ≠ true) (hd : opAmt o c = some d) :
    Block (opRows o U (S (slot U))) (fnS k (offset (fnS k) D.rank + cnfVal εF d)) := by
  have pc := val_pos_ne ne
  obtain ⟨gd,pd,nd,vd⟩ := opAmt_spec hd w.good pc
  have om := omega_le_sum pd nd
  by_cases ho : o = .opn
  · subst ho
    have b := w.exact (no rfl) hU l (.start jl D.rank_eps)
    rw [zero_add] at b
    have q : tailF (fnS k) D.rank (cnfVal εF d) = fnS k (offset (fnS k) D.rank + cnfVal εF d) :=
      pre_absorb _ _ (Ordinal.one_add_of_omega0_le om)
    rw [← q,vd]
    exact b
  · rw [vd]
    exact w.pass.rank jl D.rank_eps pc hU l ho (vd ▸ om)

theorem tail_range (h : 0 < β) : tailF G z β ∈ Set.range G := by
  obtain ⟨ξ,rfl⟩ := one_add_form h.ne'
  exact ⟨_,(tail_add ξ).symm⟩

/-- What is proved of the action of a word: every part and letter is reached in one pass. -/
def Reach (e : Wd) (f : O → O) : Prop := ∀ ⦃X : Pat⦄ ⦃ρ : O⦄, Block X ρ → e.has X = true →
  ∀ r, (ω:O)^r = r → ρ ≤ f r

theorem small_ne_zero {f : NONote} (h : f ≠ 0) : f.repr ≠ 0 := fun r =>
  h (le_antisymm (not_lt.mp fun q => by
    have q : (0:NONote).repr < f.repr := q
    rw [r] at q
    exact absurd q not_lt_zero) (not_lt.mp fun q => by
    have q : f.repr < (0:NONote).repr := q
    exact absurd q not_lt_zero))

theorem small_ne_one {f : NONote} (h : f ≠ 0) : (ω:O)^f.repr ≠ 1 :=
  (one_lt_opow.mpr ⟨one_lt_omega0,small_ne_zero h⟩).ne'

theorem small_log {f : NONote} (h : f ≠ 0) : Ordinal.log ω ((ω:O)^f.repr) ≠ 0 := by
  rw [log_pow]
  exact small_ne_zero h

theorem reach3 {a b d : Wd} {f g u : O → O} (mf : Moves a.den f) (mg : Moves b.den g)
    (mu : Moves d.den u) (rf : Reach a f) (rg : Reach b g) (ru : Reach d u) {X : Pat} {ρ : O}
    (hX : Block X ρ) (hs : ((a.has X || b.has X) || d.has X) = true) (r : O) (er : (ω:O)^r = r) :
    ρ ≤ (u ∘ g ∘ f) r := by
  rcases Bool.or_eq_true_iff.mp hs with hs|hs
  · refine le_trans ?_ (mu.le _)
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    · exact (rf hX hs r er).trans (mg.le _)
    · exact (rg hX hs r er).trans (mg.mono (mf.le r))
  · exact (ru hX hs r er).trans (mu.mono ((mf.le r).trans (mg.le _)))

/-! ## Soundness -/

mutual
/-- **Every described tree is a block of the described rank.** -/
theorem Tr.reads : ∀ (s : Tr) {D : Desc}, s.desc = some D → Reads s.rows D
  | .leaf U n, D, h => by
    rw [Tr.desc] at h
    rw [Tr.rows]
    exact leafG_sound h
  | .src p, D, h => by
    rw [Tr.desc] at h
    rw [Tr.rows]
    split at h
    next l =>
      obtain rfl := Option.some.inj h
      exact src_reads l
    next => cases h
  | .stub U, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
    have r := Tr.reads U hE
    have po : Pos [(none,omegaNote)] := by
      intro e m
      obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      rw [omegaNote_repr]; exact omega0_pos
    obtain ⟨ok,α,x,y⟩ := Desc.add_spec r.ok (Good.one omegaNote) po
    rw [Tr.rows]
    refine ⟨?_,ok,by simp [innRows,closeAt]⟩
    rw [y,one_val,omegaNote_repr]
    exact inner_close (x ▸ r.block) r.len
  | .row o U s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next no =>
    have r := Tr.reads U hE
    obtain ⟨g,jl⟩ := Sp.jumps s hk
    have ww := Wd.spec w r.ok g jl le_rfl E.rank_eps hc
    rw [Tr.rows]
    refine finS_reads g r.ok ww.good (opRows_len _ _ _ r.len) h fun ne d hd =>
      word_row jl ww r.block r.len (fun ho => ?_) ne hd
    cases f : w.fin k with
    | true => rfl
    | false => exact absurd ⟨ho,f⟩ no
  | .big o U X s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain ⟨ho,hs,le⟩ := t
    obtain ⟨Dx,hX,hx⟩ := Option.bind_eq_some_iff.mp hx
    have r := Tr.reads U hE
    have rx := Tr.reads X hX
    obtain ⟨gx,ex⟩ := rx.ok.expr hx
    have okx := pureD_ok gx
    have bx : Block X.rows (pureD x).rank := by rw [pureD_rank,← ex]; exact rx.block
    obtain ⟨g,jl⟩ := Sp.jumps s hk
    have ww := Wd.spec w okx g jl le_rfl (pureD x).rank_eps hc
    have ld : E.rank ≤ (pureD x).rank := by
      have q := cmpG_spec r.ok okx
      cases e : cmpG E (pureD x) with
      | lt => rw [e] at q; exact (show E.rank < (pureD x).rank from q).le
      | eq => rw [e] at q; exact (show E.rank = (pureD x).rank from q).le
      | gt => rw [e] at le; cases le
    rw [Tr.rows]
    refine finS_reads g okx ww.good (opRows_len _ _ _ r.len) h fun ne d hd => ?_
    by_cases op : o = .opn
    · subst op
      obtain ⟨sh,fi⟩ := ho.resolve_left fun q => q rfl
      obtain ⟨F,mF,cF⟩ := Wd.shuts w sh hc
      have b := word_row jl ww bx rx.len (fun _ => fi) ne hd
      have b' := (mF.run bx rx.len (pureD x).rank_eps).1
      rw [hasRankRaw_unique b.rank b'.rank,cF bx hs _ E.rank_eps ld]
      exact (mF.run r.block r.len E.rank_eps).1
    obtain ⟨f,mf,rf⟩ := Wd.moves w hc
    exact mf.row r.block r.len E.rank_eps bx rx.len (pureD x).rank_eps ld (rf bx hs _ E.rank_eps) op
        (word_row jl ww bx rx.len (fun q => absurd q op) ne hd)
/-- The parts of a step are at most its points. -/
theorem Sp.reach : ∀ (s : Sp) {k : SKey} {X : Pat} {ρ p : O}, s.key = some k → Block X ρ →
    s.has X = true → p ∈ Set.range (fnS k) → ρ ≤ p
  | .eps, k, X, ρ, p, _, _, h, _ => by cases h
  | .ins i P Q, k, X, ρ, p, hk, hX, h, mem => by
    rw [Sp.key] at hk
    obtain ⟨u,hu,hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    have rp := Tr.reads P hp
    have rq := Tr.reads Q hq
    have eu := (rp.ok.expr hu).2
    have ev := (rq.ok.expr hv).2
    have ji := support epsilon_jump i
    have mem : p ∈ Set.range (level (u.val εF) (stage εF i) (v.val εF)) := mem
    rcases Bool.or_eq_true_iff.mp h with h|h
    · obtain rfl := of_decide_eq_true h
      rw [hasRankRaw_unique hX.rank rp.block.rank,eu]
      exact point_ge_pos ji.normal ji.eps (v.val_pos epsilon_jump) mem
    · obtain rfl := of_decide_eq_true h
      rw [hasRankRaw_unique hX.rank rq.block.rank,ev]
      exact reach_coeff ji.normal ji.eps mem
theorem Sp.jumps : ∀ (s : Sp) {k : SKey}, s.key = some k → KGoodS k ∧ Jumps s.step (fnS k)
  | .eps, k, h => by
    rw [Sp.key] at h
    obtain rfl := Option.some.inj h
    rw [Sp.step]
    exact ⟨trivial,epsilon_jump⟩
  | .ins i p q, k, h => by
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    have rp := Tr.reads p hp
    have rq := Tr.reads q hq
    obtain ⟨gu,eu⟩ := rp.ok.expr hu
    obtain ⟨gv,ev⟩ := rq.ok.expr hv
    rw [Sp.step]
    exact ⟨⟨gu,gv⟩,linked_level (eu ▸ rp.block) (ev ▸ rq.block) (support epsilon_jump i)⟩
theorem Wd.spec : ∀ (e : Wd) {D : Desc} {k : SKey} {L : ℕ → Pat} {c : Cnf} {z : O}, D.Ok →
    KGoodS k → Jumps L (fnS k) → D.rank ≤ z → (ω:O)^z = z → e.inc D k = some c →
      WordOK (fnS k) z e.den c (e.fin k)
  | .one s, D, k, L, c, z, ok, g, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    rw [Wd.den,Wd.fin,key_fin hk]
    obtain ⟨gc,pc,sp⟩ := Wrd.spec .one (by rw [Wrd.inc])
    have t := ok_letter (z:=z) j' pc sp
    rw [Wrd.den] at t
    exact absorbS_spec ok g g' jl j' dz ez gc t.1 t.2 h
  | .put s X, D, k, L, c, z, ok, g, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    obtain ⟨Dx,hx,hw⟩ := Option.bind_eq_some_iff.mp hw
    have rx := Tr.reads X hx
    obtain ⟨gw,ew⟩ := rx.ok.expr hw
    rw [Wd.den,Wd.fin,key_fin hk]
    obtain ⟨gc,pc,sp⟩ := letter_put gw (ew ▸ rx.block)
    have t := ok_letter (z:=z) j' pc sp
    exact absorbS_spec ok g g' jl j' dz ez gc t.1 t.2 h
  | .sm s X n, D, k, L, c, z, ok, g, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    rw [Wd.den,Wd.fin,key_fin hk]
    obtain ⟨gc,pc,sp⟩ := Wrd.spec (.sm X n) (c:=[(none,f)]) (by rw [Wrd.inc,hf]; rfl)
    have t := ok_letter (z:=z) j' pc sp
    rw [Wrd.den] at t
    exact absorbS_spec ok g g' jl j' dz ez gc t.1 t.2 h
  | .cat a b, D, k, L, c, z, ok, g, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    have A := Wd.spec a ok g jl dz ez hx
    have B := Wd.spec b ok g jl dz ez hy
    rw [Wd.den,Wd.fin]
    refine ⟨A.good.add B.good,by rw [A.good.val_add B.good]; exact A.pass.two B.pass,fun f => ?_⟩
    intro V α r hV l m
    obtain ⟨r1,b1,m1,_⟩ := A.pass.move hV l m
    rw [two_at,A.good.val_add B.good,← add_assoc]
    exact B.exact f b1 (by rw [List.length_append]; omega) m1
  | .cap s a, D, k, L, c, z, ok, g, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    have gc := (Wd.spec a ok g' j' dz ez hc).good
    have vv := (cnfMulPow_spec gc.sorted nOne).2
    rw [nOne_repr,opow_one] at vv
    rw [Wd.den,Wd.fin,key_fin hk]
    have ps := fun r zr er => (Wd.spec a (z:=r) ok g' j' (dz.trans zr) er hc).pass
    refine absorbS_spec ok g g' jl j' dz ez (gc.mul _) (fun r zr er => ?_) (fun r zr er => ?_) h
    · rw [vv]; exact (ps r zr er).cap j' er (val_pos_ne ne)
    · rw [vv]
      intro V α r1 hV l m
      rw [cap_eq]
      exact (ps r zr er).close j' er (val_pos_ne ne) hV l m
  | .inn s a, D, k, L, c, z, ok, g, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    have gc := (Wd.spec a ok g' j' dz ez hc).good
    have vv := (cnfMulPow_spec gc.sorted omegaNote).2
    rw [omegaNote_repr] at vv
    rw [Wd.den,Wd.fin,key_fin hk]
    have x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (fnS k') r (innStep a.den) (cnfVal εF
        (cnfMulPow c' omegaNote)) := fun r zr er => by
      rw [vv]
      exact innStep_exact j' er (Wd.spec a ok g' j' (dz.trans zr) er hc).pass (val_pos_ne ne)
    have sg := segment_inn (Wd.spec a ok g' j' dz ez hc).pass.seg
    exact absorbS_spec ok g g' jl j' dz ez (gc.mul _) (fun r zr er => (x r zr er).pass j' er sg
      (by rw [vv]; exact mul_pos (val_pos_ne ne) (opow_pos _ omega0_pos))) x h
  | .ptr s a b, D, k, L, c, z, ok, g, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    have A := fun r zr er => Wd.spec a (z:=r) ok g' j' (dz.trans zr) er h1
    have B := fun r zr er => Wd.spec b (z:=r) ok g' j' (dz.trans zr) er h2
    have gc := (A z le_rfl ez).good.add (B z le_rfl ez).good
    have va := (A z le_rfl ez).good.val_add (B z le_rfl ez).good
    have vv := (cnfMulPow_spec gc.sorted omegaNote).2
    rw [omegaNote_repr] at vv
    have ps := val_pos_ne (c:=cnfAdd c1 c2) ne
    obtain ⟨fa,ma,_⟩ := Wd.moves a h1
    obtain ⟨fb,mb,_⟩ := Wd.moves b h2
    rw [Wd.den,Wd.fin,key_fin hk]
    have x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (fnS k') r (ptrStep a.den b.den) (cnfVal εF
        (cnfMulPow (cnfAdd c1 c2) omegaNote)) := fun r zr er => by
      rw [vv,va]
      exact ptrStep_exact j' er (A r zr er).pass (B r zr er).pass (va ▸ ps) ma mb
    exact absorbS_spec ok g g' jl j' dz ez (gc.mul _) (fun r zr er => (x r zr er).pass j' er
      (segment_ptr ma.seg mb.seg) (by rw [vv]; exact mul_pos ps (opow_pos _ omega0_pos))) x h
  | .ovr s a X n, D, k, L, c, z, ok, g, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨ne,f0⟩ := not_or.mp ne
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    have gc := (Wd.spec a ok g' j' dz ez hc).good
    have vv := (cnfMulPow_spec gc.sorted f).2
    have ps := val_pos_ne ne
    rw [Wd.den,Wd.fin,key_fin hk]
    have x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (fnS k') r (Product.placed a.den X) (cnfVal εF
        (cnfMulPow c' f)) := fun r zr er => by
      rw [vv]
      exact (Wd.spec a ok g' j' (dz.trans zr) er hc).pass.over j' er ps (smallG_sound hf)
        (small_ne_one f0)
    have sg := (Wd.spec a ok g' j' dz ez hc).pass.seg.placed X
    exact absorbS_spec ok g g' jl j' dz ez (gc.mul _) (fun r zr er => (x r zr er).pass j' er sg
      (by rw [vv]; exact mul_pos ps (opow_pos _ omega0_pos))) x h
  | .nst s a b d, D, k, L, c, z, ok, g, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c3,h3,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    have A := fun r zr er => Wd.spec a (z:=r) ok g' j' (dz.trans zr) er h1
    have B := fun r zr er => Wd.spec b (z:=r) ok g' j' (dz.trans zr) er h2
    have C := fun r zr er => Wd.spec d (z:=r) ok g' j' (dz.trans zr) er h3
    have g12 := (A z le_rfl ez).good.add (B z le_rfl ez).good
    have gc := g12.add (C z le_rfl ez).good
    have va := (A z le_rfl ez).good.val_add (B z le_rfl ez).good
    have vb := g12.val_add (C z le_rfl ez).good
    have vv := (cnfMulPow_spec gc.sorted towNote).2
    rw [towNote_repr] at vv
    have ps := val_pos_ne (c:=cnfAdd (cnfAdd c1 c2) c3) ne
    obtain ⟨fa,ma,_⟩ := Wd.moves a h1
    obtain ⟨fb,mb,_⟩ := Wd.moves b h2
    obtain ⟨fd,md,_⟩ := Wd.moves d h3
    rw [Wd.den,Wd.fin,key_fin hk]
    have x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (fnS k') r (nestS a.den b.den d.den) (cnfVal εF
        (cnfMulPow (cnfAdd (cnfAdd c1 c2) c3) towNote)) := fun r zr er => by
      have p := ((A r zr er).pass.two (B r zr er).pass).two (C r zr er).pass
      rw [← va,← vb] at p
      rw [vv]
      exact nest_exact j' er ma mb md p ps tow_block
    exact absorbS_spec ok g g' jl j' dz ez (gc.mul _) (fun r zr er => (x r zr er).pass j' er
      (Moves.nest ma mb md).seg (by rw [vv]; exact mul_pos ps (opow_pos _ omega0_pos))) x h
  | .hi s w N, D, k, L, c, z, ok, gk, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨ne,wd⟩ := not_or.mp ne
    have wd := not_not.mp wd
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    obtain ⟨a,g,ma,mg,rg⟩ := Wd.spine w (N+1) wd hc
    have hS := (wds_moves' (N+1) ma).two mg
    rw [Wd.spine_den _ w wd] at hS
    have gc := (Wd.spec w ok g' j' dz ez hc).good
    have vv := (cnfMulPow_spec gc.sorted (towN N)).2
    have ps := val_pos_ne ne
    rw [Wd.den,if_pos wd,Wd.fin,key_fin hk]
    have x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (fnS k') r (highS w.parts (w.tl (N+1)) N) (cnfVal εF
        (cnfMulPow c' (towN N))) := fun r zr er => by
      rw [vv]
      exact high_exact j' er ma mg hS (Wd.spec w ok g' j' (dz.trans zr) er hc).pass ps (towN_repr N)
        (small_ne_zero (towN_ne N)) (cutOf_spec (towN N)).1
    exact absorbS_spec ok gk g' jl j' dz ez (gc.mul _) (fun r zr er => (x r zr er).pass j' er
      (Moves.high ma mg).seg (by rw [vv]; exact mul_pos ps (opow_pos _ omega0_pos))) x h
  | .mk s w p v, D, k, L, c, z, ok, gk, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨L',b,l,de,pe,cl,lt,zl,rg⟩ := Wd.markS w p hn hc
    obtain ⟨f,mS,mV,le⟩ := Moves.same n.1 L' b cl l lt v de
    have mV := Eq.mp (congrArg (fun f => Moves f _) (funext fun j => by
      rw [Wd.mk_den hn,pe] : _ = (Wd.mk s w p v).den)) mV
    rw [zl] at mV
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    have gc := (Wd.spec w ok g' j' dz ez hc).good
    have vv := (cnfMulPow_spec gc.sorted (rpN n.1 (n.2+v))).2
    have ps := val_pos_ne ne
    rw [Wd.fin,key_fin hk]
    have x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (fnS k') r (Wd.mk s w p v).den (cnfVal εF
        (cnfMulPow c' (rpN n.1 (n.2+v)))) := fun r zr er => by
      rw [vv]
      refine pow_exact j' er mV mS (Wd.spec w ok g' j' (dz.trans zr) er hc).pass
        ps (small_ne_zero (rpN_ne n.1 (n.2+v))) (cutOf_spec (rpN n.1 (n.2+v))).1
    exact absorbS_spec ok gk g' jl j' dz ez (gc.mul _) (fun r zr er => (x r zr er).pass j' er
      mV.seg (by rw [vv]; exact mul_pos ps (opow_pos _ omega0_pos))) x h
/-- **Every described word acts monotonically and goes above its parts and letters in one
pass**, whatever their size. -/
theorem Wd.moves : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, e.inc D k = some c →
    ∃ f, Moves e.den f ∧ Reach e f
  | .one s, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    obtain ⟨gc,pc,sp⟩ := Wrd.spec .one (by rw [Wrd.inc])
    have t := moves_atom j' pc sp
    rw [Wrd.den] at t
    exact ⟨_,by rw [Wd.den]; exact t,fun X ρ hX hs r _ => Sp.reach s hk hX hs (tail_range pc)⟩
  | .put s Y, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    obtain ⟨Dx,hx,hw⟩ := Option.bind_eq_some_iff.mp hw
    have rx := Tr.reads Y hx
    obtain ⟨gw,ew⟩ := rx.ok.expr hw
    obtain ⟨gc,pc,sp⟩ := letter_put gw (ew ▸ rx.block)
    refine ⟨_,by rw [Wd.den]; exact moves_atom j' pc sp,fun X ρ hX hs r er => ?_⟩
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    · exact Sp.reach s hk hX hs (tail_range pc)
    · obtain rfl := of_decide_eq_true hs
      rw [hasRankRaw_unique hX.rank rx.block.rank,ew,← digit_val]
      exact (tail_adv j' er).normal.strictMono.le_apply
  | .sm s Y n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    obtain ⟨gc,pc,sp⟩ := Wrd.spec (.sm Y n) (c:=[(none,t)]) (by rw [Wrd.inc,ht]; rfl)
    have t := moves_atom j' pc sp
    rw [Wrd.den] at t
    exact ⟨_,by rw [Wd.den]; exact t,fun X ρ hX hs r _ => Sp.reach s hk hX hs (tail_range pc)⟩
  | .cat a b, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a hx
    obtain ⟨g,mg,rg⟩ := Wd.moves b hy
    refine ⟨g ∘ f,by rw [Wd.den]; exact mf.two mg,fun X ρ hX hs r er => ?_⟩
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    · exact (rf hX hs r er).trans (mg.le _)
    · exact (rg hX hs r er).trans (mg.mono (mf.le r))
  | .cap s a, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a hc
    exact ⟨_,by rw [Wd.den]; exact mf.cap,fun X ρ hX hs r er => (rf hX hs r er).trans (mf.lim_ge r 1)⟩
  | .inn s a, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a hc
    exact ⟨_,by rw [Wd.den]; exact mf.innS,fun X ρ hX hs r er => (rf hX hs r er).trans (mf.innF_ge r)⟩
  | .ptr s a b, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a h1
    obtain ⟨g,mg,rg⟩ := Wd.moves b h2
    refine ⟨_,by rw [Wd.den]; exact mf.ptrS mg,fun X ρ hX hs r er =>
      le_trans ?_ ((mf.two mg).innF_ge r)⟩
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    · exact (rf hX hs r er).trans (mg.le _)
    · exact (rg hX hs r er).trans (mg.mono (mf.le r))
  | .ovr s a X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a hc
    exact ⟨_,by rw [Wd.den]; exact mf.over (smallG_sound ht),fun X ρ hX hs r er =>
      (rf hX hs r er).trans ((powF_zero f r).symm.le.trans (powF_le mf.mono mf.le zero_le r))⟩
  | .nst s a b d, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c3,h3,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a h1
    obtain ⟨g,mg,rg⟩ := Wd.moves b h2
    obtain ⟨u,mu,ru⟩ := Wd.moves d h3
    have w := nest_word mf mg mu
    refine ⟨_,by rw [Wd.den]; exact Moves.nest mf mg mu,fun X ρ hX hs r er =>
      le_trans ?_ ((powF_zero _ r).symm.le.trans (powF_le w.mono w.le zero_le r))⟩
    exact reach3 mf mg mu rf rg ru hX hs r er
  | .hi s w N, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨ne,wd⟩ := not_or.mp ne
    have wd := not_not.mp wd
    obtain ⟨a,g,ma,mg,rg⟩ := Wd.spine w (N+1) wd hc
    have W := (wds_moves' (N+1) ma).two mg
    exact ⟨_,by rw [Wd.den,if_pos wd]; exact Moves.high ma mg,fun X ρ hX hs r er =>
      (rg hX hs r er).trans ((powF_zero _ r).symm.le.trans (powF_le W.mono W.le zero_le r))⟩
  | .mk s w p v, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨L',b,l,de,pe,cl,lt,zl,rg⟩ := Wd.markS w p hn hc
    obtain ⟨f,mS,mV,le⟩ := Moves.same n.1 L' b cl l lt v de
    have mV := Eq.mp (congrArg (fun f => Moves f _) (funext fun j => by
      rw [Wd.mk_den hn,pe] : _ = (Wd.mk s w p v).den)) mV
    rw [zl] at mV
    exact ⟨_,mV,fun X ρ hX hs r er => by
      obtain ⟨c,m,l⟩ := rg hX hs r er
      exact (l.trans (le c m r)).trans ((powF_zero _ r).symm.le.trans (powF_le mS.mono mS.le zero_le r))⟩
/-- A word with a cut inside, as levels; `W` is the word before the first new level. -/
theorem Wd.mark : ∀ (e : Wd) (p : List Dir) (o : Bool) {d : ℕ} {D : Desc} {k : SKey} {c : Cnf},
    e.dep p o = some d → e.inc D k = some c → ∃ (W : Option Mw) (L : ℕ → Lvl) (b : Mw) (Is : List Itm),
      (o = true → W ≠ none) ∧ (∀ s j, (o = true → s = j) → e.den j = wr0 W j ++
        fr d L b.1.1 (j+(wr0 W j).length) ++ itR Is s (j+(wr0 W j).length+
          (fr d L b.1.1 (j+(wr0 W j).length)).length)) ∧
      (∀ j, e.mkpos p j = ct d L (j+(wr0 W j).length)) ∧ (∀ i, i < d → none ∈ (L i).2) ∧
      ∀ ⦃X : Pat⦄ ⦃ρ : O⦄, Block X ρ → e.has X = true → ∀ r, (ω:O)^r = r →
        ∃ c : Mw, (W = some c ∨ InL d L b c ∨ some c ∈ Is) ∧ ρ ≤ c.1.2 r
  | .cat x y, [], o, d, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves x hu
    obtain ⟨g,mg,rg⟩ := Wd.moves y hv
    rw [Wd.dep] at hd
    obtain rfl := Option.some.inj hd
    refine ⟨some ⟨(x.den,f),mf⟩,fun _ => (⟨(x.den,f),mf⟩,[]),⟨(y.den,g),mg⟩,[],fun _ q => (by cases q),
      fun s j _ => ?_,fun j => ?_,fun i l => absurd l (Nat.not_lt_zero _),fun X ρ hX hs r er => ?_⟩
    · rw [Wd.den,itR,List.append_nil]; rfl
    · rw [Wd.mkpos]; rfl
    · rcases Bool.or_eq_true_iff.mp hs with hs|hs
      · exact ⟨_,.inl rfl,rf hX hs r er⟩
      · exact ⟨_,.inr (.inl (.inl rfl)),rg hX hs r er⟩
  | .cat x y, .l::p, o, d, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.dep] at hd
    obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Wd.mark x p o hd hu
    obtain ⟨g,mg,rg'⟩ := Wd.moves y hv
    refine ⟨W,L,b,Is ++ [some ⟨(y.den,g),mg⟩],wo,fun s j q => ?_,fun j => by rw [Wd.mkpos,pe],cl,
      fun X ρ hX hs r er => ?_⟩
    · have q := de s j q
      rw [Wd.den,two,q,itR_append,itR,itR]
      simp only [List.length_append,List.append_assoc,Nat.add_assoc,List.append_nil]
    · rcases Bool.or_eq_true_iff.mp hs with hs|hs
      · obtain ⟨c,m,l⟩ := rg hX hs r er
        exact ⟨c,m.imp id fun m => m.imp id fun m => List.mem_append_left _ m,l⟩
      · exact ⟨_,.inr (.inr (List.mem_append_right _ (List.mem_singleton_self _))),rg' hX hs r er⟩
  | .cat x y, .r::p, o, d, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.dep] at hd
    obtain ⟨f,mf,rf⟩ := Wd.moves x hu
    obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Wd.mark y p false hd hv
    refine ⟨some (consW ⟨(x.den,f),mf⟩ W),L,b,Is,fun _ q => (by cases q),fun s j _ => ?_,fun j => ?_,cl,
      fun X ρ hX hs r er => ?_⟩
    · have q := de s (j+(x.den j).length) (fun q => by cases q)
      rw [Wd.den,two,q,wr0_cons]
      simp only [List.length_append,List.append_assoc,Nat.add_assoc]
    · rw [Wd.mkpos,pe,wr0_cons]
      simp only [List.length_append,Nat.add_assoc]
    · rcases Bool.or_eq_true_iff.mp hs with hs|hs
      · exact ⟨_,.inl rfl,(rf hX hs r er).trans (consW_ge _ W r).1⟩
      · obtain ⟨c,m,l⟩ := rg hX hs r er
        rcases m with m|m
        · exact ⟨_,.inl rfl,l.trans ((consW_ge ⟨(x.den,f),mf⟩ W r).2 c m)⟩
        · exact ⟨c,.inr m,l⟩
  | .cap s a, .c::p, o, d, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.dep] at hd
    obtain ⟨d',hd',rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Wd.mark a p true hd' hc
    cases o with
    | true =>
      refine ⟨W,L,b,Is ++ [none],wo,fun s j q => ?_,fun j => by rw [Wd.mkpos,pe]; rfl,cl,
        fun X ρ hX hs r er => ?_⟩
      · obtain rfl := q rfl
        have q := de s s (fun _ => rfl)
        rw [Wd.den,capStep,if_pos rfl,q,itR_append,itR,itR]
        simp only [List.length_append,List.append_assoc,Nat.add_assoc]
      · obtain ⟨c,m,l⟩ := rg hX hs r er
        exact ⟨c,m.imp id fun m => m.imp id fun m => List.mem_append_left _ m,l⟩
    | false =>
      cases W with
      | none => exact absurd rfl (wo rfl)
      | some A =>
      rw [if_neg Bool.false_ne_true]
      refine ⟨none,consL (A,Is ++ [none]) L,b,[],fun q => (by cases q),fun s j _ => ?_,fun j => ?_,
        fun i l => ?_,fun X ρ hX hs r er => ?_⟩
      · have q := de j j (fun _ => rfl)
        exact lvl_cap q
      · rw [Wd.mkpos,pe]; rfl
      · cases i with
        | zero => exact List.mem_append_right _ (List.mem_singleton_self _)
        | succ i => exact cl i (Nat.lt_of_succ_lt_succ l)
      · obtain ⟨c,m,l⟩ := rg hX hs r er
        exact ⟨c,.inr (.inl (inL_cons m)),l⟩
  | .one _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .put _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .sm _ _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .inn _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .ptr _ _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .ovr _ _ _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .nst _ _ _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .hi _ _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .mk _ _ _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cat _ _, .c::_, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cat _ _, .s::_, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cap _ _, [], _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cap _ _, .l::_, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cap _ _, .r::_, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cap _ _, .s::_, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
/-- A word with a cut inside a closed word, as levels. -/
theorem Wd.markT : ∀ (e : Wd) (p : List Dir) {n : ℕ} {D : Desc} {k : SKey} {c : Cnf},
    e.depT p = some n → e.inc D k = some c → ∃ (L : ℕ → Lvl) (b : Mw),
      (∀ j, e.den j = fr (n+1) L b.1.1 j) ∧ (∀ j, e.mkpos p j = ct (n+1) L j) ∧
      (∀ i, i < n+1 → none ∈ (L i).2) ∧
      ∀ ⦃X : Pat⦄ ⦃ρ : O⦄, Block X ρ → e.has X = true → ∀ r, (ω:O)^r = r →
        ∃ c : Mw, InL (n+1) L b c ∧ ρ ≤ c.1.2 r
  | .cat x y, .l::p, n, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.depT] at hd
    obtain ⟨L,b,de,pe,cl,rg⟩ := Wd.markT x p hd hu
    obtain ⟨g,mg,rg'⟩ := Wd.moves y hv
    refine ⟨consL ((L 0).1,(L 0).2 ++ [some ⟨(y.den,g),mg⟩]) (fun i => L (i+1)),b,fun j => ?_,
      fun j => by rw [Wd.mkpos,pe]; rfl,fun i l => ?_,fun X ρ hX hs r er => ?_⟩
    · rw [Wd.den,two,de]
      simp only [fr,consL,itR_append,itR,List.length_append,List.append_assoc,Nat.add_assoc,List.append_nil]
    · cases i with
      | zero => exact List.mem_append_left _ (cl 0 l)
      | succ i => exact cl (i+1) l
    · rcases Bool.or_eq_true_iff.mp hs with hs|hs
      · obtain ⟨c,m,l⟩ := rg hX hs r er
        refine ⟨c,m.imp id ?_,l⟩
        rintro ⟨i,il,m⟩
        cases i with
        | zero => exact ⟨0,il,m.imp id fun m => List.mem_append_left _ m⟩
        | succ i => exact ⟨i+1,il,m⟩
      · exact ⟨_,.inr ⟨0,Nat.succ_pos _,.inr (List.mem_append_right _ (List.mem_singleton_self _))⟩,
          rg' hX hs r er⟩
  | .cap s a, .c::p, n, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.depT] at hd
    obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Wd.mark a p true hd hc
    cases W with
    | none => exact absurd rfl (wo rfl)
    | some A =>
    refine ⟨consL (A,Is ++ [none]) L,b,fun j => ?_,fun j => by rw [Wd.mkpos,pe]; rfl,fun i l => ?_,
      fun X ρ hX hs r er => ?_⟩
    · have q := de j j (fun _ => rfl)
      have t := lvl_cap (s:=s) (s0:=j) q
      simpa only [wr0,List.nil_append,itR,List.append_nil,List.length_nil,Nat.add_zero] using t
    · cases i with
      | zero => exact List.mem_append_right _ (List.mem_singleton_self _)
      | succ i => exact cl i (Nat.lt_of_succ_lt_succ l)
    · obtain ⟨c,m,l⟩ := rg hX hs r er
      exact ⟨c,inL_cons m,l⟩
  | .one _, _, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .put _ _, _, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .sm _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .inn _ _, _, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .ptr _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .ovr _ _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .nst _ _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .hi _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .mk _ _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cat _ _, [], _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cat _ _, .r::_, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cat _ _, .c::_, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cat _ _, .s::_, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cap _ _, [], _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cap _ _, .l::_, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cap _ _, .r::_, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cap _ _, .s::_, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
/-- A word with a cut inside a closed word and earlier rows to it, as levels and posts. -/
theorem Wd.markS : ∀ (e : Wd) (p : List Dir) {n : ℕ × ℕ} {D : Desc} {k : SKey} {c : Cnf},
    e.dS p = some n → e.inc D k = some c → ∃ (L : ℕ → Lvl) (b : Mw) (l : List Post),
      (∀ j, e.den j = fr (n.1+1) L b.1.1 j ++ poR (opens n.1 L j) l (j+(fr (n.1+1) L b.1.1 j).length)) ∧
      (∀ j, e.mkpos p j = ct (n.1+1) L j) ∧ (∀ i, i < n.1+1 → none ∈ (L i).2) ∧
      (∀ t, .inl t ∈ l → t ≤ n.1+1) ∧ zp l = n.2 ∧
      ∀ ⦃X : Pat⦄ ⦃ρ : O⦄, Block X ρ → e.has X = true → ∀ r, (ω:O)^r = r →
        ∃ c : Mw, (InL (n.1+1) L b c ∨ .inr c ∈ l) ∧ ρ ≤ c.1.2 r
  | .cat x y, .l::p, n, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.dS] at hd
    obtain ⟨L,b,l,de,pe,cl,lt,z,rg⟩ := Wd.markS x p hd hu
    obtain ⟨g,mg,rg'⟩ := Wd.moves y hv
    refine ⟨L,b,l ++ [.inr ⟨(y.den,g),mg⟩],fun j => ?_,fun j => by rw [Wd.mkpos,pe],cl,fun t m => ?_,by
      rw [zp_append,z]; rfl,fun X ρ hX hs r er => ?_⟩
    · rw [Wd.den,two,de,poR_append,poR,poR]
      simp only [List.length_append,List.append_assoc,Nat.add_assoc,List.append_nil]
    · rcases List.mem_append.mp m with m|m
      · exact lt t m
      · cases List.mem_singleton.mp m
    · rcases Bool.or_eq_true_iff.mp hs with hs|hs
      · obtain ⟨c,m,q⟩ := rg hX hs r er
        exact ⟨c,m.imp id fun m => List.mem_append_left _ m,q⟩
      · exact ⟨_,.inr (List.mem_append_right _ (List.mem_singleton_self _)),rg' hX hs r er⟩
  | .cap s a, .c::p, n, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    rcases Wd.dS_cap.mp hd with ⟨hd,z⟩|hd
    · obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Wd.mark a p true hd hc
      cases W with
      | none => exact absurd rfl (wo rfl)
      | some A =>
      refine ⟨consL (A,Is ++ [none]) L,b,[],fun j => ?_,fun j => by rw [Wd.mkpos,pe]; rfl,fun i l => ?_,
        fun _ m => absurd m List.not_mem_nil,z.symm,fun X ρ hX hs r er => ?_⟩
      · have q := de j j (fun _ => rfl)
        have t := lvl_cap (s:=s) (s0:=j) q
        rw [poR,List.append_nil]
        simpa only [wr0,List.nil_append,itR,List.append_nil,List.length_nil,Nat.add_zero] using t
      · cases i with
        | zero => exact List.mem_append_right _ (List.mem_singleton_self _)
        | succ i => exact cl i (Nat.lt_of_succ_lt_succ l)
      · obtain ⟨c,m,l⟩ := rg hX hs r er
        exact ⟨c,.inl (inL_cons m),l⟩
    · obtain ⟨L,b,l,de,pe,cl,lt,z,rg⟩ := Wd.markS a p hd hc
      refine ⟨L,b,l ++ [.inl (n.1+1)],fun j => ?_,fun j => by rw [Wd.mkpos,pe],cl,fun t m => ?_,by
        rw [zp_append,z]; rfl,fun X ρ hX hs r er => ?_⟩
      · rw [Wd.den,capStep,de,poR_append,poR,poR,opens_last]
        simp only [List.length_append,List.append_assoc,Nat.add_assoc]
      · rcases List.mem_append.mp m with m|m
        · exact lt t m
        · exact (Sum.inl.inj (List.mem_singleton.mp m)).le
      · obtain ⟨c,m,q⟩ := rg hX hs r er
        exact ⟨c,m.imp id fun m => List.mem_append_left _ m,q⟩
  | .mk s w p v, [.s], n, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨n',hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.dS,hn] at hd
    obtain rfl := Option.some.inj hd
    obtain ⟨L,b,l,de,pe,cl,lt,z,rg⟩ := Wd.markS w p hn hc
    refine ⟨L,b,l ++ List.replicate (v+1) (.inl 0),fun j => ?_,fun j => by rw [Wd.mkpos,pe],cl,
      fun t m => ?_,by rw [zp_append,z,zp_rows]; rfl,fun X ρ hX hs r er => ?_⟩
    · rw [Wd.mk_den hn,pe,de,poR_append]
      conv_rhs => rw [opens,poR_rows]
      simp only [opens,List.length_append,List.append_assoc,Nat.add_assoc]
    · rcases List.mem_append.mp m with m|m
      · exact lt t m
      · obtain rfl := Sum.inl.inj (List.eq_of_mem_replicate m); exact Nat.zero_le _
    · obtain ⟨c,m,q⟩ := rg hX hs r er
      exact ⟨c,m.imp id fun m => List.mem_append_left _ m,q⟩
  | .one _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .put _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .sm _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .inn _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .ptr _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .ovr _ _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .nst _ _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .hi _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cat _ _, [], _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cat _ _, .r::_, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cat _ _, .c::_, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cat _ _, .s::_, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cap _ _, [], _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cap _ _, .l::_, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cap _ _, .r::_, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cap _ _, .s::_, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, [], _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .l::_, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .r::_, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .c::_, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .s::_::_, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
/-- The pieces of a described word act, and together reach every part and letter. -/
theorem Wd.spine : ∀ (e : Wd) (m : ℕ) {D : Desc} {k : SKey} {c : Cnf}, m+1 ≤ e.wide →
    e.inc D k = some c → ∃ (a : ℕ → O → O) (g : O → O), (∀ j, j ≤ m → Moves (e.parts j) (a j)) ∧
      Moves (e.tl m) g ∧ ∀ ⦃X : Pat⦄ ⦃ρ : O⦄, Block X ρ → e.has X = true → ∀ r, (ω:O)^r = r →
        ρ ≤ (g ∘ wds a m) r
  | .cat x y, m, D, k, c, w, h => by
    rw [Wd.inc] at h
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,hq,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves x hp
    cases m with
    | zero =>
      obtain ⟨g,mg,rg⟩ := Wd.moves y hq
      refine ⟨fun _ => f,g,fun j l => ?_,by rw [Wd.tl]; exact mg,fun X ρ hX hs r er => ?_⟩
      · obtain rfl := Nat.le_zero.mp l
        rw [Wd.parts]; exact mf
      · rcases Bool.or_eq_true_iff.mp hs with hs|hs
        · exact (rf hX hs r er).trans (mg.le _)
        · exact (rg hX hs r er).trans (mg.mono (mf.le r))
    | succ m =>
      obtain ⟨a,g,ma,mg,rg⟩ := Wd.spine y m (Nat.succ_le_succ_iff.mp w) hq
      have W := (wds_moves' m ma).two mg
      refine ⟨fun j => Nat.casesOn j f a,g,fun j l => ?_,by rw [Wd.tl]; exact mg,fun X ρ hX hs r er => ?_⟩
      · cases j with
        | zero => rw [Wd.parts]; exact mf
        | succ j => rw [Wd.parts]; exact ma j (Nat.succ_le_succ_iff.mp l)
      · rw [wds_cons]
        change ρ ≤ (g ∘ wds a m) (f r)
        rcases Bool.or_eq_true_iff.mp hs with hs|hs
        · exact (rf hX hs r er).trans (W.le _)
        · exact (rg hX hs r er).trans (W.mono (mf.le r))
  | .one _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .put _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .sm _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .cap _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .inn _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .ptr _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .ovr _ _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .nst _ _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .hi _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
  | .mk _ _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])
/-- **A closed row acts the same over every base up to its largest part.** -/
theorem Wd.shuts : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, e.shut = true → e.inc D k = some c →
    ∃ F, Moves e.den F ∧ ∀ ⦃X : Pat⦄ ⦃ρ : O⦄, Block X ρ → e.has X = true → ∀ r, (ω:O)^r = r →
      r ≤ ρ → F ρ = F r
  | .one _, _, _, _, s, _ => by cases s
  | .put _ _, _, _, _, s, _ => by cases s
  | .sm _ _ _, _, _, _, s, _ => by cases s
  | .cat _ _, _, _, _, s, _ => by cases s
  | .cap s a, D, k, c, _, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a hc
    exact ⟨_,by rw [Wd.den]; exact mf.cap,fun X ρ hX hs r er l => mf.lim_const l (rf hX hs r er)⟩
  | .inn s a, D, k, c, _, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a hc
    exact ⟨_,by rw [Wd.den]; exact mf.innS,fun X ρ hX hs r er l => mf.inn_const l (rf hX hs r er)⟩
  | .ptr s a b, D, k, c, _, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a h1
    obtain ⟨g,mg,rg⟩ := Wd.moves b h2
    refine ⟨_,by rw [Wd.den]; exact mf.ptrS mg,fun X ρ hX hs r er l =>
      (mf.two mg).inn_const l ?_⟩
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    · exact (rf hX hs r er).trans (mg.le _)
    · exact (rg hX hs r er).trans (mg.mono (mf.le r))
  | .ovr s a X n, D, k, c, _, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨f,mf,rf⟩ := Wd.moves a hc
    refine ⟨_,by rw [Wd.den]; exact mf.over (smallG_sound ht),fun X ρ hX hs r er l =>
      mf.pow_const (small_log (not_or.mp ne).2) l (rf hX hs r er)⟩
  | .nst s a b d, D, k, c, _, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c3,h3,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a h1
    obtain ⟨g,mg,rg⟩ := Wd.moves b h2
    obtain ⟨u,mu,ru⟩ := Wd.moves d h3
    exact ⟨_,by rw [Wd.den]; exact Moves.nest mf mg mu,fun X ρ hX hs r er l =>
      (nest_word mf mg mu).pow_const (opow_pos _ omega0_pos).ne' l
        (reach3 mf mg mu rf rg ru hX hs r er)⟩
  | .hi s w N, D, k, c, _, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨ne,wd⟩ := not_or.mp ne
    have wd := not_not.mp wd
    obtain ⟨a,g,ma,mg,rg⟩ := Wd.spine w (N+1) wd hc
    have W := (wds_moves' (N+1) ma).two mg
    have t0 := small_ne_zero (towN_ne N)
    rw [towN_repr] at t0
    exact ⟨_,by rw [Wd.den,if_pos wd]; exact Moves.high ma mg,fun X ρ hX hs r er l =>
      W.pow_const t0 l (rg hX hs r er)⟩
  | .mk s w p v, D, k, c, _, h => by
    rw [Wd.inc] at h
    obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨L',b,l,de,pe,cl,lt,zl,rg⟩ := Wd.markS w p hn hc
    obtain ⟨f,mS,mV,le⟩ := Moves.same n.1 L' b cl l lt v de
    have mV := Eq.mp (congrArg (fun f => Moves f _) (funext fun j => by
      rw [Wd.mk_den hn,pe] : _ = (Wd.mk s w p v).den)) mV
    rw [zl] at mV
    have t0 := small_ne_zero (rpN_ne n.1 (n.2+v))
    exact ⟨_,mV,fun X ρ hX hs r er l => by
      obtain ⟨c,m,l'⟩ := rg hX hs r er
      exact mS.pow_const t0 l (l'.trans (le c m r))⟩
end

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

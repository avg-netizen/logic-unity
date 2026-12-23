import LogicUnity.CrossRepo.RoadCrossRootPlainBlocks

/-! # Trees and words of appendix B of the exposition: the tables of rows and amounts

The syntax of trees and words is that of the library. The theorems give, for each constructor, its rows in the operations of `Plain`, and its
amount and rank as ordinals. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open scoped Ordinal
open Ordinal
open BOPath.Above.Product (level)
open PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {U V X : Tape} {i j k n N v : ℕ} {β x y z : O} {o : Op} {s : Sp} {t : Tr} {a b c w : Wd} {D E : Gen.Desc} {p : List Dir}

/-! ## Rows -/

/-- The row at the row number `k` that points to `p`: `(0,1,2,p,k,k+1)/3`. -/
def link (p k : ℕ) : Row := ([0,1,2,p,k,k+1],3)

/-- **The jump with number n, position P and coefficient Q** at the row number `j`; `k` is the first row number after `J_n`: `J_n`, then the four rows
`(3,4,j,k,k+1)/2 (0,1,2,j,k+1,k+2)/3 (3,4,j,k,k+2,k+3)/3 (0,1,2,j,k+3,k+4)/3`, then P placed over k+2, then Q placed over k. -/
def jump (n : ℕ) (P Q : Tape) (j : ℕ) : Tape :=
  let k := j + (jumpRows j n).length
  jumpRows j n ++ [([3,4,j,k,k+1],2),link j (k+1),([3,4,j,k,k+2,k+3],3),link j (k+3)] ++
    place (k+2) (k+4) P ++ place k (k+4+P.length) Q

/-- `n` rows from the row number `k` on, each of them pointing to `p`. -/
def links (p k : ℕ) : ℕ → Tape
  | 0 => []
  | n+1 => link p k :: links p (k+1) n

theorem link_eq (h : 0 < i) (k : ℕ) : Raw.nodeRow i k = link i k := by simp [Raw.nodeRow,link,show i ≠ 0 by omega]

theorem placed_eq (T : ℕ → Tape) (V : Tape) (h : 3 < j) (l : 0 < (T j).length) :
    BOPath.Above.Product.placed T V j = T j ++ place j (j + (T j).length) V := by
  rw [BOPath.Above.Product.placed,place_eq]
  congr 2 <;> omega

theorem jumpRows_pos (j n : ℕ) : 0 < (jumpRows j n).length := by
  induction n with
  | zero => simp [jumpRows,epsJump]
  | succ n ih => rw [jumpRows,List.length_append]; omega

/-- The ε-jump. -/
theorem step_eps (h : 3 < j) : Sp.eps.step j = epsJump j := by rw [Sp.step,epsJump_eq (by omega)]

/-- **The rows of a jump.** -/
theorem step_ins (h : 3 < j) (n : ℕ) (P Q : Tr) : (Sp.ins n P Q).step j = jump n P.rows Q.rows j := by
  have e := jumpRows_eq (j:=j) (by omega) n
  have l := jumpRows_pos j n
  rw [Sp.step,jump]
  change BOPath.Above.Product.inscribe _ _ _ j = _
  unfold BOPath.Above.Product.inscribe BOPath.Above.Product.attach BOPath.Above.Product.writeAt
  rw [← e]
  generalize jumpRows j n = J at l ⊢
  generalize hk : j + J.length = k
  have hk : 3 < k := by omega
  rw [placed_eq _ _ hk (by simp [BOPath.Above.Product.atBlock,BOPath.Above.Product.extendBy,BOPath.Above.Product.pairAt])]
  unfold BOPath.Above.Product.atBlock BOPath.Above.Product.extendBy
  rw [placed_eq _ _ (by simp [BOPath.Above.Product.pairAt]; omega) (by simp [BOPath.Above.Product.arityPair])]
  simp [BOPath.Above.Product.pairAt,BOPath.Above.Product.arityPair,BOPath.Above.Product.back,BOPath.Above.Product.readAt,
    link_eq (show 0 < j by omega),place,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  intro a b _ x _
  split_ifs <;> omega

theorem step_pos (h : 3 < j) (s : Sp) : 0 < (s.step j).length := by
  cases s with
  | eps => rw [step_eps h]; simp [epsJump]
  | ins i P Q => rw [step_ins h,jump]; simp only [List.length_append]; have := jumpRows_pos j i; omega

/-- A jump alone. -/
theorem rows_one : (Wd.one s).den j = s.step j := by rw [Wd.den]
/-- A jump with a letter: the block of the letter is placed over the row number of the jump. -/
theorem rows_put (h : 3 < j) : (Wd.put s t).den j = s.step j ++ place j (j + (s.step j).length) t.rows := by
  rw [Wd.den,placed_eq _ _ h (step_pos h s)]
/-- The same with a small block. -/
theorem rows_sm (h : 3 < j) : (Wd.sm s X n).den j = s.step j ++ place j (j + (s.step j).length) X := by
  rw [Wd.den,placed_eq _ _ h (step_pos h s)]
/-- Two words after each other. -/
theorem rows_cat : (Wd.cat a b).den j = a.den j ++ b.den (j + (a.den j).length) := by rw [Wd.den]; rfl
/-- A closing row: it points to the start of the word. -/
theorem rows_cap (h : 0 < j) : (Wd.cap s a).den j = a.den j ++ [link j (j + (a.den j).length)] := by
  rw [Wd.den]; simp [BOPath.Above.Product.capStep,link_eq h]
/-- A closing row and a row that points to it. -/
theorem rows_inn (h : 0 < j) : (Wd.inn s a).den j =
    a.den j ++ [link j (j + (a.den j).length),link (j + (a.den j).length) (j + (a.den j).length + 1)] := by
  rw [Wd.den]; simp [innStep,BOPath.Above.Product.capStep,link_eq h,link_eq (show 0 < j + (a.den j).length by omega)]
/-- Two words, a closing row, and a row that points to the start of the second word. -/
theorem rows_ptr (h : 0 < j) : (Wd.ptr s a b).den j = (Wd.cat a b).den j ++
    [link j (j + ((Wd.cat a b).den j).length),link (j + (a.den j).length) (j + ((Wd.cat a b).den j).length + 1)] := by
  rw [Wd.den,Wd.den]; simp [ptrStep,BOPath.Above.Product.capStep,link_eq h,link_eq (show 0 < j + (a.den j).length by omega)]

theorem den_pos (h : 3 < j) : ∀ e : Wd, 0 < (e.den j).length := by
  intro e
  induction e using Wd.rec (motive_1 := fun _ => True) (motive_2 := fun _ => True) generalizing j with
  | leaf | src | stub | row | big | eps | ins => trivial
  | one s => rw [rows_one]; exact step_pos h s
  | put s X => rw [rows_put h,List.length_append]; have := step_pos h s; omega
  | sm s X n => rw [rows_sm h,List.length_append]; have := step_pos h s; omega
  | cat a b p q => rw [rows_cat,List.length_append]; have := p h; omega
  | cap s a _ p => rw [rows_cap (by omega),List.length_append]; have := p h; omega
  | inn s a _ p => rw [rows_inn (by omega),List.length_append]; have := p h; omega
  | ptr s a b _ p q => rw [rows_ptr (by omega),List.length_append,rows_cat,List.length_append]; have := p h; omega
  | ovr s a X n _ p =>
    rw [Wd.den,BOPath.Above.Product.placed,List.length_append]; have := p h; omega
  | nst s a b c _ p => rw [Wd.den,nestS]; simp only [List.length_append]; have := p h; omega
  | hi s w N _ p => obtain ⟨Z,e⟩ := Wd.hi_ext s w N j; rw [e,List.length_append]; have := p h; omega
  | mk s w q v _ p => obtain ⟨Z,e⟩ := Wd.mk_ext s w q v j; rw [e,List.length_append]; have := p h; omega

/-- A word with a small block, placed over the start of the word. -/
theorem rows_ovr (h : 3 < j) : (Wd.ovr s a X n).den j = a.den j ++ place j (j + (a.den j).length) X := by
  rw [Wd.den,placed_eq _ _ h (den_pos h a)]
/-- Three words with starts i, k, m, and three rows that point to k, to i and to m. -/
theorem rows_nst (h : 0 < i) : (Wd.nst s a b c).den i =
    let k := i + (a.den i).length
    let m := k + (b.den k).length
    let l := m + (c.den m).length
    a.den i ++ b.den k ++ c.den m ++ [link k l,link i (l+1),link m (l+2)] := by
  rw [Wd.den]
  simp only [nestS,link_eq h,link_eq (show 0 < i + (a.den i).length by omega),
    link_eq (show 0 < i + (a.den i).length + (b.den (i + (a.den i).length)).length by omega),List.append_assoc]
  rfl

theorem rowsTo_eq (h : 0 < i) : ∀ n k, rowsTo i k n = links i k n
  | 0, _ => rfl
  | n+1, k => by rw [rowsTo,links,link_eq h,rowsTo_eq h n]

/-- A word with v+1 rows that point to a cut `m` of the word. -/
theorem rows_mk (h : (w.dS p).isSome = true) (m : 0 < w.mkpos p j) :
    (Wd.mk s w p v).den j = w.den j ++ links (w.mkpos p j) (j + (w.den j).length) (v+1) := by
  rw [Wd.den,if_pos h,rowsTo_eq m]

/-- The rows from the row number `k` on that point to the members of a list. -/
def pointTo : List ℕ → ℕ → Tape
  | [], _ => []
  | p::l, k => link p k :: pointTo l (k+1)

/-- The row numbers at which the first m parts of a word `cat a₀ (cat a₁ …)` begin. -/
def starts : Wd → ℕ → ℕ → List ℕ
  | _, 0, _ => []
  | .cat a b, m+1, j => j :: starts b m (j + (a.den j).length)
  | _, _+1, j => [j]

theorem pointTo_eq : ∀ (l : List ℕ) (k : ℕ), (∀ p ∈ l, 0 < p) → Gen.zr l k = pointTo l k
  | [], _, _ => rfl
  | p::l, k, h => by
    rw [Gen.zr,pointTo,link_eq (h p List.mem_cons_self),pointTo_eq l _ fun q m => h q (List.mem_cons_of_mem _ m)]

theorem starts_eq : ∀ (m : ℕ) (w : Wd) (j : ℕ), m ≤ w.wide → flA w.parts m j = starts w (m+1) j
  | 0, w, j, _ => by cases w <;> simp [flA,starts]
  | m+1, .cat a b, j, h => by
    have e : (fun j => (Wd.cat a b).parts (j+1)) = b.parts := by funext j; rw [Wd.parts]
    rw [flA,e,Wd.parts,starts,starts_eq m b _ (Nat.succ_le_succ_iff.mp h)]
  | m+1, .one _, _, h | m+1, .put _ _, _, h | m+1, .sm _ _ _, _, h | m+1, .cap _ _, _, h | m+1, .inn _ _, _, h | m+1, .ptr _ _ _, _, h
  | m+1, .ovr _ _ _ _, _, h | m+1, .nst _ _ _ _, _, h | m+1, .hi _ _ _, _, h | m+1, .mk _ _ _ _, _, h => absurd h (by simp [Wd.wide])

theorem starts_pos : ∀ (m : ℕ) (w : Wd) (j : ℕ), 0 < j → ∀ p ∈ starts w m j, 0 < p
  | 0, w, _, _, _, h => by cases w <;> simp [starts] at h
  | m+1, .cat a b, j, l, p, h => by
    rw [starts] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact l
    · exact starts_pos m b _ (by omega) p h
  | m+1, .one _, _, l, p, h | m+1, .put _ _, _, l, p, h | m+1, .sm _ _ _, _, l, p, h | m+1, .cap _ _, _, l, p, h | m+1, .inn _ _, _, l, p, h
  | m+1, .ptr _ _ _, _, l, p, h | m+1, .ovr _ _ _ _, _, l, p, h | m+1, .nst _ _ _ _, _, l, p, h | m+1, .hi _ _ _, _, l, p, h
  | m+1, .mk _ _ _ _, _, l, p, h => by simp [starts] at h; omega

/-- A word of at least N+3 parts, with N+3 rows: they point to the starts of the parts N+2, …, 1 in this order, and then to the start q of part N+3. -/
theorem rows_hi (h : 0 < j) (l : N+2 ≤ w.wide) : ∃ q, starts w (N+3) j = starts w (N+2) j ++ [q] ∧
    (Wd.hi s w N).den j = w.den j ++ pointTo ((starts w (N+2) j).reverse ++ [q]) (j + (w.den j).length) := by
  have a := starts_eq (N+1) w j (by omega)
  have b := starts_eq (N+2) w j l
  rw [flA_snoc,a] at b
  refine ⟨_,b.symm,?_⟩
  have q : 0 < stA w.parts (N+2) j := starts_pos (N+3) w j h _ (by rw [← b]; simp)
  have len : (starts w (N+2) j).length = N+2 := by rw [← a,flA_length]
  have snoc : ∀ (l : List ℕ) (q k : ℕ), pointTo (l ++ [q]) k = pointTo l k ++ [link q (k+l.length)] := by
    intro l
    induction l with
    | nil => intro q k; rfl
    | cons p l ih => intro q k; simp [pointTo,ih,Nat.add_comm,Nat.add_left_comm]
  rw [Wd.hi_den l,a,snoc,pointTo_eq _ _ (fun p m => starts_pos _ _ _ h p (List.mem_reverse.mp m)),link_eq q,List.length_reverse,len,
    List.append_assoc]

/-! ## Amounts -/

/-- The word `e` has the amount β for the description `D` of a block and the jump `k`. -/
def Amount (e : Wd) (D : Gen.Desc) (k : SKey) (β : O) : Prop := ∃ c, e.inc D k = some c ∧ cnfVal εF c = β

theorem sameK_self {k : Key} (g : KGood k) : sameK k k = true := by
  have e : ∀ {u : Expr}, GoodE u → cmpExpr u u = .eq := fun {u} h => by
    have q := cmpExpr_spec BOPath.Above.Product.epsilon_jump h.wf h.wf
    cases c : cmpExpr u u with
    | lt => rw [c] at q; exact absurd (show u.val εF < u.val εF from q) (lt_irrefl _)
    | eq => rfl
    | gt => rw [c] at q; exact absurd (show u.val εF < u.val εF from q) (lt_irrefl _)
  simp [sameK,e g.pos,e g.coef]

theorem absorb_self {k : SKey} (g : KGoodS k) (c : Cnf) : absorbS D k k c = some c := by
  cases k with
  | none => rfl
  | some k => rw [absorbS,absorb,if_pos (sameK_self g)]

theorem amount_good (ok : D.Ok) {k : SKey} (hk : s.key = some k) {c : Cnf} (h : a.inc D k = some c) : Good c := by
  obtain ⟨g,l⟩ := Sp.jumps s hk
  exact (Wd.spec a ok g l le_rfl D.rank_eps h).good

theorem amount_empty (c : Cnf) : c.isEmpty = true ↔ cnfVal εF c = 0 := by
  constructor
  · intro h; rw [List.isEmpty_iff.mp h]; rfl
  · intro h
    by_contra q
    exact (val_pos_ne q).ne' h

section
variable {k : SKey} (hk : s.key = some k)
include hk

/-- A jump alone has the amount 1. -/
theorem amount_one : Amount (.one s) D k β ↔ β = 1 := by
  have g := (Sp.jumps s hk).1
  have v : cnfVal εF [(none,(0:NONote))] = 1 := by
    change (ω:O)^((0:NONote).repr) + 0 = 1
    rw [show (0:NONote).repr = 0 from rfl,opow_zero,add_zero]
  simp only [Amount,Wd.inc,hk,Option.bind_some,absorb_self g]
  exact ⟨fun ⟨c,h,e⟩ => by obtain rfl := Option.some.inj h; exact e.symm.trans v,fun e => ⟨_,rfl,v.trans e.symm⟩⟩

/-- A jump with a letter has the rank of the letter as amount; the letter has the value of an expression as rank. -/
theorem amount_put : Amount (.put s t) D k β ↔ ∃ E u, t.desc = some E ∧ asExpr E = some u ∧ β = E.rank := by
  have g := (Sp.jumps s hk).1
  simp only [Amount,Wd.inc,hk,Option.bind_some,absorb_self g]
  constructor
  · rintro ⟨c,h,rfl⟩
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨E,hE,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain rfl := Option.some.inj h
    exact ⟨E,u,hE,hu,by rw [asExpr_some hu,pureD_rank,digit_val]⟩
  · rintro ⟨E,u,hE,hu,rfl⟩
    exact ⟨_,by rw [hE,Option.bind_some,hu]; rfl,by rw [asExpr_some hu,pureD_rank,digit_val]⟩

/-- A jump with a small block: the amount is the rank ω^f of the block, f < ε₀. -/
theorem amount_sm : Amount (.sm s X n) D k β ↔ ∃ f, smallG n X = some f ∧ β = ω^f.repr := by
  have g := (Sp.jumps s hk).1
  have v : ∀ f : NONote, cnfVal εF [(none,f)] = ω^f.repr := fun f => by
    change (ω:O)^f.repr + 0 = _
    rw [add_zero]
  simp only [Amount,Wd.inc,hk,Option.bind_some,absorb_self g]
  constructor
  · rintro ⟨c,h,rfl⟩
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact ⟨f,hf,v f⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,by rw [hf]; rfl,v f⟩

/-- Two words after each other: the sum. -/
theorem amount_cat (ok : D.Ok) : Amount (.cat a b) D k β ↔ ∃ x y, Amount a D k x ∧ Amount b D k y ∧ β = x+y := by
  simp only [Amount,Wd.inc]
  constructor
  · rintro ⟨c,h,rfl⟩
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,(amount_good ok hk hx).val_add (amount_good ok hk hy)⟩
  · rintro ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨cnfAdd x y,by rw [hx,hy]; rfl,(amount_good ok hk hx).val_add (amount_good ok hk hy)⟩

private theorem closed (ok : D.Ok) {e : Wd} {f : NONote} {q : Prop} [Decidable q]
    (h : e.inc D k = (a.inc D k).bind fun c => if c.isEmpty = true ∨ q then none else some (cnfMulPow c f)) :
    Amount e D k β ↔ ¬ q ∧ ∃ x, Amount a D k x ∧ x ≠ 0 ∧ β = x*ω^f.repr := by
  simp only [Amount,h]
  constructor
  · rintro ⟨c,h,rfl⟩
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain rfl := Option.some.inj h
    rw [not_or] at ne
    exact ⟨ne.2,_,⟨x,hx,rfl⟩,fun z => ne.1 ((amount_empty x).mpr z),(cnfMulPow_spec (amount_good ok hk hx).sorted f).2⟩
  · rintro ⟨nq,_,⟨x,hx,rfl⟩,nz,rfl⟩
    refine ⟨cnfMulPow x f,?_,(cnfMulPow_spec (amount_good ok hk hx).sorted f).2⟩
    rw [hx,Option.bind_some,if_neg]
    rintro (h|h)
    · exact nz ((amount_empty x).mp h)
    · exact nq h

/-- A closing row multiplies the amount by ω. -/
theorem amount_cap (ok : D.Ok) : Amount (.cap s a) D k β ↔ ∃ x, Amount a D k x ∧ x ≠ 0 ∧ β = x*ω := by
  have g := (Sp.jumps s hk).1
  have := closed (β:=β) hk ok (a:=a) (e:=.cap s a) (f:=nOne) (q:=False) (by simp only [Wd.inc,hk,Option.bind_some,absorb_self g,or_false])
  rw [nOne_repr,opow_one] at this
  simpa using this

/-- A closing row with a row that points to it: ω^ω. -/
theorem amount_inn (ok : D.Ok) : Amount (.inn s a) D k β ↔ ∃ x, Amount a D k x ∧ x ≠ 0 ∧ β = x*ω^(ω:O) := by
  have g := (Sp.jumps s hk).1
  have := closed (β:=β) hk ok (a:=a) (e:=.inn s a) (f:=omegaNote) (q:=False) (by simp only [Wd.inc,hk,Option.bind_some,absorb_self g,or_false])
  rw [omegaNote_repr] at this
  simpa using this

/-- A closing row with a row that points to the second word: ω^ω. -/
theorem amount_ptr (ok : D.Ok) : Amount (.ptr s a b) D k β ↔ ∃ x, Amount (.cat a b) D k x ∧ x ≠ 0 ∧ β = x*ω^(ω:O) := by
  have g := (Sp.jumps s hk).1
  have := closed (β:=β) hk ok (a:=.cat a b) (e:=.ptr s a b) (f:=omegaNote) (q:=False) (by
    simp only [Wd.inc,hk,Option.bind_some,absorb_self g,or_false]
    cases a.inc D k <;> cases b.inc D k <;> rfl)
  rw [omegaNote_repr] at this
  simpa using this

/-- A small block of rank ω^f > 1 over a word: ω^f. -/
theorem amount_ovr (ok : D.Ok) : Amount (.ovr s a X n) D k β ↔
    ∃ f, smallG n X = some f ∧ f ≠ 0 ∧ ∃ x, Amount a D k x ∧ x ≠ 0 ∧ β = x*ω^f.repr := by
  have g := (Sp.jumps s hk).1
  cases hf : smallG n X with
  | none =>
    simp only [reduceCtorEq,false_and,exists_false,iff_false]
    rintro ⟨c,h,_⟩
    simp only [Wd.inc,hk,hf,Option.bind_none,Option.bind_fun_none,reduceCtorEq] at h
  | some f =>
    have := closed (β:=β) hk ok (a:=a) (e:=.ovr s a X n) (f:=f) (q:=f=0) (by simp only [Wd.inc,hk,Option.bind_some,absorb_self g,hf])
    simpa using this

/-- Three words with rows to the second, the first and the third start: ω^(ω^ω). -/
theorem amount_nst (ok : D.Ok) : Amount (.nst s a b c) D k β ↔
    ∃ x, Amount (.cat (.cat a b) c) D k x ∧ x ≠ 0 ∧ β = x*ω^((ω:O)^(ω:O)) := by
  have g := (Sp.jumps s hk).1
  have := closed (β:=β) hk ok (a:=.cat (.cat a b) c) (e:=.nst s a b c) (f:=towNote) (q:=False) (by
    simp only [Wd.inc,hk,Option.bind_some,absorb_self g,or_false]
    cases a.inc D k <;> cases b.inc D k <;> cases c.inc D k <;> rfl)
  rw [towNote_repr] at this
  simpa using this

/-- N+3 rows to the starts of parts: ω to the N-fold power of ω over ω^ω. -/
theorem amount_hi (ok : D.Ok) : Amount (.hi s w N) D k β ↔ N+2 ≤ w.wide ∧ ∃ x, Amount w D k x ∧ x ≠ 0 ∧ β = x*ω^(twr N ((ω:O)^(ω:O))) := by
  have g := (Sp.jumps s hk).1
  have := closed (β:=β) hk ok (a:=w) (e:=.hi s w N) (f:=towN N) (q:=¬ N+2 ≤ w.wide) (by simp only [Wd.inc,hk,Option.bind_some,absorb_self g])
  rw [towN_repr,not_not] at this
  exact this

/-- v+1 rows to a cut that lies inside m+1 starts of closing rows and has r such rows already: ω to the m-fold power of ω over ω^(r+v+1). -/
theorem amount_mk (ok : D.Ok) : Amount (.mk s w p v) D k β ↔
    ∃ m r, w.dS p = some (m,r) ∧ ∃ x, Amount w D k x ∧ x ≠ 0 ∧ β = x*ω^(twr m ((ω:O)^((r+v+1 : ℕ):O))) := by
  have g := (Sp.jumps s hk).1
  cases hm : w.dS p with
  | none =>
    simp only [reduceCtorEq,false_and,exists_false,iff_false]
    rintro ⟨c,h,_⟩
    simp only [Wd.inc,hm,Option.bind_none,reduceCtorEq] at h
  | some m =>
    have := closed (β:=β) hk ok (a:=w) (e:=.mk s w p v) (f:=rpN m.1 (m.2+v)) (q:=False)
      (by simp only [Wd.inc,hk,hm,Option.bind_some,absorb_self g,or_false])
    rw [rpN_repr] at this
    obtain ⟨m,r⟩ := m
    simpa using this
end

/-! ## A part of a word in another jump -/

/-- w is at most the rank r of the block, or below p, or below q. -/
def Under (r p q w : O) : Prop := w ≤ r ∨ w < p ∨ w < q

/-- The value v of the expression in the first exponent v + f of the amount, if it has this form, is under r, p, q. -/
def LeadUnder (r p q : O) (c : Cnf) : Prop := ∀ u f l, c = (some u,f)::l → Under r p q (u.val εF)

theorem cmp_iff {u v : Expr} (g : GoodE u) (h : GoodE v) :
    (cmpExpr u v = .lt ↔ u.val εF < v.val εF) ∧ (cmpExpr u v = .eq ↔ u.val εF = v.val εF) := by
  have q := cmpExpr_spec BOPath.Above.Product.epsilon_jump g.wf h.wf
  cases c : cmpExpr u v with
  | lt => rw [c] at q; have q : u.val εF < v.val εF := q; simp [q,q.ne]
  | eq => rw [c] at q; have q : u.val εF = v.val εF := q; simp [q]
  | gt => rw [c] at q; have q : v.val εF < u.val εF := q; simp [q.ne',q.le]

theorem under_iff {u v w : Expr} (ok : D.Ok) (gu : GoodE u) (gv : GoodE v) (gw : GoodE w) :
    under D u v w = true ↔ Under D.rank (u.val εF) (v.val εF) (w.val εF) := by
  have q := cmpG_spec (pureD_ok gw) ok
  rw [pureD_rank] at q
  have e : (cmpG (pureD w) D != .gt) = true ↔ w.val εF ≤ D.rank := by
    cases c : cmpG (pureD w) D with
    | lt => rw [c] at q; exact iff_of_true rfl (show w.val εF < D.rank from q).le
    | eq => rw [c] at q; exact iff_of_true rfl (show w.val εF = D.rank from q).le
    | gt => rw [c] at q; exact iff_of_false (by decide) (not_le.mpr (show D.rank < w.val εF from q))
  rw [under,Bool.or_eq_true,Bool.or_eq_true,e,beq_iff_eq,beq_iff_eq,(cmp_iff gw gu).1,(cmp_iff gw gv).1,or_assoc]
  rfl

theorem lead_iff {u v : Expr} (ok : D.Ok) (gu : GoodE u) (gv : GoodE v) {c : Cnf} (gc : Good c) :
    lowLead D u v c = true ↔ LeadUnder D.rank (u.val εF) (v.val εF) c := by
  rcases c with _|⟨⟨_|w,f⟩,l⟩
  · exact iff_of_true rfl fun _ _ _ h => by cases h
  · exact iff_of_true rfl fun _ _ _ h => by cases h
  · have gw : GoodE w := ⟨gc.sorted.1.1,gc.clean.1,gc.fine _ _ List.mem_cons_self w rfl⟩
    rw [lowLead,under_iff ok gu gv gw]
    exact ⟨fun h _ _ _ e => by cases e; exact h,fun h => h _ _ _ rfl⟩

/-- A part for the ε-jump, in a word for the jump with number n, position u and coefficient v: it counts 0 or there is no amount. -/
theorem other_eps {n : ℕ} {u v : Expr} (ok : D.Ok) (g : KGood (n,u,v)) {c d : Cnf} (gc : Good c) :
    absorbS D (some (n,u,v)) none c = some d ↔ d = [] ∧ LeadUnder D.rank (u.val εF) (v.val εF) c := by
  rw [absorbS,← lead_iff ok g.pos g.coef gc]
  split_ifs with h
  · exact ⟨fun e => ⟨(Option.some.inj e).symm,h⟩,fun e => by rw [e.1]⟩
  · exact ⟨fun e => (nomatch e),fun e => absurd e.2 h⟩

/-- In a word for the ε-jump a part for any other jump gives no amount. -/
theorem other_none (k : Key) (c : Cnf) : absorbS D none (some k) c = none := rfl

/-- **A part for another jump** (n′,u′,v′): it counts 0 if this jump is lexicographically smaller and u′, v′ and the first exponent of its amount are
under the rank of the block, u and v. Otherwise there is no amount. -/
theorem other_ins {n n' : ℕ} {u v u' v' : Expr} (ok : D.Ok) (g : KGood (n,u,v)) (g' : KGood (n',u',v')) (ne : (n',u',v') ≠ (n,u,v))
    {c d : Cnf} (gc : Good c) : absorbS D (some (n,u,v)) (some (n',u',v')) c = some d ↔ d = [] ∧
      (n' < n ∨ n' = n ∧ (u'.val εF < u.val εF ∨ u'.val εF = u.val εF ∧ v'.val εF < v.val εF)) ∧
      Under D.rank (u.val εF) (v.val εF) (u'.val εF) ∧ Under D.rank (u.val εF) (v.val εF) (v'.val εF) ∧
      LeadUnder D.rank (u.val εF) (v.val εF) c := by
  have no : ¬ sameK (n,u,v) (n',u',v') = true := fun h => ne (sameK_eq g g' h)
  have low : lowOK D n u v n' u' v' c = true ↔
      (n' < n ∨ n' = n ∧ (u'.val εF < u.val εF ∨ u'.val εF = u.val εF ∧ v'.val εF < v.val εF)) ∧
      Under D.rank (u.val εF) (v.val εF) (u'.val εF) ∧ Under D.rank (u.val εF) (v.val εF) (v'.val εF) ∧
      LeadUnder D.rank (u.val εF) (v.val εF) c := by
    rw [lowOK]
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,under_iff ok g.pos g.coef g'.pos,
      under_iff ok g.pos g.coef g'.coef,lead_iff ok g.pos g.coef gc,(cmp_iff g'.pos g.pos).1,(cmp_iff g'.pos g.pos).2,
      (cmp_iff g'.coef g.coef).1]
  rw [absorbS,absorb,if_neg no,← low]
  split_ifs with h
  · exact ⟨fun e => ⟨(Option.some.inj e).symm,h⟩,fun e => by rw [e.1]⟩
  · exact ⟨fun e => (nomatch e),fun e => absurd e.2 h⟩

/-! ## Composites -/

/-- **The rows of a composite**: the base and the word; the same with a closing row; with a closing row and a row that points to it. -/
theorem rows_row (U : Tr) : (Tr.row o U s w).rows =
    let j := next U.rows
    let k := j + (w.den j).length
    match o with
    | .opn => U.rows ++ w.den j
    | .cls => U.rows ++ w.den j ++ [link j k]
    | .inn => U.rows ++ w.den j ++ [link j k,link k (k+1)] := by
  have p : 0 < next U.rows := by rw [next_len]; omega
  rw [Tr.rows,← next_eq]
  have e : ∀ S : Tape, BOPath.Above.Product.slot (U.rows ++ S) = next U.rows + S.length := fun S => by
    rw [← next_eq,next_len,next_len,List.length_append]; omega
  cases o with
  | opn => rfl
  | cls => simp only [opRows,BOPath.Above.Product.closeAt,← next_eq U.rows,e,link_eq p]
  | inn =>
    simp only [opRows,BOPath.Above.Product.closeAt,e,← next_eq U.rows,link_eq p,List.append_assoc]
    rw [link_eq (by omega)]
    simp [Nat.add_assoc]

/-- The composite without a word: the rows (3,4,j,j+1), then a row that points to j, then a row that points to this one. -/
theorem rows_stub (U : Tr) : (Tr.stub U).rows =
    let j := next U.rows
    U.rows ++ [([3,4,j,j+1],1),link j (j+1),link (j+1) (j+2)] := by
  have p : 0 < next U.rows := by rw [next_len]; omega
  have e : ∀ S : Tape, BOPath.Above.Product.slot (U.rows ++ S) = next U.rows + S.length := fun S => by
    rw [← next_eq,next_len,next_len,List.length_append]; omega
  rw [Tr.rows]
  simp only [innRows,BOPath.Above.Product.closeAt,e,← next_eq U.rows,link_eq p,List.append_assoc]
  simp [link_eq,BOGainMultiplication.stub]

/-- **When a composite has a description, and its rank.** Let D be the description of the base, k the jump, G its function, c the amount of the word
and o the least index with G(o) > rank D. The rank is G(o + c), G(o + c·ω) or G(o + c·ω^ω). -/
theorem row_rank {U : Tr} (h : (Tr.row o U s w).desc = some E) : ∃ D k β, U.desc = some D ∧ s.key = some k ∧ Amount w D k β ∧ β ≠ 0 ∧
    E.rank = fnS k (offset (fnS k) D.rank + opAdd o β) := by
  have r := Tr.reads _ h
  rw [Tr.desc] at h
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  next no =>
  have ru := Tr.reads U hD
  obtain ⟨g,jl⟩ := Sp.jumps s hk
  have ww := Wd.spec w ru.ok g jl le_rfl D.rank_eps hc
  have ne : c.isEmpty ≠ true := fun e => by unfold finS at h; rw [if_pos e] at h; cases h
  obtain ⟨d,hd⟩ : ∃ d, opAmt o c = some d := by
    unfold finS at h
    rw [if_neg ne] at h
    cases k with
    | none => obtain ⟨d,hd,_⟩ := Option.map_eq_some_iff.mp h; exact ⟨d,hd⟩
    | some k => obtain ⟨d,hd,_⟩ := Option.bind_eq_some_iff.mp h; exact ⟨d,hd⟩
  have b := word_row jl ww ru.block ru.len (fun ho => by
    cases f : w.fin k with
    | true => rfl
    | false => exact absurd ⟨ho,f⟩ no) ne hd
  rw [Tr.rows] at r
  refine ⟨D,k,_,hD,hk,⟨c,hc,rfl⟩,fun z => ne ((amount_empty c).mpr z),?_⟩
  rw [← (opAmt_spec hd ww.good (val_pos_ne ne)).2.2.2]
  exact Raw.hasRankRaw_unique r.block.rank b.rank

/-- The function of a jump: a ↦ ε_a for the ε-jump, and F_n[p,q] for the jump with number n, where p and q are the ranks of position and coefficient. -/
theorem function_eps : fnS none = fun a => ε_ a := rfl
theorem function_ins (n : ℕ) (u v : Expr) : fnS (some (n,u,v)) = level (u.val εF) (stage εF n) (v.val εF) := rfl

/-- **When a composite has a description.** The base has a description, the jump is defined, and the word has an amount c ≠ 0. Without closing row
the last part of the word has the jump of the composite, and c has no summand 1. For a jump with number n the numbers in its position, in
its coefficient and in the added sum d (c, c·ω or c·ω^ω) are at least n. -/
theorem row_isSome {U : Tr} : (Tr.row o U s w).desc.isSome = true ↔ ∃ D k c d, U.desc = some D ∧ s.key = some k ∧ w.inc D k = some c ∧
    c.isEmpty ≠ true ∧ (o = .opn → w.fin k = true) ∧ opAmt o c = some d ∧
    ∀ n u v, k = some (n,u,v) → fineB n u = true ∧ fineB n v = true ∧ fineSumB n d = true := by
  constructor
  · intro h
    obtain ⟨E,h⟩ := Option.isSome_iff_exists.mp h
    rw [Tr.desc] at h
    obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next no =>
    have fi : o = .opn → w.fin k = true := fun e => by
      cases f : w.fin k with
      | true => rfl
      | false => exact absurd ⟨e,f⟩ no
    unfold finS at h
    split at h
    · cases h
    next ne =>
    cases k with
    | none =>
      obtain ⟨d,hd,_⟩ := Option.map_eq_some_iff.mp h
      exact ⟨D,_,c,d,hD,hk,hc,ne,fi,hd,fun _ _ _ e => by cases e⟩
    | some k =>
      obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · next q =>
        refine ⟨D,_,c,d,hD,hk,hc,ne,fi,hd,fun n u v e => ?_⟩
        cases e
        simpa [and_assoc] using q
      · cases h
  · rintro ⟨D,k,c,d,hD,hk,hc,ne,fi,hd,q⟩
    rw [Tr.desc,hD,Option.bind_some,hk,Option.bind_some,hc,Option.bind_some,if_neg (fun e => by rw [fi e.1] at e; exact absurd e.2 (by decide))]
    unfold finS
    rw [if_neg ne]
    cases k with
    | none => simp [hd]
    | some k =>
      obtain ⟨a,b,e⟩ := q _ _ _ rfl
      simp [finish,hd,a,b,e]

/-- The blocks of the class are the lists of rows of the trees with a description. -/
theorem block_iff : TreeBase U ↔ ∃ t : Tr, t.rows = U ∧ t.desc.isSome = true := Iff.rfl

/-- **The program on the recursive class, in plain terms.** It answers exactly on the blocks of the class, and the rank of its answer is the only
rank of the tape "stem and block". -/
theorem class_answer : (TreeBase U ↔ (descT U).isSome = true) ∧
    ∀ D, descT U = some D → Valid (stem ++ U) ∧ ∀ x, PlainRank (stem ++ U) x ↔ x = D.rank := by
  refine ⟨(Main.class_decided U).symm,fun D h => ?_⟩
  have v : Valid (stem ++ U) := valid_iff.mpr (by rw [stem_eq]; exact (descT_sound h).block.root.valid)
  refine ⟨v,fun x => ?_⟩
  rw [plainRank_iff v,stem_eq]
  exact ⟨fun a => Raw.hasRankRaw_unique a (Main.class_rank h),fun a => a ▸ Main.class_rank h⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.step_ins
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.rows_put
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.rows_cat
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.rows_cap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.rows_inn
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.rows_ptr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.rows_ovr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.rows_nst
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.rows_hi
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.rows_mk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.rows_row
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.rows_stub
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.amount_one
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.amount_put
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.amount_sm
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.amount_cat
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.amount_cap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.amount_inn
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.amount_ptr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.amount_ovr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.amount_nst
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.amount_hi
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.amount_mk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.other_eps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.other_ins
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.row_isSome
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.row_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.class_answer

import LogicUnity.CrossRepo.RoadCrossRootPureRed

/-!
# CROSS-ROOT: the last word of a tree with given rows

`Tape`: decidable conditions on a row list that starts with the seed and an ε-step. `tape_row`: every described tree with such rows
is an open row over the seed, or over a larger base with a closed word; the last word stands after the seed and has an amount.
`same_amt`: the step and the amount of a word do not depend on the base.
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
open BOGainMultiplication (stub)
variable {D N H : Desc} {c d : Cnf} {k k' : SKey} {e : Wd} {s : Sp} {T U V S S' : Pat} {j m n p i : ℕ}

/-- Row number `i`. -/
def rowAt (T : Pat) (i : ℕ) : Row × ℕ := T.getD i ([],0)

/-- `S` stands in `T` from row `m` on. -/
def Stand (T : Pat) (m : ℕ) (S : Pat) : Prop := S <+: T.drop m

theorem Stand.left (h : Stand T m (S ++ S')) : Stand T m S := (List.prefix_append S S').trans h
theorem Stand.right (h : Stand T m (S ++ S')) : Stand T (m+S.length) S' := by
  obtain ⟨R,e⟩ := h
  refine ⟨R,?_⟩
  rw [← List.drop_drop,← e,List.append_assoc,List.drop_left]
theorem Stand.len (h : Stand T m S) (l : 0 < S.length) : m+S.length ≤ T.length := by
  have q := h.length_le
  rw [List.length_drop] at q
  omega
theorem Stand.get (h : Stand T m S) (l : i < S.length) : S[i] = rowAt T (m+i) := by
  obtain ⟨R,e⟩ := h
  have q : (S ++ R)[i]? = (T.drop m)[i]? := by rw [e]
  rw [List.getElem?_append_left l,List.getElem?_drop,List.getElem?_eq_getElem l] at q
  rw [rowAt,List.getD_eq_getElem?_getD,← q]; rfl
theorem Stand.mem (h : Stand T m S) (l : m ≤ i) (l' : i < m+S.length) : rowAt T i ∈ S := by
  have q := h.get (i:=i-m) (by omega)
  rw [show m+(i-m) = i by omega] at q
  rw [← q]; exact List.getElem_mem _
theorem Stand.node {r : Row × ℕ} (h : Stand T m [r]) : rowAt T m = r := (h.get (i:=0) Nat.one_pos).symm
theorem Stand.all (h : S = T.drop m) : Stand T m S := ⟨[],by rw [h,List.append_nil]⟩

theorem word_st (h : e.inc D k = some c) (g : 0 < m) (a : Stand T m (e.den (m+4))) : OpenRow (rowAt T m) := by
  obtain ⟨R,q⟩ := (word_seg h).head (m+4) (by omega)
  have t := a.get (e.pos (m+4))
  simp only [q,List.getElem_cons_zero,Nat.add_zero] at t
  rw [← t]; exact ⟨by simp [stub],rfl⟩

theorem single_st {F : ℕ → Pat} (h : OneOpen F) (g : 0 < m) (a : Stand T m (F (m+4))) (l : m < i)
    (l' : i < m+(F (m+4)).length) : ¬ OpenRow (rowAt T i) := by
  obtain ⟨R,e,q⟩ := h (m+4) (by omega)
  have t := a.get (i:=i-m) (by omega)
  rw [show m+(i-m) = i by omega] at t
  rw [← t]
  obtain ⟨n,hn⟩ : ∃ n, i-m = n+1 := ⟨i-m-1,by omega⟩
  simp only [e,hn,List.getElem_cons_succ]
  exact q _ (List.getElem_mem _)

/-- The rows of a letter over a word. -/
theorem letter_ref {X : Pat} (g : 0 < m) (hS : 0 < S.length)
    (a : Stand T (m+S.length) (relabel (m+4-3) (m+4-4+S.length) X)) (l : m+S.length ≤ i)
    (l' : i < m+S.length+X.length) : ¬ OpenRow (rowAt T i) ∧ ∀ y ∈ (rowAt T i).1, y < 3 ∨ y = m+4 ∨ m+S.length+4 ≤ y := by
  have t := a.mem (i:=i) l (by rw [relabel_len]; exact l')
  exact ⟨relabel_st (by omega) hS t,fun y hy => by
    have := relabel_ref (by omega) hS t hy
    omega⟩

theorem rows_cut {a p n : ℕ} (h : Stand T m (rowsTo a p n)) (l : m ≤ i) (l' : i < m+n) : rowAt T i = nodeRow a (p+(i-m)) := by
  induction n generalizing m p with
  | zero => omega
  | succ n ih =>
    rw [rowsTo,← List.singleton_append] at h
    rcases Nat.eq_or_lt_of_le l with rfl|l
    · rw [h.left.node,Nat.sub_self]; rfl
    · rw [ih h.right (by simpa using l) (by simp; omega)]
      congr 1; simp; omega

/-! ## The conditions -/

/-- A row between `m` and `n` refers to a start before `m`, after the seed step. -/
def Bad (T : Pat) (n m : ℕ) : Prop := ∃ i < n, m ≤ i ∧ ∃ y ∈ (rowAt T i).1, 5 ≤ y ∧ y < m+4
instance : Decidable (Bad T n m) := inferInstanceAs (Decidable (∃ i < n, _ ∧ _))

structure Tape (T : Pat) (n p : ℕ) : Prop where
  len : T.length = n+1
  last : rowAt T n = nodeRow p (n+4)
  far : 11 < p ∧ p+1 < n+4
  one : T.take 1 = [nodeRow 3 4]
  five : T.take 5 = factorRows
  seven : T.take 7 = factorRows ++ epsStep 9
  back : rowAt T 7 ≠ back 9 11
  st : ∀ m < n+1, OpenRow (rowAt T m) → (m = 1 ∨ m = 5 ∨ m = 7) ∨ Bad T n m
  low : ¬ OpenRow (rowAt T (p-4)) ∨ Bad T n (p-4)

theorem bad_no (h : e.inc D k = some c) (g : 0 < m) (a : Stand T m (e.den (m+4))) (l : n ≤ m+(e.den (m+4)).length) :
    ¬ Bad T n m := by
  rintro ⟨i,l1,l2,y,hy,y5,ym⟩
  have := word_ref h (j:=m+4) (by omega) (a.mem l2 (by omega)) hy
  omega

theorem Tape.last_of (τ : Tape T n p) {A : Pat} {r : Row × ℕ} (h : A ++ [r] = T) : A.length = n ∧ r = nodeRow p (n+4) := by
  have l := congrArg List.length h
  rw [τ.len,List.length_append,List.length_singleton] at l
  have l : A.length = n := by omega
  refine ⟨l,?_⟩
  rw [← τ.last,rowAt,← h,List.getD_eq_getElem?_getD,← l]
  simp

theorem Tape.head (τ : Tape T n p) : ¬ Head T := by
  rintro (h|⟨R,h⟩)
  · have l := congrArg List.length h
    rw [τ.len] at l
    have : factorRows.length = 5 := rfl
    have := τ.far
    omega
  · refine τ.back ?_
    rw [rowAt,h]; rfl

/-- The last operation is open, over the seed. -/
theorem Tape.op (τ : Tape T n p) (o : Op) (rU : Reads U D) (h : e.inc N k = some c)
    (q : opRows o U (e.den (slot U)) = T) : o = .opn ∧ U = factorRows := by
  have lU := rU.len
  have fr := τ.far
  have cov : Stand T U.length (e.den (U.length+4)) := by
    rw [← slot_len]
    cases o with
    | opn => exact ⟨[],by rw [← q,opRows,List.drop_left,List.append_nil]⟩
    | cls => exact ⟨_,by rw [← q,opRows,closeAt,List.append_assoc,List.drop_left]⟩
    | inn => exact ⟨_,by rw [← q,opRows,closeAt,List.append_assoc,List.append_assoc,List.drop_left]⟩
  have pe := e.pos (U.length+4)
  cases o with
  | cls =>
    exfalso
    rw [opRows,closeAt] at q
    obtain ⟨l,r⟩ := τ.last_of q
    have r := (node_inj (by rw [slot_len]; omega) (by omega) r).1
    rw [slot_len] at r
    rw [List.length_append,slot_len] at l
    have w := τ.low
    rw [show p-4 = U.length by omega] at w
    exact w.elim (fun w => w (word_st h lU cov)) (bad_no h lU cov (by omega))
  | inn =>
    exfalso
    rw [opRows,closeAt] at q
    obtain ⟨l,r⟩ := τ.last_of q
    have r := (node_inj (by rw [slot_len]; omega) (by omega) r).1
    rw [slot_len,List.length_append] at r
    rw [List.length_append,List.length_append,List.length_singleton] at l
    omega
  | opn =>
    refine ⟨rfl,?_⟩
    rw [opRows,slot_len] at q
    have l := congrArg List.length q
    rw [τ.len,List.length_append] at l
    have t : U = T.take U.length := by rw [← q,List.take_left]
    rcases τ.st _ (by omega) (word_st h lU cov) with (z|z|z)|z
    · rw [z,τ.one] at t; exact (no_unit (t ▸ rU)).elim
    · rw [z,τ.five] at t; exact t
    · rw [z,τ.seven] at t; exact (no_next (t ▸ rU)).elim
    · exact (bad_no h lU cov (by omega) z).elim

/-- The word of the last row, if there is one. -/
def Tr.word : Tr → Option Wd
  | .row _ _ _ w => some w
  | .big _ _ _ _ w => some w
  | _ => none

theorem Tr.word_uses {S : Con → Prop} {t : Tr} (h : t.Built S) (w : t.word = some e) : e.Uses S := by
  cases t with
  | row o U s w' => cases w; rw [Tr.Built] at h; exact Wd.uses_of_in _ h.2.2
  | big o U X s w' => cases w; rw [Tr.Built] at h; exact Wd.uses_of_in _ h.2.2.2
  | _ => cases w

/-- The last word: its rows, its base, its step and its amount. -/
structure LastRow (T : Pat) (e : Wd) : Prop where
  den : e.den 9 = T.drop 5
  amt : ∃ (V : Pat) (M : Desc) (s : Sp) (k : SKey) (c : Cnf), Reads V M ∧ s.key = some k ∧ e.inc M k = some c ∧
    c.isEmpty ≠ true ∧ (M = pureD .seed ∨ e.shut = true)

def IsIdx (o : Option Desc) : Bool := match o with
  | some (.idx _) => true
  | _ => false

theorem finS_ne {o : Op} (h : finS o k D c = some H) : c.isEmpty ≠ true := fun q => by
  unfold finS at h; rw [if_pos q] at h; cases h

theorem tape_row (τ : Tape T n p) {X : Tr} (hX : IsIdx X.desc = true) (rX : X.rows = T) (t : Tr)
    (h : t.desc.isSome = true) (q : t.rows = T) : ∃ w, t.word = some w ∧ LastRow T w := by
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
  have drop : ∀ {A : Pat}, factorRows ++ A = T → A = T.drop 5 := fun h => by rw [← h]; rfl
  cases t with
  | leaf U n =>
    exfalso
    rw [Tr.rows] at q
    subst q
    cases y : X.desc with
    | none => rw [y] at hX; cases hX
    | some H =>
    have e := (rX ▸ X.reads y : Reads U H).unique (Tr.reads _ h)
    subst e
    rw [y] at hX
    rw [Tr.desc,leafG] at h
    cases x : describe (epsStep 5) (stem ++ U) with
    | some w => exact τ.head (describe_head (Option.isSome_iff_exists.mpr ⟨w,x⟩))
    | none =>
      rw [x] at h
      rw [Option.map_none,Option.orElse_none] at h
      obtain ⟨A,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain rfl := Option.some.inj h
        cases hX
      · cases h
  | src s =>
    exfalso
    rw [Tr.desc] at h
    split at h
    next l => rw [Tr.rows] at q; exact τ.head (q ▸ src_head s l)
    next => cases h
  | stub U =>
    exfalso
    have fr := τ.far
    rw [Tr.rows,innRows,closeAt] at q
    obtain ⟨l,r⟩ := τ.last_of q
    have r := (node_inj (by rw [slot_len]; omega) (by omega) r).1
    simp only [slot_len,List.length_append,List.length_singleton] at r l
    omega
  | row o U s w =>
    rw [Tr.desc] at h
    obtain ⟨E,hU,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Tr.rows] at q
    obtain ⟨rfl,u⟩ := τ.op o (U.reads hU) hc q
    obtain rfl := (u ▸ U.reads hU : Reads factorRows E).unique (sd.reads sd_desc)
    rw [u,opRows] at q
    split at h
    · cases h
    exact ⟨w,rfl,drop q,_,_,s,k,c,U.reads hU,hk,hc,finS_ne h,.inl rfl⟩
  | big o U X s w =>
    rw [Tr.desc] at h
    obtain ⟨E,hU,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Tr.rows] at q
    obtain ⟨rfl,u⟩ := τ.op o (U.reads hU) hc q
    split at h
    next v =>
      rw [u,opRows] at q
      exact ⟨w,rfl,drop q,_,_,s,k,c,(part_good hx).2,hk,hc,finS_ne h,.inr (v.1.resolve_left (fun n => n rfl)).1⟩
    next => cases h

/-! ## The step and the amount do not depend on the base -/

theorem amt_up (r : Reads V D) (hs : s.key = some k) (h : e.inc D k = some c) :
    ∀ {U : Pat} {N : Desc}, Reads U N → D.rank ≤ N.rank → Bounds N e.trees →
      e.inc N k = some c ∧ UpOK N (e.inc N) k c := fun rN le b => by
  have h' := inc_mono r.ok rN.ok le e h
  exact ⟨h',inc_up e (s.jumps hs).1 h' (inc_low e h' b)⟩

theorem same_amt {e' : Wd} {s' : Sp} {D' : Desc} {V' : Pat} {c' : Cnf} (r : Reads V D) (r' : Reads V' D')
    (hs : s.key = some k) (hs' : s'.key = some k') (h : e.inc D k = some c) (h' : e'.inc D' k' = some c')
    (ne : c.isEmpty ≠ true) (ne' : c'.isEmpty ≠ true) (g : 4 < j) (same : e.den j = e'.den j) : k = k' ∧ c = c' := by
  obtain ⟨U0,N0,r0,b0⟩ : ∃ U N, Reads U N ∧ D.rank ≤ N.rank ∧ D'.rank ≤ N.rank := by
    rcases le_total D.rank D'.rank with q|q
    · exact ⟨_,_,r',q,le_rfl⟩
    · exact ⟨_,_,r,le_rfl,q⟩
  obtain ⟨U,N,rN,le,b⟩ := big_base r0 (e.trees ++ e'.trees)
  obtain ⟨i,u⟩ := amt_up r hs h rN (b0.1.trans le) fun X m => b X (List.mem_append_left _ m)
  obtain ⟨i',u'⟩ := amt_up r' hs' h' rN (b0.2.trans le) fun X m => b X (List.mem_append_right _ m)
  have at' : AtT N.rank j := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ j from g)
    exact at_all rN x
  obtain ⟨gk,jl⟩ := s.jumps hs
  obtain ⟨gk',jl'⟩ := s'.jumps hs'
  rcases key_tri gk gk' with q|q|q
  · have t := Wd.inc_unique rN.ok gk' jl' at' i' (u.up _ gk' q) same
    exact absurd (by rw [← t]; rfl) ne'
  · subst q
    exact ⟨rfl,Wd.inc_unique rN.ok gk jl at' i' i same⟩
  · have t := Wd.inc_unique rN.ok gk jl at' i (u'.up _ gk q) same.symm
    exact absurd (by rw [← t]; rfl) ne

/-! ## Words that end with rows to a cut or to a closing -/

theorem dep_uses {S : Con → Prop} : ∀ (e : Wd) (q : List Dir) (o : Bool) {d : ℕ}, e.dep q o = some d → e.Uses S → S .cat
  | .cat _ _, _, _, _, _, u => u.1
  | .cap _ a, .c::q, _, _, h, u => by
    rw [Wd.dep] at h
    obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp h
    exact dep_uses a q true h u.2
  | .cap _ _, [], _, _, h, _ => by simp [Wd.dep] at h
  | .cap _ _, .l::_, _, _, h, _ => by simp [Wd.dep] at h
  | .cap _ _, .r::_, _, _, h, _ => by simp [Wd.dep] at h
  | .cap _ _, .s::_, _, _, h, _ => by simp [Wd.dep] at h
  | .one _, _, _, _, h, _ => by simp [Wd.dep] at h
  | .put _ _, _, _, _, h, _ => by simp [Wd.dep] at h
  | .sm _ _ _, _, _, _, h, _ => by simp [Wd.dep] at h
  | .inn _ _, _, _, _, h, _ => by simp [Wd.dep] at h
  | .ptr _ _ _, _, _, _, h, _ => by simp [Wd.dep] at h
  | .ovr _ _ _ _, _, _, _, h, _ => by simp [Wd.dep] at h
  | .nst _ _ _ _, _, _, _, h, _ => by simp [Wd.dep] at h
  | .hi _ _ _, _, _, _, h, _ => by simp [Wd.dep] at h
  | .mk _ _ _ _, _, _, _, h, _ => by simp [Wd.dep] at h

theorem dS_uses {S : Con → Prop} : ∀ (e : Wd) (q : List Dir) {t : ℕ × ℕ}, e.dS q = some t → e.Uses S → S .cap ∧ S .cat
  | .cat a _, .l::q, _, h, u => by rw [Wd.dS] at h; exact dS_uses a q h u.2.1
  | .cap _ a, .c::q, _, h, u => by
    rcases Wd.dS_cap.mp h with ⟨h,_⟩|h
    · exact ⟨u.1,dep_uses a q true h u.2⟩
    · exact dS_uses a q h u.2
  | .mk _ w q v, [.s], _, h, u => by
    rw [Wd.dS] at h
    obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp h
    exact dS_uses w q h u.2
  | .cat _ _, [], _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, .r::_, _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, .c::_, _, h, _ => by simp [Wd.dS] at h
  | .cat _ _, .s::_, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, [], _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, .l::_, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, .r::_, _, h, _ => by simp [Wd.dS] at h
  | .cap _ _, .s::_, _, h, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, [], _, h, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .l::_, _, h, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .r::_, _, h, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .c::_, _, h, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .s::_::_, _, h, _ => by simp [Wd.dS] at h
  | .one _, _, _, h, _ => by simp [Wd.dS] at h
  | .put _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .sm _ _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .inn _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .ptr _ _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .ovr _ _ _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .nst _ _ _ _, _, _, h, _ => by simp [Wd.dS] at h
  | .hi _ _ _, _, _, h, _ => by simp [Wd.dS] at h

/-- The last two rows refer to starts after 11, and there is an opening row after 7 and before them. -/
structure EndTape (T : Pat) (n p : ℕ) : Prop extends Tape T n p where
  prev : ∃ p', 11 < p' ∧ rowAt T (n-1) = nodeRow p' (n+3)
  third : ∃ m3, 7 < m3 ∧ m3 < n-1 ∧ OpenRow (rowAt T m3)

theorem Stand.end_of (τ : Tape T n p) {A : Pat} {r : Row × ℕ} (h : A ++ [r] = T.drop m) (l : m ≤ n) :
    m+A.length = n ∧ r = nodeRow p (n+4) := by
  have q : (T.take m ++ A) ++ [r] = T := by rw [List.append_assoc,h,List.take_append_drop]
  obtain ⟨a,b⟩ := τ.last_of q
  rw [List.length_append,List.length_take,τ.len] at a
  exact ⟨by omega,b⟩

theorem EndTape.prev_no (τ : EndTape T n p) (l : m = 5 ∨ m = 7) {A : Pat} {x y : ℕ} {r : Row × ℕ}
    (h : A ++ [nodeRow x y] ++ [r] = T.drop m) (hx : x = m+4) : False := by
  obtain ⟨m3,a3,b3,_⟩ := τ.third
  obtain ⟨p',l',e⟩ := τ.prev
  have a := (Stand.end_of τ.toTape h (by omega)).1
  rw [List.length_append,List.length_singleton] at a
  have b := (Stand.all h).left.right.node
  rw [show m+A.length = n-1 by omega,e] at b
  have := (node_inj (by omega) (by omega) b).1
  omega

/-- What stands at the end: a letter over a word, or rows to a cut. -/
theorem EndTape.core (τ : EndTape T n p) {S : Con → Prop} : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf} {m : ℕ}, m = 5 ∨ m = 7 →
    e.inc D k = some c → e.den (m+4) = T.drop m → e.Uses S →
    (S .ovr ∧ ∃ i ≤ n, m < i ∧ ∀ x, i ≤ x → x ≤ n → ¬ OpenRow (rowAt T x) ∧
      ∀ y ∈ (rowAt T x).1, y < 3 ∨ y ≤ 11 ∨ i+4 ≤ y) ∨
    (S .mk ∧ S .cap ∧ S .cat ∧ ∃ i ≤ n, p-4 < i ∧ ∃ y ∈ (rowAt T i).1, 5 ≤ y ∧ y < p)
  | .cat x y, D, k, c, m, hm, h, q, u => by
    rw [Wd.inc] at h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.den,two] at q
    have b := (Stand.all q).right
    have px := x.pos (m+4)
    have py := y.pos (m+4+(x.den (m+4)).length)
    rw [show m+4+(x.den (m+4)).length = m+(x.den (m+4)).length+4 by omega] at b py q
    have l := congrArg List.length q
    rw [List.length_drop,τ.len,List.length_append] at l
    have z : m+(x.den (m+4)).length = 7 := by
      rcases τ.st _ (by omega) (word_st hy (by omega) b) with (z|z|z)|z
      · omega
      · omega
      · exact z
      · exact (bad_no hy (by omega) b (by omega) z).elim
    have q' : y.den (m+(x.den (m+4)).length+4) = T.drop (m+(x.den (m+4)).length) := by
      rw [← List.drop_drop,← q,List.drop_left]
    rw [z] at q'
    rcases EndTape.core τ y (.inr rfl) hy q' u.2.2 with ⟨a,i,l1,l2,l3⟩|a
    · exact .inl ⟨a,i,l1,by omega,l3⟩
    · exact .inr a
  | .cap s x, D, k, c, m, hm, h, q, u => by
    exfalso
    obtain ⟨m3,a3,b3,_⟩ := τ.third
    rw [Wd.den,capStep] at q
    have b := (Stand.end_of τ.toTape q (by omega)).2
    have := (node_inj (by omega) (by have := τ.far; omega) b).1
    have := τ.far; omega
  | .inn s x, D, k, c, m, hm, h, q, u => by
    exfalso
    obtain ⟨m3,a3,b3,_⟩ := τ.third
    rw [Wd.den,innStep,capStep] at q
    obtain ⟨a,b⟩ := Stand.end_of τ.toTape q (by omega)
    rw [List.length_append,List.length_singleton] at a
    have := (node_inj (by omega) (by have := τ.far; omega) b).1
    have := τ.far; omega
  | .ptr s x y, D, k, c, m, hm, h, q, u => by
    rw [Wd.den,ptrStep,capStep] at q
    exact (τ.prev_no hm q rfl).elim
  | .nst s x y z, D, k, c, m, hm, h, q, u => by
    rw [Wd.den,nestS] at q
    simp only [← List.append_assoc] at q
    exact (τ.prev_no hm q rfl).elim
  | .hi s w N, D, k, c, m, hm, h, q, u => by
    have sm := inc_san_all _ h
    rw [Wd.San] at sm
    have f : ∃ B, (flA w.parts (N+1) (m+4)).reverse = B ++ [m+4] := ⟨_,by rw [flA,List.reverse_cons]⟩
    obtain ⟨B,f⟩ := f
    rw [Wd.hi_den sm.1,f,zr_snoc] at q
    simp only [← List.append_assoc] at q
    exact (τ.prev_no hm q rfl).elim
  | .ovr s x X n', D, k, c, m, hm, h, q, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have lX := letter_pos hf (not_or.mp ne).2
    rw [Wd.den,Product.placed] at q
    have l := congrArg List.length q
    have px := x.pos (m+4)
    rw [List.length_drop,τ.len,List.length_append,relabel_len] at l
    refine .inl ⟨u.1,m+(x.den (m+4)).length,by omega,by omega,fun i l1 l2 => ?_⟩
    obtain ⟨a,b⟩ := letter_ref (i:=i) (by omega) px (Stand.all q).right l1 (by omega)
    exact ⟨a,fun y hy => by have := b y hy; omega⟩
  | .mk s w r v, D, k, c, m, hm, h, q, u => by
    rw [Wd.inc] at h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.mk_den ht] at q
    have l := congrArg List.length q
    have pw := w.pos (m+4)
    rw [List.length_drop,τ.len,List.length_append,rowsTo_length] at l
    obtain ⟨u1,i,li,mi,y,hy,y5,yl⟩ := mkpos_dS w r (m+4) (by omega) ht
    have r' := rows_cut (i:=n) (Stand.all q).right (by omega) (by omega)
    rw [τ.last] at r'
    have cu := (node_inj (by have := τ.far; omega) (by omega) r').1
    rw [(Stand.all q).left.get li] at hy
    obtain ⟨a,b⟩ := dS_uses w r ht u.2
    exact .inr ⟨u.1,a,b,m+i,by omega,by omega,y,hy,y5,by omega⟩
  | .one s, D, k, c, m, hm, h, q, u => by
    exfalso
    obtain ⟨m3,a3,b3,c3⟩ := τ.third
    have l := congrArg List.length q
    rw [List.length_drop,τ.len] at l
    exact single_st s.single (by omega) (Stand.all q) (i:=m3) (by omega) (by rw [Wd.den] at l; omega) c3
  | .put s X, D, k, c, m, hm, h, q, u => by
    exfalso
    obtain ⟨m3,a3,b3,c3⟩ := τ.third
    have l := congrArg List.length q
    rw [List.length_drop,τ.len] at l
    exact single_st (s.single.placed _) (by omega) (Stand.all q) (i:=m3) (by omega) (by rw [Wd.den] at l; omega) c3
  | .sm s X n', D, k, c, m, hm, h, q, u => by
    exfalso
    obtain ⟨m3,a3,b3,c3⟩ := τ.third
    have l := congrArg List.length q
    rw [List.length_drop,τ.len] at l
    exact single_st (s.single.placed _) (by omega) (Stand.all q) (i:=m3) (by omega) (by rw [Wd.den] at l; omega) c3

/-! ## The first step of a word -/

theorem step_two (s : Sp) (hs : s.key = some k) (j : ℕ) : 2 ≤ (s.step j).length := by
  cases s with
  | eps => exact le_rfl
  | ins i P Q =>
    rw [Sp.key] at hs
    obtain ⟨u,hu,_⟩ := Option.bind_eq_some_iff.mp hs
    have a := (part_good hu).2.len
    have b := Sp.has_len (s:=.ins i P Q) (X:=P.rows) (by simp [Sp.has]) j
    omega

/-- Without `one` and `sm` a word begins with a step and at least one more row. -/
theorem first_put {S : Con → Prop} (h1 : ¬ S .one) (h2 : ¬ S .sm) (j : ℕ) : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf},
    e.inc D k = some c → e.Uses S → ∃ (F : ℕ → Pat) (R : Pat), OneOpen F ∧ 3 ≤ (F j).length ∧ e.den j = F j ++ R
  | .one _, _, _, _, _, u => absurd u h1
  | .sm _ _ _, _, _, _, _, u => absurd u h2
  | .put s X, D, k, c, h, _ => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    have a := (part_good hw).2.len
    have b := step_two s hk j
    exact ⟨_,[],s.single.placed X.rows,by rw [Product.placed,List.length_append,relabel_len]; omega,by
      rw [Wd.den,List.append_nil]⟩
  | .cat x y, D, k, c, h, u => by
    rw [Wd.inc] at h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨F,R,a,b,q⟩ := first_put h1 h2 j x hx u.2.1
    exact ⟨F,_,a,b,by rw [Wd.den,two,q,List.append_assoc]⟩
  | .cap s x, D, k, c, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨F,R,a,b,q⟩ := first_put h1 h2 j x hx u.2
    exact ⟨F,_,a,b,by rw [Wd.den,capStep,q,List.append_assoc]⟩
  | .inn s x, D, k, c, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨F,R,a,b,q⟩ := first_put h1 h2 j x hx u.2
    exact ⟨F,_,a,b,by rw [Wd.den,innStep,capStep,q,List.append_assoc,List.append_assoc]⟩
  | .ptr s x y, D, k, c, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨F,R,a,b,q⟩ := first_put h1 h2 j x hx u.2.1
    exact ⟨F,_,a,b,by rw [Wd.den,ptrStep,capStep,two,q]; simp only [List.append_assoc]; rfl⟩
  | .ovr s x X n, D, k, c, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨F,R,a,b,q⟩ := first_put h1 h2 j x hx u.2
    exact ⟨F,_,a,b,by rw [Wd.den,Product.placed,q,List.append_assoc]⟩
  | .nst s x y z, D, k, c, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨F,R,a,b,q⟩ := first_put h1 h2 j x hx u.2.1
    exact ⟨F,_,a,b,by rw [Wd.den,nestS,q]; simp only [List.append_assoc]; rfl⟩
  | .hi s w N, D, k, c, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨F,R,a,b,q⟩ := first_put h1 h2 j w hx u.2
    obtain ⟨Z,z⟩ := Wd.hi_ext s w N j
    exact ⟨F,_,a,b,by rw [z,q,List.append_assoc]⟩
  | .mk s w r v, D, k, c, h, u => by
    rw [Wd.inc] at h
    obtain ⟨_,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨F,R,a,b,q⟩ := first_put h1 h2 j w hx u.2
    obtain ⟨Z,z⟩ := Wd.mk_ext s w r v j
    exact ⟨F,_,a,b,by rw [z,q,List.append_assoc]⟩

/-! ## Words without `put` -/

theorem allNone_add {x y : Cnf} (gx : Good x) (gy : Good y) (hx : AllNone x) (hy : AllNone y) : AllNone (cnfAdd x y) := by
  have small : ∀ {z : Cnf}, Good z → AllNone z → cnfVal εF z < coreBound := fun {z} g a => by
    rcases z with _|⟨⟨o,f⟩,t⟩
    · exact Expr.val_pos epsilon_jump .seed
    · obtain rfl := a o f List.mem_cons_self
      exact none_small g.sorted
  refine allNone_of_lt ?_
  rw [sum_val gx gy]
  have pc : IsPrincipal (· + ·) coreBound := by
    have z : (ω:O)^(ε_ coreBound) = ε_ coreBound := eps_range _
    have f : ε_ coreBound = coreBound := core_fixed
    rw [f] at z
    rw [← z]; exact isPrincipal_add_omega0_opow _
  exact pc (small gx hx) (small gy hy)

theorem allNone_mul {x : Cnf} {f : NONote} (h : AllNone x) : AllNone (cnfMulPow x f) := by
  rcases x with _|⟨⟨o,e⟩,t⟩
  · exact h
  · rw [cnfMulPow]
    split
    · intro o' e' m
      obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      exact h _ _ List.mem_cons_self
    · exact h

theorem absorb_none {k' : SKey} (g : KGoodS k) (g' : KGoodS k') (h : absorbS D k k' c = some d) (a : AllNone c) : AllNone d := by
  rcases absorbS_lt g g' h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact a
  · intro o e m; cases m

theorem no_put {S : Con → Prop} (hp : ¬ S .put) (ok : D.Ok) : ∀ (e : Wd) {s : Sp} {k : SKey} {c : Cnf}, s.key = some k →
    e.inc D k = some c → e.Uses S → AllNone c
  | .put _ _, _, _, _, _, _, u => absurd u hp
  | .one s, s0, k, c, h0, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    exact absorb_none (s0.jumps h0).1 (s.jumps hk).1 h fun o e m => (Prod.mk.inj (List.mem_singleton.mp m)).1
  | .sm s X n, s0, k, c, h0, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    exact absorb_none (s0.jumps h0).1 (s.jumps hk).1 h fun o e m => (Prod.mk.inj (List.mem_singleton.mp m)).1
  | .cat x y, s0, k, c, h0, h, u => by
    rw [Wd.inc] at h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    exact allNone_add (inc_good ok h0 hx) (inc_good ok h0 hy) (no_put hp ok x h0 hx u.2.1) (no_put hp ok y h0 hy u.2.2)
  | .cap s x, s0, k, c, h0, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact absorb_none (s0.jumps h0).1 (s.jumps hk).1 h (allNone_mul (no_put hp ok x hk hx u.2))
  | .inn s x, s0, k, c, h0, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact absorb_none (s0.jumps h0).1 (s.jumps hk).1 h (allNone_mul (no_put hp ok x hk hx u.2))
  | .ptr s x y, s0, k, c, h0, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact absorb_none (s0.jumps h0).1 (s.jumps hk).1 h (allNone_mul (allNone_add (inc_good ok hk hx) (inc_good ok hk hy)
      (no_put hp ok x hk hx u.2.1) (no_put hp ok y hk hy u.2.2)))
  | .ovr s x X n, s0, k, c, h0, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact absorb_none (s0.jumps h0).1 (s.jumps hk).1 h (allNone_mul (no_put hp ok x hk hx u.2))
  | .nst s x y z, s0, k, c, h0, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hz,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact absorb_none (s0.jumps h0).1 (s.jumps hk).1 h (allNone_mul (allNone_add (add_good ok hk hx hy).2 (inc_good ok hk hz)
      (allNone_add (inc_good ok hk hx) (inc_good ok hk hy) (no_put hp ok x hk hx u.2.1) (no_put hp ok y hk hy u.2.2.1))
      (no_put hp ok z hk hz u.2.2.2)))
  | .hi s w N, s0, k, c, h0, h, u => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact absorb_none (s0.jumps h0).1 (s.jumps hk).1 h (allNone_mul (no_put hp ok w hk hx u.2))
  | .mk s w r v, s0, k, c, h0, h, u => by
    rw [Wd.inc] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    exact absorb_none (s0.jumps h0).1 (s.jumps hk).1 h (allNone_mul (no_put hp ok w hk hx u.2))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

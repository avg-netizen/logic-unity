import LogicUnity.CrossRepo.RoadCrossRootPureRows

/-!
# CROSS-ROOT: a described tree and the inner closed word of its last row

`holeT` is an open row over the seed: an ε-step, then `nst` with the inner word `lowS1`, `ins1`. `hole_word`: a word
without the three constructors that stands in these rows and covers the first closing row has a part with exactly the rows
of the inner word and with an amount.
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
variable {D : Desc} {c : Cnf} {k : SKey} {s : Sp} {e : Wd} {j : ℕ}

def par1 : Tr := .row .cls sd ins1 (.one ins1)
def par2 : Tr := .row .cls par1 ins1 (.one ins1)
/-- The step of the word: stage one, position `par2`. -/
def topS : Sp := .ins 1 par2 sd
/-- A stage-0 step whose position is larger than the first points of `ins1`. -/
def lowS1 : Sp := .ins 0 par1 sd
/-- The inner word. -/
def inW : Wd := .cat (.one lowS1) (.one ins1)
def holeW : Wd := .cat (.one .eps) (.nst topS (.one topS) (.one lowS1) (.one ins1))
def holeT : Tr := .row .opn sd topS holeW

theorem holeT_desc : holeT.desc.isSome = true := by decide +kernel

/-- Row number `i`. -/
def hr (i : ℕ) : Row × ℕ := holeT.rows.getD i ([],0)

theorem hole_len : holeT.rows.length = 139 := by decide +kernel
theorem hole_st : ∀ i < 139, OpenRow (hr i) → i = 1 ∨ i = 5 ∨ i = 7 ∨ i = 75 ∨ i = 114 := by decide +kernel
theorem hole_c1 : hr 136 = nodeRow 79 140 := by decide +kernel
theorem hole_c2 : hr 137 = nodeRow 11 141 := by decide +kernel
theorem hole_c3 : hr 138 = nodeRow 118 142 := by decide +kernel
theorem hole_c0 : hr 135 = nodeRow 137 139 := by decide +kernel
theorem hole_in : ∀ i < 136, 75 ≤ i → ∀ y ∈ (hr i).1, y < 5 ∨ 79 ≤ y := by decide +kernel
theorem hole_last : ∀ q < 136, 114 < q → ∃ y ∈ (hr q).1, 3 ≤ y ∧ y < q+4 ∧ y ≠ 79 := by decide +kernel
theorem hole_inW : inW.den 79 = (holeT.rows.take 136).drop 75 := by decide +kernel

theorem node_inj {p q p' q' : ℕ} (h : 0 < p) (h' : 0 < p') (e : nodeRow p q = nodeRow p' q') : p = p' ∧ q = q' := by
  rw [nodeRow,if_neg (by omega),nodeRow,if_neg (by omega)] at e
  have e := congrArg Prod.fst e
  simp only [List.cons.injEq] at e
  exact ⟨e.2.2.2.1,e.2.2.2.2.1⟩

theorem node_has (p q : ℕ) (h : 0 < p) : p ∈ (nodeRow p q).1 := by
  rw [nodeRow,if_neg (by omega)]; simp

/-! ## Pieces of the rows -/

/-- `S` stands in the rows from number `m` on. -/
def Cov (m : ℕ) (S : Pat) : Prop := S <+: holeT.rows.drop m

theorem Cov.left {m : ℕ} {A B : Pat} (h : Cov m (A ++ B)) : Cov m A := (List.prefix_append A B).trans h

theorem Cov.right {m : ℕ} {A B : Pat} (h : Cov m (A ++ B)) : Cov (m+A.length) B := by
  obtain ⟨R,e⟩ := h
  refine ⟨R,?_⟩
  rw [← List.drop_drop,← e,List.append_assoc,List.drop_left]

theorem Cov.len {m : ℕ} {S : Pat} (h : Cov m S) (l : 0 < S.length) : m+S.length ≤ 139 := by
  have q := h.length_le
  rw [List.length_drop,hole_len] at q
  omega

theorem Cov.get {m i : ℕ} {S : Pat} (h : Cov m S) (l : i < S.length) : S[i] = hr (m+i) := by
  obtain ⟨R,e⟩ := h
  have q : (S ++ R)[i]? = (holeT.rows.drop m)[i]? := by rw [e]
  rw [List.getElem?_append_left l,List.getElem?_drop,List.getElem?_eq_getElem l] at q
  rw [hr,List.getD_eq_getElem?_getD,← q]; rfl

theorem Cov.mem {m i : ℕ} {S : Pat} (h : Cov m S) (l : m ≤ i) (l' : i < m+S.length) : hr i ∈ S := by
  have q := h.get (i:=i-m) (by omega)
  rw [show m+(i-m) = i by omega] at q
  rw [← q]; exact List.getElem_mem _

theorem Cov.node {m : ℕ} {r : Row × ℕ} (h : Cov m [r]) : hr m = r := (h.get (i:=0) Nat.one_pos).symm

/-- The first closing row, taken with all rows before it. -/
theorem Cov.cut {m : ℕ} {S : Pat} (h : Cov m S) (l : m+S.length = 136) (e : m = 75) :
    S = (holeT.rows.take 136).drop 75 := by
  subst e
  rw [List.drop_take,show 136-75 = S.length by omega]
  exact List.prefix_iff_eq_take.mp h

/-- A word starts at an opening row. -/
theorem word_start {m : ℕ} (h : e.inc D k = some c) (g : 0 < m) (a : Cov m (e.den (m+4))) :
    m = 1 ∨ m = 5 ∨ m = 7 ∨ m = 75 ∨ m = 114 := by
  obtain ⟨R,q⟩ := (word_seg h).head (m+4) (by omega)
  have p := e.pos (m+4)
  have t := a.get p
  simp only [q,List.getElem_cons_zero,Nat.add_zero] at t
  exact hole_st m (by have := a.len p; omega) (by rw [← t]; exact ⟨by simp [stub],rfl⟩)

/-- A step, with or without a letter, does not cover a second opening row. -/
theorem single_no {T : ℕ → Pat} (h : OneOpen T) {m i : ℕ} (g : 0 < m) (a : Cov m (T (m+4))) (l : m < i)
    (l' : i < m+(T (m+4)).length) : ¬ OpenRow (hr i) := by
  obtain ⟨R,e,q⟩ := h (m+4) (by omega)
  have t := a.get (i:=i-m) (by omega)
  rw [show m+(i-m) = i by omega] at t
  rw [← t]
  obtain ⟨n,hn⟩ : ∃ n, i-m = n+1 := ⟨i-m-1,by omega⟩
  simp only [e,hn,List.getElem_cons_succ]
  exact q _ (List.getElem_mem _)

theorem hole_st114 : OpenRow (hr 114) := by decide +kernel

/-- The rows of a letter after a word that ends at `q`. -/
theorem letter_no {m i : ℕ} {S X : Pat} (g : 0 < m) (hS : 0 < S.length)
    (a : Cov (m+S.length) (relabel (m+4-3) (m+4-4+S.length) X)) (l : m+S.length ≤ i)
    (l' : i < m+S.length+X.length) : ¬ OpenRow (hr i) ∧ ∀ y ∈ (hr i).1, y < 3 ∨ y = m+4 ∨ m+S.length+4 ≤ y := by
  have t := a.mem (i:=i) l (by rw [relabel_len]; exact l')
  exact ⟨relabel_st (by omega) hS t,fun y hy => by
    have := relabel_ref (by omega) hS t hy
    omega⟩

/-! ## Cuts -/

theorem mkpos_dep : ∀ (e : Wd) (p : List Dir) (o : Bool) (j : ℕ) {d : ℕ}, e.dep p o = some d →
    j < e.mkpos p j ∧ e.mkpos p j < j+(e.den j).length
  | .cat a b, [], o, j, d, h => by
    rw [Wd.mkpos,Wd.den,two,List.length_append]
    have := a.pos j; have := b.pos (j+(a.den j).length); omega
  | .cat a b, .l::p, o, j, d, h => by
    rw [Wd.dep] at h
    rw [Wd.mkpos,Wd.den,two,List.length_append]
    have := mkpos_dep a p o j h; omega
  | .cat a b, .r::p, o, j, d, h => by
    rw [Wd.dep] at h
    rw [Wd.mkpos,Wd.den,two,List.length_append]
    have := mkpos_dep b p false (j+(a.den j).length) h; omega
  | .cap s a, .c::p, o, j, d, h => by
    rw [Wd.dep] at h
    obtain ⟨d',h',_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.mkpos,Wd.den,capStep,List.length_append]
    have := mkpos_dep a p true j h'; omega
  | .cat _ _, .c::_, _, _, _, h => by simp [Wd.dep] at h
  | .cat _ _, .s::_, _, _, _, h => by simp [Wd.dep] at h
  | .cap _ _, [], _, _, _, h => by simp [Wd.dep] at h
  | .cap _ _, .l::_, _, _, _, h => by simp [Wd.dep] at h
  | .cap _ _, .r::_, _, _, _, h => by simp [Wd.dep] at h
  | .cap _ _, .s::_, _, _, _, h => by simp [Wd.dep] at h
  | .one _, _, _, _, _, h => by simp [Wd.dep] at h
  | .put _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .sm _ _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .inn _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .ptr _ _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .ovr _ _ _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .nst _ _ _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .hi _ _ _, _, _, _, _, h => by simp [Wd.dep] at h
  | .mk _ _ _ _, _, _, _, _, h => by simp [Wd.dep] at h

/-- After a cut inside a closed word there is a row to a start before the cut. -/
theorem mkpos_dS : ∀ (e : Wd) (p : List Dir) (j : ℕ) {t : ℕ × ℕ}, 4 < j → e.dS p = some t → j < e.mkpos p j ∧
    ∃ i, ∃ h : i < (e.den j).length, e.mkpos p j < j+i ∧ ∃ y ∈ ((e.den j)[i]).1, 5 ≤ y ∧ y < e.mkpos p j
  | .cat a b, .l::p, j, t, g, h => by
    rw [Wd.dS] at h
    obtain ⟨u,i,l,m,y,hy,q⟩ := mkpos_dS a p j g h
    rw [Wd.mkpos]
    refine ⟨u,i,by rw [Wd.den,two,List.length_append]; omega,m,y,?_,q⟩
    simp only [Wd.den,two,List.getElem_append_left l]; exact hy
  | .cap s a, .c::p, j, t, g, h => by
    rcases Wd.dS_cap.mp h with ⟨h,_⟩|h
    · obtain ⟨u,v⟩ := mkpos_dep a p true j h
      rw [Wd.mkpos]
      refine ⟨u,(a.den j).length,by rw [Wd.den,capStep,List.length_append]; exact Nat.lt_succ_self _,v,j,?_,g,u⟩
      simp only [Wd.den,capStep,List.getElem_concat_length]
      exact node_has _ _ (by omega)
    · obtain ⟨u,i,l,m,y,hy,q⟩ := mkpos_dS a p j g h
      rw [Wd.mkpos]
      refine ⟨u,i,by rw [Wd.den,capStep,List.length_append]; omega,m,y,?_,q⟩
      simp only [Wd.den,capStep,List.getElem_append_left l]; exact hy
  | .mk s w p v, [.s], j, t, g, h => by
    rw [Wd.dS] at h
    obtain ⟨t',h',_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨u,i,l,m,y,hy,q⟩ := mkpos_dS w p j g h'
    rw [Wd.mkpos]
    refine ⟨u,i,by rw [Wd.mk_den h',List.length_append]; omega,m,y,?_,q⟩
    simp only [Wd.mk_den h',List.getElem_append_left l]; exact hy
  | .cat _ _, [], _, _, _, h => by simp [Wd.dS] at h
  | .cat _ _, .r::_, _, _, _, h => by simp [Wd.dS] at h
  | .cat _ _, .c::_, _, _, _, h => by simp [Wd.dS] at h
  | .cat _ _, .s::_, _, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, [], _, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, .l::_, _, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, .r::_, _, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, .s::_, _, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, [], _, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .l::_, _, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .r::_, _, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .c::_, _, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .s::_::_, _, _, _, h => by simp [Wd.dS] at h
  | .one _, _, _, _, _, h => by simp [Wd.dS] at h
  | .put _ _, _, _, _, _, h => by simp [Wd.dS] at h
  | .sm _ _ _, _, _, _, _, h => by simp [Wd.dS] at h
  | .inn _ _, _, _, _, _, h => by simp [Wd.dS] at h
  | .ptr _ _ _, _, _, _, _, h => by simp [Wd.dS] at h
  | .ovr _ _ _ _, _, _, _, _, h => by simp [Wd.dS] at h
  | .nst _ _ _ _, _, _, _, _, h => by simp [Wd.dS] at h
  | .hi _ _ _, _, _, _, _, h => by simp [Wd.dS] at h

/-- Rows to one cut. -/
theorem rows_to {m a p n i : ℕ} (h : Cov m (rowsTo a p n)) (l : m ≤ i) (l' : i < m+n) : hr i = nodeRow a (p+(i-m)) := by
  induction n generalizing m p with
  | zero => omega
  | succ n ih =>
    rw [rowsTo,← List.singleton_append] at h
    rcases Nat.eq_or_lt_of_le l with rfl|l
    · rw [h.left.node,Nat.sub_self]; rfl
    · rw [ih h.right (by simpa using l) (by simp; omega)]
      congr 1; simp; omega

/-- A letter has a row. -/
theorem letter_pos {X : Pat} {n : ℕ} {f : NONote} (h : smallG n X = some f) (f0 : f ≠ 0) : 0 < X.length := by
  by_contra q
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos q)
  exact small_ne_one f0 (hasRankRaw_unique (smallG_sound h).rank unit.rank)

/-! ## The inner word is a part -/

/-- A word with an amount and with exactly the rows of the inner word. -/
def Part (D : Desc) : Prop := ∃ (z : Wd) (s : Sp) (k : SKey) (c : Cnf), s.key = some k ∧ z.inc D k = some c ∧ c.isEmpty ≠ true ∧
  z.den 79 = inW.den 79

theorem part_of {m : ℕ} (g : s.key = some k) (h : e.inc D k = some c) (ne : c.isEmpty ≠ true) (a : Cov m (e.den (m+4)))
    (l : m+(e.den (m+4)).length = 136) (q : m = 75) : Part D := by
  refine ⟨e,s,k,c,g,h,ne,?_⟩
  have := a.cut l q
  subst q
  rw [hole_inW]; exact this

/-- **A plain word that covers the first closing row contains the inner word as a part with an amount.** -/
theorem hole_word : ∀ (e : Wd) {k : SKey} {c : Cnf} {m : ℕ}, e.Plain → e.inc D k = some c → 0 < m → m ≤ 136 →
    Cov m (e.den (m+4)) → 136 < m+(e.den (m+4)).length → Part D
  | .cat x y, k, c, m, pl, h, g, l, a, l' => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.den,two] at a l'
    rw [List.length_append] at l'
    by_cases q : 136 < m+(x.den (m+4)).length
    · exact hole_word x pl.1 hu g l a.left q
    · have b := a.right
      rw [show m+4+(x.den (m+4)).length = m+(x.den (m+4)).length+4 by omega] at b l'
      exact hole_word y pl.2 hv (by omega) (by omega) b (by omega)
  | .cap s x, k, c, m, pl, h, g, l, a, l' => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    rw [Wd.den,capStep] at a l'
    rw [List.length_append,List.length_singleton] at l'
    by_cases q : 136 < m+(x.den (m+4)).length
    · exact hole_word x pl hu g l a.left q
    · have b := a.right.node
      have e : m+(x.den (m+4)).length = 136 := by omega
      rw [e,hole_c1] at b
      exact part_of hk hu ne a.left e (by have := (node_inj (by omega) (by omega) b).1; omega)
  | .inn s x, k, c, m, pl, h, g, l, a, l' => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    rw [Wd.den,innStep,capStep] at a l'
    rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton] at l'
    by_cases q : 136 < m+(x.den (m+4)).length
    · exact hole_word x pl hu g l a.left.left q
    · have b := a.left.right.node
      have b' := a.right.node
      rw [List.length_append,List.length_singleton] at b'
      by_cases e : m+(x.den (m+4)).length = 136
      · rw [e,hole_c1] at b
        exact part_of hk hu ne a.left.left e (by have := (node_inj (by omega) (by omega) b).1; omega)
      · rw [show m+((x.den (m+4)).length+1) = 136 by omega,hole_c1] at b'
        have := (node_inj (by omega) (by omega) b').1
        omega
  | .ovr s x X n, k, c, m, pl, h, g, l, a, l' => by
    have st := word_start h g a
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    rw [Wd.den,Product.placed] at a l'
    rw [List.length_append,relabel_len] at l'
    by_cases q : 136 < m+(x.den (m+4)).length
    · exact hole_word x pl hu g l a.left q
    · have no := fun i => letter_no (i:=i) g (x.pos _) a.right
      have q1 : 114 < m+(x.den (m+4)).length := by
        by_contra z
        exact (no 114 (by omega) (by omega)).1 hole_st114
      have r := (no 136 (by omega) (by omega)).2 79 (by rw [hole_c1]; exact node_has _ _ (by omega))
      have m75 : m = 75 := by omega
      by_cases e : m+(x.den (m+4)).length = 136
      · exact part_of hk hu (not_or.mp ne).1 a.left e m75
      · obtain ⟨y,hy,y3,y4,y5⟩ := hole_last (m+(x.den (m+4)).length) (by omega) q1
        have := (no _ le_rfl (by omega)).2 y hy
        omega
  | .mk s w p v, k, c, m, pl, h, g, l, a, l' => by
    rw [Wd.inc] at h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.mk_den ht] at a l'
    rw [List.length_append,rowsTo_length] at l'
    by_cases q : 136 < m+(w.den (m+4)).length
    · exact hole_word w pl hu g l a.left q
    exfalso
    have r := rows_to (i:=136) a.right (by omega) (by omega)
    obtain ⟨u1,i,li,mi,y,hy,y5,yl⟩ := mkpos_dS w p (m+4) (by omega) ht
    rw [hole_c1] at r
    have cu := (node_inj (by omega) (by omega) r).1
    rw [a.left.get li] at hy
    have := hole_in (m+i) (by omega) (by omega) y hy
    omega
  | .one s, k, c, m, pl, h, g, l, a, l' => by
    have st := word_start h g a
    exfalso
    have rf := word_ref h (j:=m+4) (by omega) (a.mem (i:=136) l l') (y:=79) (by rw [hole_c1]; exact node_has _ _ (by omega))
    rw [Wd.den] at a l'
    exact single_no s.single g a (i:=114) (by omega) (by omega) hole_st114
  | .put s X, k, c, m, pl, h, g, l, a, l' => by
    have st := word_start h g a
    exfalso
    have rf := word_ref h (j:=m+4) (by omega) (a.mem (i:=136) l l') (y:=79) (by rw [hole_c1]; exact node_has _ _ (by omega))
    rw [Wd.den] at a l'
    exact single_no (s.single.placed _) g a (i:=114) (by omega) (by omega) hole_st114
  | .sm s X n, k, c, m, pl, h, g, l, a, l' => by
    have st := word_start h g a
    exfalso
    have rf := word_ref h (j:=m+4) (by omega) (a.mem (i:=136) l l') (y:=79) (by rw [hole_c1]; exact node_has _ _ (by omega))
    rw [Wd.den] at a l'
    exact single_no (s.single.placed _) g a (i:=114) (by omega) (by omega) hole_st114
  | .ptr _ _ _, _, _, _, pl, _, _, _, _, _ => absurd pl id
  | .nst _ _ _ _, _, _, _, pl, _, _, _, _, _ => absurd pl id
  | .hi _ _ _, _, _, _, pl, _, _, _, _, _ => absurd pl id

/-- **No plain closed row goes from the ε-step, or from before it, to the end.** -/
theorem hole_shut {m : ℕ} (pl : e.Plain) (sh : e.shut = true) (h : e.inc D k = some c) (g : 0 < m) (l : m ≤ 5)
    (a : Cov m (e.den (m+4))) (l' : m+(e.den (m+4)).length = 139) : False := by
  cases e with
  | one s => cases sh
  | put s X => cases sh
  | sm s X n => cases sh
  | cat x y => cases sh
  | ptr _ _ _ => exact pl
  | nst _ _ _ _ => exact pl
  | hi _ _ _ => exact pl
  | cap s x =>
    rw [Wd.den,capStep] at a l'
    rw [List.length_append,List.length_singleton] at l'
    have b := a.right.node
    rw [show m+(x.den (m+4)).length = 138 by omega,hole_c3] at b
    have := (node_inj (by omega) (by omega) b).1; omega
  | inn s x =>
    rw [Wd.den,innStep,capStep] at a l'
    rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton] at l'
    have b := a.right.node
    rw [List.length_append,List.length_singleton,show m+((x.den (m+4)).length+1) = 138 by omega,hole_c3] at b
    have := (node_inj (by omega) (by omega) b).1; omega
  | ovr s x X n =>
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have lX := letter_pos hf (not_or.mp ne).2
    rw [Wd.den,Product.placed] at a l'
    rw [List.length_append,relabel_len] at l'
    have no := fun i => letter_no (i:=i) g (x.pos _) a.right
    have q1 : 114 < m+(x.den (m+4)).length := by
      by_contra z
      exact (no 114 (by omega) (by omega)).1 hole_st114
    have r := (no 138 (by omega) (by omega)).2 118 (by rw [hole_c3]; exact node_has _ _ (by omega))
    omega
  | mk s w p v =>
    rw [Wd.inc] at h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.mk_den ht] at a l'
    rw [List.length_append,rowsTo_length] at l'
    have gp := (mkpos_dS w p (m+4) (by omega) ht).1
    have r := rows_to (i:=138) a.right (by omega) (by omega)
    rw [hole_c3] at r
    have cu := (node_inj (by omega) (by omega) r).1
    have lw : m+(w.den (m+4)).length = 138 := by
      by_contra z
      have r := rows_to (i:=137) a.right (by omega) (by omega)
      rw [hole_c2] at r
      have := (node_inj (by omega) (by omega) r).1
      omega
    have aw := a.left
    have pw : w.Plain := pl
    clear a l' r h
    cases w with
    | cat x y =>
      rcases p with _|⟨_|_|_|_,p⟩ <;> try (simp [Wd.dS] at ht; done)
      rw [Wd.dS] at ht
      rw [Wd.inc] at hu
      obtain ⟨_,hx,hu⟩ := Option.bind_eq_some_iff.mp hu
      obtain ⟨_,hy,_⟩ := Option.map_eq_some_iff.mp hu
      rw [Wd.mkpos] at cu
      obtain ⟨_,i,li,mi,_⟩ := mkpos_dS x p (m+4) (by omega) ht
      rw [Wd.den,two] at aw lw
      rw [List.length_append] at lw
      have b := aw.right
      rw [show m+4+(x.den (m+4)).length = m+(x.den (m+4)).length+4 by omega] at b lw
      have := word_start hy (by omega) b
      omega
    | cap s x =>
      rw [Wd.den,capStep] at aw lw
      rw [List.length_append,List.length_singleton] at lw
      have b := aw.right.node
      rw [show m+(x.den (m+4)).length = 137 by omega,hole_c2] at b
      have := (node_inj (by omega) (by omega) b).1; omega
    | mk s w p' v' =>
      rcases p with _|⟨_|_|_|_,_|⟨_,_⟩⟩ <;> try (simp [Wd.dS] at ht; done)
      rw [Wd.dS] at ht
      obtain ⟨t',h',_⟩ := Option.map_eq_some_iff.mp ht
      rw [Wd.mkpos] at cu
      rw [Wd.mk_den h'] at aw lw
      rw [List.length_append,rowsTo_length] at lw
      have r := rows_to (i:=137) aw.right (by omega) (by omega)
      rw [hole_c2] at r
      have := (node_inj (by omega) (by omega) r).1
      omega
    | _ => simp [Wd.dS] at ht

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

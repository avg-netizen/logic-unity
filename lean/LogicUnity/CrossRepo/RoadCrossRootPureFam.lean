import LogicUnity.CrossRepo.RoadCrossRootPureIff

/-!
# CROSS-ROOT: a row family for the numbers of `hi`

`Fam T N`: the conditions on a row list with `N+2` closings and a row to the last start. `fam_word`, `fam_shut`: no last word without a `hi` of
number `N` has such rows over the seed.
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
variable {D H : Desc} {c d : Cnf} {k k' : SKey} {e : Wd} {s : Sp} {T U V S S' : Pat} {j m n p i N : ℕ}

/-- No `hi` in the word has the number `N`; `nst` counts as number zero. -/
def Wd.HiNe (N : ℕ) : Wd → Prop
  | .cat a b => True ∧ a.HiNe N ∧ b.HiNe N
  | .cap _ a => True ∧ a.HiNe N
  | .inn _ a => True ∧ a.HiNe N
  | .ptr _ a b => True ∧ a.HiNe N ∧ b.HiNe N
  | .ovr _ a _ _ => True ∧ a.HiNe N
  | .nst _ a b c => N ≠ 0 ∧ a.HiNe N ∧ b.HiNe N ∧ c.HiNe N
  | .hi _ w M => M ≠ N ∧ w.HiNe N
  | .mk _ w _ _ => True ∧ w.HiNe N
  | _ => True

/-! ## Pieces of a word -/

theorem piece_st : ∀ (w : Wd) (i : ℕ), i ≤ w.wide → ∀ {k : SKey} {c : Cnf} {m : ℕ}, w.inc D k = some c → 0 < m →
    Stand T m (w.den (m+4)) → OpenRow (rowAt T (stA w.parts i (m+4)-4)) ∧ m+4 ≤ stA w.parts i (m+4) ∧
      stA w.parts i (m+4) < m+4+(w.den (m+4)).length
  | w, 0, _, k, c, m, h, g, a => ⟨by rw [stA,Nat.add_sub_cancel]; exact word_st h g a,le_rfl,by
      have := w.pos (m+4); rw [stA]; omega⟩
  | .cat x y, i+1, l, k, c, m, h, g, a => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.den,two] at a ⊢
    have b := a.right
    rw [show m+4+(x.den (m+4)).length = m+(x.den (m+4)).length+4 by omega] at b
    obtain ⟨p,q,r⟩ := piece_st y i (Nat.succ_le_succ_iff.mp l) hv (by omega) b
    rw [stA_cons (Wd.cat x y).parts,parts_cat,Wd.parts,List.length_append,
      show m+4+(x.den (m+4)).length = m+(x.den (m+4)).length+4 by omega]
    exact ⟨p,by omega,by omega⟩
  | .one _, i+1, l, _, _, _, _, _, _ => absurd l (by simp [Wd.wide])
  | .put _ _, i+1, l, _, _, _, _, _, _ => absurd l (by simp [Wd.wide])
  | .sm _ _ _, i+1, l, _, _, _, _, _, _ => absurd l (by simp [Wd.wide])
  | .cap _ _, i+1, l, _, _, _, _, _, _ => absurd l (by simp [Wd.wide])
  | .inn _ _, i+1, l, _, _, _, _, _, _ => absurd l (by simp [Wd.wide])
  | .ptr _ _ _, i+1, l, _, _, _, _, _, _ => absurd l (by simp [Wd.wide])
  | .ovr _ _ _ _, i+1, l, _, _, _, _, _, _ => absurd l (by simp [Wd.wide])
  | .nst _ _ _ _, i+1, l, _, _, _, _, _, _ => absurd l (by simp [Wd.wide])
  | .hi _ _ _, i+1, l, _, _, _, _, _, _ => absurd l (by simp [Wd.wide])
  | .mk _ _ _ _, i+1, l, _, _, _, _, _, _ => absurd l (by simp [Wd.wide])

theorem stA_ge (w : ℕ → ℕ → Pat) : ∀ (i j : ℕ), j ≤ stA w i j
  | 0, _ => le_rfl
  | i+1, j => by rw [stA]; omega

theorem piece_lt : ∀ (w : Wd) (i i' : ℕ), i < i' → i' ≤ w.wide → ∀ j, stA w.parts i j < stA w.parts i' j
  | .cat x y, i, i'+1, l, l', j => by
    have px := x.pos j
    rw [stA_cons (Wd.cat x y).parts j i',parts_cat,Wd.parts]
    cases i with
    | zero => have := stA_ge y.parts i' (j+(x.den j).length); rw [stA]; omega
    | succ i =>
      rw [stA_cons (Wd.cat x y).parts j i,parts_cat,Wd.parts]
      exact piece_lt y i i' (by omega) (Nat.succ_le_succ_iff.mp l') _
  | _, _, 0, l, _, _ => absurd l (Nat.not_lt_zero _)
  | .one _, _, i+1, _, l, _ => absurd l (by simp [Wd.wide])
  | .put _ _, _, i+1, _, l, _ => absurd l (by simp [Wd.wide])
  | .sm _ _ _, _, i+1, _, l, _ => absurd l (by simp [Wd.wide])
  | .cap _ _, _, i+1, _, l, _ => absurd l (by simp [Wd.wide])
  | .inn _ _, _, i+1, _, l, _ => absurd l (by simp [Wd.wide])
  | .ptr _ _ _, _, i+1, _, l, _ => absurd l (by simp [Wd.wide])
  | .ovr _ _ _ _, _, i+1, _, l, _ => absurd l (by simp [Wd.wide])
  | .nst _ _ _ _, _, i+1, _, l, _ => absurd l (by simp [Wd.wide])
  | .hi _ _ _, _, i+1, _, l, _ => absurd l (by simp [Wd.wide])
  | .mk _ _ _ _, _, i+1, _, l, _ => absurd l (by simp [Wd.wide])

theorem zr_at : ∀ {l : List ℕ} {q m x : ℕ} (h : x < l.length), Stand T m (zr l q) → rowAt T (m+x) = nodeRow l[x] (q+x)
  | y::l, q, m, 0, _, a => by
    rw [zr,← List.singleton_append] at a
    exact a.left.node
  | y::l, q, m, x+1, h, a => by
    rw [zr,← List.singleton_append] at a
    have b := a.right
    rw [List.length_singleton] at b
    have r := zr_at (x:=x) (Nat.lt_of_succ_lt_succ h) b
    rw [show m+(x+1) = m+1+x by omega,r,List.getElem_cons_succ,show q+1+x = q+(x+1) by omega]

theorem flA_get (w : ℕ → ℕ → Pat) (j : ℕ) : ∀ (m i : ℕ) (h : i < (flA w m j).length), (flA w m j)[i] = stA w i j
  | 0, i, h => by
    have : i = 0 := by rw [flA_length] at h; omega
    subst this; rfl
  | m+1, i, h => by
    simp only [flA_snoc]
    by_cases l : i < (flA w m j).length
    · rw [List.getElem_append_left l]; exact flA_get w j m i l
    · have l' := h
      rw [flA_length] at l l'
      obtain rfl : i = m+1 := by omega
      rw [List.getElem_append_right (by rw [flA_length])]
      simp only [List.getElem_singleton]

theorem zr_row {w : ℕ → ℕ → Pat} {M x q j : ℕ} (a : Stand T m (zr (flA w M j).reverse q)) (h : x ≤ M) :
    rowAt T (m+x) = nodeRow (stA w (M-x) j) (q+x) := by
  rw [zr_at (by rw [List.length_reverse,flA_length]; omega) a,List.getElem_reverse,flA_get]
  congr 2
  rw [flA_length]; omega

/-! ## The conditions on the rows -/

/-- A row list with the ε-step, a step of length 68, `N+1` lower steps of length 39, a step of length 22, `N+2` closings, and a row to
the last start. -/
structure Fam (T : Pat) (N : ℕ) : Prop where
  τ : Tape T (138+40*N) (118+39*N)
  st : ∀ i < 139+40*N, OpenRow (rowAt T i) → i = 1 ∨ i = 5 ∨ i = 7 ∨ ∃ x ≤ N+1, i = 75+39*x
  s0 : OpenRow (rowAt T (114+39*N))
  c0 : rowAt T (135+39*N) = nodeRow (137+39*N) (139+39*N)
  cl : ∀ x ≤ N, rowAt T (136+39*N+x) = nodeRow (79+39*(N-x)) (140+39*N+x)
  cp : rowAt T (137+40*N) = nodeRow 11 (141+40*N)
  inr : ∀ i < 136+39*N, 75+39*N ≤ i → ∀ y ∈ (rowAt T i).1, y < 5 ∨ 79+39*N ≤ y
  lst : ∀ q < 136+39*N, 114+39*N < q → ∃ y ∈ (rowAt T q).1, 3 ≤ y ∧ y < q+4 ∧ y ≠ 79+39*N
  inner : inW.den (79+39*N) = (T.take (136+39*N)).drop (75+39*N)

theorem Fam.c1 (F : Fam T N) : rowAt T (136+39*N) = nodeRow (79+39*N) (140+39*N) := F.cl 0 (Nat.zero_le _)
theorem Fam.third (F : Fam T N) (pos : 0 < N) : ∃ u, (10 < u ∧ u < 79+39*N) ∧ rowAt T (138+39*N) = nodeRow u (142+39*N) := by
  by_cases z : 2 ≤ N
  · have r := F.cl 2 z
    rw [show 136+39*N+2 = 138+39*N by omega,show 140+39*N+2 = 142+39*N by omega] at r
    exact ⟨79+39*(N-2),⟨by omega,by omega⟩,r⟩
  · have q := F.cp
    obtain rfl : N = 1 := by omega
    exact ⟨11,⟨by omega,by omega⟩,q⟩

theorem inW_seg : Segment inW.den := by
  obtain ⟨w1,h1⟩ := Option.isSome_iff_exists.mp par1_pure
  obtain ⟨P1,d1,_⟩ := Option.bind_eq_some_iff.mp h1
  have hW := inW_amt
  rw [d1,Option.bind_some] at hW
  exact word_seg hW

theorem fam_part (F : Fam T N) (g : s.key = some k) (h : e.inc D k = some c) (ne : c.isEmpty ≠ true)
    (a : Stand T m (e.den (m+4))) (l : m+(e.den (m+4)).length = 136+39*N) (q : m = 75+39*N) : Part D := by
  subst q
  refine ⟨e,s,k,c,g,h,ne,?_⟩
  rw [show 75+39*N+4 = 79+39*N by omega] at a l
  have z : e.den (79+39*N) = inW.den (79+39*N) := by
    rw [F.inner,List.drop_take,show 136+39*N-(75+39*N) = (e.den (79+39*N)).length by omega]
    exact List.prefix_iff_eq_take.mp a
  exact seg_down (word_seg h) inW_seg (by omega) (39*N) z

/-- Without the number `N`, a word that covers the first closing row contains the inner word as a part with an amount. -/
theorem fam_word (F : Fam T N) : ∀ (e : Wd) {k : SKey} {c : Cnf} {m : ℕ}, e.HiNe N → e.inc D k = some c →
    0 < m → m ≤ 136+39*N → Stand T m (e.den (m+4)) → 136+39*N < m+(e.den (m+4)).length → Part D
  | .cat x y, k, c, m, pl, h, g, l, a, l' => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.den,two] at a l'
    rw [List.length_append] at l'
    by_cases q : 136+39*N < m+(x.den (m+4)).length
    · exact fam_word F x pl.2.1 hu g l a.left q
    · have b := a.right
      rw [show m+4+(x.den (m+4)).length = m+(x.den (m+4)).length+4 by omega] at b l'
      exact fam_word F y pl.2.2 hv (by omega) (by omega) b (by omega)
  | .cap s x, k, c, m, pl, h, g, l, a, l' => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    rw [Wd.den,capStep] at a l'
    rw [List.length_append,List.length_singleton] at l'
    by_cases q : 136+39*N < m+(x.den (m+4)).length
    · exact fam_word F x pl.2 hu g l a.left q
    · have b := a.right.node
      have e : m+(x.den (m+4)).length = 136+39*N := by omega
      rw [e,F.c1] at b
      exact fam_part F hk hu ne a.left e (by have := (node_inj (by omega) (by omega) b).1; omega)
  | .inn s x, k, c, m, pl, h, g, l, a, l' => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    rw [Wd.den,innStep,capStep] at a l'
    rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton] at l'
    by_cases q : 136+39*N < m+(x.den (m+4)).length
    · exact fam_word F x pl.2 hu g l a.left.left q
    · have b := a.left.right.node
      have b' := a.right.node
      rw [List.length_append,List.length_singleton] at b'
      by_cases e : m+(x.den (m+4)).length = 136+39*N
      · rw [e,F.c1] at b
        exact fam_part F hk hu ne a.left.left e (by have := (node_inj (by omega) (by omega) b).1; omega)
      · rw [show m+((x.den (m+4)).length+1) = 136+39*N by omega,F.c1] at b'
        have := (node_inj (by omega) (by omega) b').1
        omega
  | .ptr s x y, k, c, m, pl, h, g, l, a, l' => by
    have st := F.st m (by omega) (word_st h g a)
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    rw [Wd.den,ptrStep,capStep] at a l'
    have w := a.left.left
    rw [two] at w
    rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton] at l'
    have lt : (two x.den y.den (m+4)).length = (x.den (m+4)).length+(y.den (m+(x.den (m+4)).length+4)).length := by
      rw [two,List.length_append,show m+4+(x.den (m+4)).length = m+(x.den (m+4)).length+4 by omega]
    by_cases q : 136+39*N < m+(x.den (m+4)).length
    · exact fam_word F x pl.2.1 hu g l w.left q
    have b := w.right
    rw [show m+4+(x.den (m+4)).length = m+(x.den (m+4)).length+4 by omega] at b
    by_cases q' : 136+39*N < m+(two x.den y.den (m+4)).length
    · exact fam_word F y pl.2.2 hv (by omega) (by omega) b (by omega)
    have r := a.left.right.node
    by_cases e : m+(two x.den y.den (m+4)).length = 136+39*N
    · rw [e,F.c1] at r
      have i : (Wd.cat x y).inc D k' = some (cnfAdd u v) := by rw [Wd.inc,hu,Option.bind_some,hv]; rfl
      exact fam_part F (e:=.cat x y) hk i ne (by rw [Wd.den]; exact a.left.left) (by rw [Wd.den]; exact e)
        (by have := (node_inj (by omega) (by omega) r).1; omega)
    · rw [show m+(two x.den y.den (m+4)).length = 135+39*N by omega,F.c0] at r
      have := (node_inj (by omega) (by omega) r).1
      omega
  | .nst s x y z, k, c, m, pl, h, g, l, a, l' => by
    have st := F.st m (by omega) (word_st h g a)
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    have total := a.len (Wd.pos _ _)
    rw [F.τ.len] at total
    rw [Wd.den,nestS] at a l' total
    simp only [← List.append_assoc] at a l' total
    rw [show m+4+(x.den (m+4)).length = m+(x.den (m+4)).length+4 by omega] at a l' total
    have px := x.pos (m+4)
    generalize ha : m+(x.den (m+4)).length = q1 at a l' total
    have py := y.pos (q1+4)
    rw [show q1+4+(y.den (q1+4)).length = q1+(y.den (q1+4)).length+4 by omega] at a l' total
    generalize hb : q1+(y.den (q1+4)).length = q2 at a l' total
    have pz := z.pos (q2+4)
    generalize hl : q2+(z.den (q2+4)).length = q3 at a l' total
    simp only [List.length_append,List.length_singleton] at l' total
    have a1 := a.left.left.left.left.left
    have a2 := a.left.left.left.left.right
    have a3 := a.left.left.left.right
    have r1 := a.left.left.right.node
    have r2 := a.left.right.node
    have r3 := a.right.node
    simp only [List.length_append,List.length_singleton] at a3 r1 r2 r3
    rw [ha] at a2
    rw [show m+((x.den (m+4)).length+(y.den (q1+4)).length) = q2 by omega] at a3
    rw [show m+((x.den (m+4)).length+(y.den (q1+4)).length+(z.den (q2+4)).length) = q3 by omega] at r1
    rw [show m+((x.den (m+4)).length+(y.den (q1+4)).length+(z.den (q2+4)).length+1) = q3+1 by omega] at r2
    rw [show m+((x.den (m+4)).length+(y.den (q1+4)).length+(z.den (q2+4)).length+1+1) = q3+2 by omega] at r3
    by_cases c1 : 136+39*N < q1
    · exact fam_word F x pl.2.1 hu g l a1 (by omega)
    by_cases c2 : 136+39*N < q2
    · exact fam_word F y pl.2.2.1 hv (by omega) (by omega) a2 (by omega)
    by_cases c3 : 136+39*N < q3
    · exact fam_word F z pl.2.2.2 hw (by omega) (by omega) a3 (by omega)
    exfalso
    have sy := F.st q1 (by omega) (word_st hv (by omega) a2)
    rcases (by omega : q3 = 136+39*N ∨ q3 = 135+39*N ∨ q3 = 134+39*N) with q|q|q
    · rw [q,F.c1] at r1
      have r1 := (node_inj (by omega) (by omega) r1).1
      rw [q] at r3
      have := F.third (Nat.pos_of_ne_zero pl.1)
      rw [show 136+39*N+2 = 138+39*N by omega] at r3
      rw [r3] at this
      obtain ⟨u,hu,z⟩ := this
      have := (node_inj (by omega) (by omega) z).1
      omega
    · rw [q,F.c0] at r1
      have := (node_inj (by omega) (by omega) r1).1
      omega
    · rw [q,show 134+39*N+1 = 135+39*N by omega,F.c0] at r2
      have := (node_inj (by omega) (by omega) r2).1
      omega
  | .hi s w M, k, c, m, pl, h, g, l, a, l' => by
    have sm := inc_san_all _ h
    rw [Wd.San] at sm
    have st := F.st m (by omega) (word_st h g a)
    have total := a.len (Wd.pos _ _)
    rw [F.τ.len] at total
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.hi_den sm.1] at a l' total
    simp only [List.length_append,List.length_singleton,zr_len,List.length_reverse,flA_length] at l' total
    by_cases q : 136+39*N < m+(w.den (m+4)).length
    · exact fam_word F w pl.2 hu g l a.left.left q
    exfalso
    have P := fun i hi => piece_st w i hi hu g a.left.left
    have cl : ∀ x ≤ M+1, rowAt T (m+(w.den (m+4)).length+x) =
        nodeRow (stA w.parts (M+1-x) (m+4)) (m+4+(w.den (m+4)).length+x) := fun x hx => zr_row a.left.right hx
    have pt := a.right.node
    simp only [List.length_append,zr_len,List.length_reverse,flA_length] at pt
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
    rcases Nat.eq_zero_or_pos x with rfl|x0
    · have r := cl 0 (by omega)
      rw [← hx,F.c1,Nat.sub_zero] at r
      have r := (node_inj (by omega) (by have := (P (M+1) (by omega)).2.1; omega) r).1
      have lt := piece_lt w (M+1) (M+2) (by omega) sm.1 (m+4)
      have MN : M ≤ N := by omega
      have MN : M < N := Nat.lt_of_le_of_ne MN pl.1
      rw [show m+((w.den (m+4)).length+(M+1+1)) = 138+39*N+M by omega] at pt
      by_cases z : M+2 ≤ N
      · have t := F.cl (M+2) z
        rw [show 136+39*N+(M+2) = 138+39*N+M by omega,pt] at t
        have t := (node_inj (by omega) (by omega) t).1
        omega
      · have t := F.cp
        rw [show 137+40*N = 138+39*N+M by omega,pt] at t
        have t := (node_inj (by omega) (by omega) t).1
        omega
    · have r := cl (x-1) (by omega)
      rw [show m+(w.den (m+4)).length+(x-1) = 135+39*N by omega,F.c0] at r
      have y := P (M+1-(x-1)) (by omega)
      have r := (node_inj (by omega) (by omega) r).1
      have z := F.st _ (by omega) y.1
      omega
  | .ovr s x X n, k, c, m, pl, h, g, l, a, l' => by
    have st := F.st m (by omega) (word_st h g a)
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    rw [Wd.den,Product.placed] at a l'
    rw [List.length_append,relabel_len] at l'
    by_cases q : 136+39*N < m+(x.den (m+4)).length
    · exact fam_word F x pl.2 hu g l a.left q
    · have no' := fun i => letter_ref (i:=i) g (x.pos _) a.right
      have q1 : (114+39*N) < m+(x.den (m+4)).length := by
        by_contra z
        exact (no' (114+39*N) (by omega) (by omega)).1 F.s0
      have r := (no' (136+39*N) (by omega) (by omega)).2 (79+39*N) (by rw [F.c1]; exact node_has _ _ (by omega))
      have m75 : m = 75+39*N := by omega
      by_cases e : m+(x.den (m+4)).length = 136+39*N
      · exact fam_part F hk hu (not_or.mp ne).1 a.left e m75
      · obtain ⟨y,hy,y3,y4,y5⟩ := F.lst (m+(x.den (m+4)).length) (by omega) q1
        have := (no' _ le_rfl (by omega)).2 y hy
        omega
  | .mk s w p v, k, c, m, pl, h, g, l, a, l' => by
    rw [Wd.inc] at h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.mk_den ht] at a l'
    rw [List.length_append,rowsTo_length] at l'
    by_cases q : 136+39*N < m+(w.den (m+4)).length
    · exact fam_word F w pl.2 hu g l a.left q
    exfalso
    have r := rows_cut (i:=136+39*N) a.right (by omega) (by omega)
    obtain ⟨u1,i,li,mi,y,hy,y5,yl⟩ := mkpos_dS w p (m+4) (by omega) ht
    rw [F.c1] at r
    have cu := (node_inj (by omega) (by omega) r).1
    rw [a.left.get li] at hy
    have := F.inr (m+i) (by omega) (by omega) y hy
    omega
  | .one s, k, c, m, pl, h, g, l, a, l' => by
    have st := F.st m (by omega) (word_st h g a)
    exfalso
    have rf := word_ref h (j:=m+4) (by omega) (a.mem (i:=136+39*N) l l') (y:=(79+39*N)) (by rw [F.c1]; exact node_has _ _ (by omega))
    rw [Wd.den] at a l'
    exact single_st s.single g a (i:=(114+39*N)) (by omega) (by omega) F.s0
  | .put s X, k, c, m, pl, h, g, l, a, l' => by
    have st := F.st m (by omega) (word_st h g a)
    exfalso
    have rf := word_ref h (j:=m+4) (by omega) (a.mem (i:=136+39*N) l l') (y:=(79+39*N)) (by rw [F.c1]; exact node_has _ _ (by omega))
    rw [Wd.den] at a l'
    exact single_st (s.single.placed _) g a (i:=(114+39*N)) (by omega) (by omega) F.s0
  | .sm s X n, k, c, m, pl, h, g, l, a, l' => by
    have st := F.st m (by omega) (word_st h g a)
    exfalso
    have rf := word_ref h (j:=m+4) (by omega) (a.mem (i:=136+39*N) l l') (y:=(79+39*N)) (by rw [F.c1]; exact node_has _ _ (by omega))
    rw [Wd.den] at a l'
    exact single_st (s.single.placed _) g a (i:=(114+39*N)) (by omega) (by omega) F.s0

/-- The word is not one closed row. -/
theorem fam_shut (F : Fam T N) (sh : e.shut = true) (h : e.inc D k = some c) (q : e.den 9 = T.drop 5) : False := by
  have τ := F.τ
  have a : Stand T 5 (e.den (5+4)) := Stand.all q
  have q : e.den (5+4) = T.drop 5 := q
  have total := congrArg List.length q
  rw [List.length_drop,F.τ.len] at total
  cases e with
  | one s => cases sh
  | put s X => cases sh
  | sm s X n => cases sh
  | cat x y => cases sh
  | hi s w M =>
    have sm := inc_san_all _ h
    rw [Wd.San] at sm
    obtain ⟨B,f⟩ : ∃ B, (flA w.parts (M+1) (5+4)).reverse = B ++ [5+4] := ⟨_,by rw [flA,List.reverse_cons]⟩
    rw [Wd.hi_den sm.1,f,zr_snoc] at q a
    simp only [← List.append_assoc] at q a
    have l := (Stand.end_of τ q (by omega)).1
    rw [List.length_append,List.length_singleton] at l
    have b := a.left.right.node
    rw [show ∀ x, 5+(x+1) = 138+40*N → 5+x = 137+40*N from fun x h => by omega,F.cp] at b
    · have := (node_inj (by omega) (by omega) b).1; omega
    · exact l
  | cap s x =>
    rw [Wd.den,capStep] at q
    have b := (Stand.end_of τ q (by omega)).2
    have := (node_inj (by omega) (by omega) b).1; omega
  | inn s x =>
    rw [Wd.den,innStep,capStep] at q
    obtain ⟨a,b⟩ := Stand.end_of τ q (by omega)
    rw [List.length_append,List.length_singleton] at a
    have := (node_inj (by omega) (by omega) b).1; omega
  | ptr s x y =>
    rw [Wd.den,ptrStep,capStep] at q a
    have l := (Stand.end_of τ q (by omega)).1
    rw [List.length_append,List.length_singleton] at l
    have b := a.left.right.node
    rw [show 5+(two x.den y.den (5+4)).length = (137+40*N) by omega,F.cp] at b
    have := (node_inj (by omega) (by omega) b).1; omega
  | nst s x y z =>
    rw [Wd.den,nestS] at q a
    simp only [← List.append_assoc] at q a
    have l := (Stand.end_of τ q (by omega)).1
    rw [List.length_append,List.length_singleton] at l
    have b := a.left.right.node
    rw [show ∀ x, 5+(x+1) = (138+40*N) → 5+x = (137+40*N) from fun x h => by omega,F.cp] at b
    · have := (node_inj (by omega) (by omega) b).1; omega
    · exact l
  | ovr s x X n =>
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have lX := letter_pos hf (not_or.mp ne).2
    rw [Wd.den,Product.placed] at a total
    rw [List.length_append,relabel_len] at total
    have no' := fun i => letter_ref (i:=i) (by omega) (x.pos _) a.right
    have r := (no' (138+40*N) (by omega) (by omega)).2 (118+39*N) (by rw [τ.last]; exact node_has _ _ (by omega))
    exact (no' (114+39*N) (by omega) (by omega)).1 F.s0
  | mk s w p v =>
    rw [Wd.inc] at h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.mk_den ht] at a total
    rw [List.length_append,rowsTo_length] at total
    have gp := (mkpos_dS w p (5+4) (by omega) ht).1
    have r := rows_cut (i:=(138+40*N)) a.right (by omega) (by omega)
    rw [τ.last] at r
    have cu := (node_inj (by omega) (by omega) r).1
    have lw : 5+(w.den (5+4)).length = (138+40*N) := by
      by_contra z
      have r := rows_cut (i:=(137+40*N)) a.right (by omega) (by omega)
      rw [F.cp] at r
      have := (node_inj (by omega) (by omega) r).1
      omega
    have aw := a.left
    clear a total r h q
    cases w with
    | cat x y =>
      rcases p with _|⟨_|_|_|_,p⟩ <;> try (simp [Wd.dS] at ht; done)
      rw [Wd.dS] at ht
      rw [Wd.inc] at hu
      obtain ⟨_,hx,hu⟩ := Option.bind_eq_some_iff.mp hu
      obtain ⟨_,hy,_⟩ := Option.map_eq_some_iff.mp hu
      rw [Wd.mkpos] at cu
      obtain ⟨_,i,li,mi,_⟩ := mkpos_dS x p (5+4) (by omega) ht
      rw [Wd.den,two] at aw lw
      rw [List.length_append] at lw
      have py := y.pos (5+4+(x.den (5+4)).length)
      have b := aw.right
      rw [show 5+4+(x.den (5+4)).length = 5+(x.den (5+4)).length+4 by omega] at b lw py
      have := F.st _ (by omega) (word_st hy (by omega) b)
      omega
    | cap s x =>
      rw [Wd.den,capStep] at aw lw
      rw [List.length_append,List.length_singleton] at lw
      have b := aw.right.node
      rw [show 5+(x.den (5+4)).length = (137+40*N) by omega,F.cp] at b
      have := (node_inj (by omega) (by omega) b).1; omega
    | mk s w p' v' =>
      rcases p with _|⟨_|_|_|_,_|⟨_,_⟩⟩ <;> try (simp [Wd.dS] at ht; done)
      rw [Wd.dS] at ht
      obtain ⟨t',h',_⟩ := Option.map_eq_some_iff.mp ht
      rw [Wd.mkpos] at cu
      rw [Wd.mk_den h'] at aw lw
      rw [List.length_append,rowsTo_length] at lw
      have r := rows_cut (i:=(137+40*N)) aw.right (by omega) (by omega)
      rw [F.cp] at r
      have := (node_inj (by omega) (by omega) r).1
      omega
    | _ => simp [Wd.dS] at ht


end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

import LogicUnity.CrossRepo.RoadCrossRootPureTape

/-!
# CROSS-ROOT: exactly which constructors of words are needed

`enough_iff`: a set of constructors gives all rows of described trees if and only if it contains `put`, `cat`, `cap`, `ovr`, `hi`, `mk`
and one of `one`, `sm`. Each of them is needed because of one tree: `mkT`, `ovT`, `puT`, `hi1T`.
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

/-- The kernel compares both sides. -/
local elab "krfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  match t.eq? with
  | some (_,a,_) => g.assign (← Lean.Meta.mkEqRefl a); Lean.Elab.Tactic.replaceMainGoal []
  | none => throwError "not an equation"

/-! ## Four trees -/

/-- Two rows to one cut after a closing. -/
def mkT : Tr := .row .opn sd ins1 (.cat (.one .eps) (.mk ins1 (.cap ins1 (.cat (.one ins1) (.one ins1))) [.c] 1))
/-- A closing and two rows to it. -/
def twoX : Pat := [nodeRow 3 4,nodeRow 4 5,nodeRow 4 6]
def ovT : Tr := .row .opn sd ins1 (.cat (.one .eps) (.ovr ins1 (.cat (.one ins1) (.one ins1)) twoX 3))
/-- The seed as a letter. -/
def puW : Wd := .cat (.one .eps) (.put ins1 sd)
def puT : Tr := .row .opn sd ins1 puW
/-- Three closings and a row to the fourth start. -/
def hi1T : Tr := .row .opn sd topS (.cat (.one .eps)
  (.hi topS (.cat (.one topS) (.cat (.one lowS1) (.cat (.one lowS1) (.one ins1)))) 1))

theorem mkT_desc : mkT.desc.isSome = true := by decide +kernel
theorem ovT_desc : ovT.desc.isSome = true := by decide +kernel
theorem puT_desc : puT.desc.isSome = true := by decide +kernel
theorem hi1T_desc : hi1T.desc.isSome = true := by decide +kernel
theorem mkT_idx : IsIdx mkT.desc = true := by decide +kernel
theorem ovT_idx : IsIdx ovT.desc = true := by decide +kernel
theorem puT_idx : IsIdx puT.desc = true := by decide +kernel
theorem hi1T_idx : IsIdx hi1T.desc = true := by decide +kernel

theorem mk_tape : EndTape mkT.rows 53 33 where
  len := by decide +kernel
  last := by decide +kernel
  far := by decide
  one := by decide +kernel
  five := by decide +kernel
  seven := by decide +kernel
  back := by decide +kernel
  st := by decide +kernel
  low := by decide +kernel
  prev := ⟨33,by decide,by decide +kernel⟩
  third := ⟨29,by decide,by decide,by decide +kernel⟩
theorem ov_tape : EndTape ovT.rows 53 55 where
  len := by decide +kernel
  last := by decide +kernel
  far := by decide
  one := by decide +kernel
  five := by decide +kernel
  seven := by decide +kernel
  back := by decide +kernel
  st := by decide +kernel
  low := by decide +kernel
  prev := ⟨55,by decide,by decide +kernel⟩
  third := ⟨29,by decide,by decide,by decide +kernel⟩
theorem pu_tape : Tape puT.rows 33 35 where
  len := by decide +kernel
  last := by decide +kernel
  far := by decide
  one := by decide +kernel
  five := by decide +kernel
  seven := by decide +kernel
  back := by decide +kernel
  st := by decide +kernel
  low := by decide +kernel
theorem hi_tape : Tape hi1T.rows 178 157 where
  len := by decide +kernel
  last := by decide +kernel
  far := by decide
  one := by decide +kernel
  five := by decide +kernel
  seven := by decide +kernel
  back := by decide +kernel
  st := by decide +kernel
  low := by decide +kernel

/-! ## `cat`, `cap`, `mk`, and one of `one`, `sm` -/

theorem mk_st : OpenRow (rowAt mkT.rows 29) ∧ 33 ∈ (rowAt mkT.rows 53).1 ∧ OpenRow (rowAt mkT.rows 7) := by decide +kernel

theorem mk_needs {S : Con → Prop} (h : LastRow mkT.rows e) (u : e.Uses S) :
    S .mk ∧ S .cap ∧ S .cat ∧ (S .one ∨ S .sm) := by
  obtain ⟨q,V,M,s,k,c,_,_,hc,_⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  all_goals try
    rcases mk_tape.core e (.inl rfl) hc q u with ⟨_,i,l1,l2,l3⟩|⟨a,b,c,_⟩
    · exfalso
      rcases (l3 53 l1 le_rfl).2 33 mk_st.2.1 with z|z|z
      · omega
      · omega
      · exact (l3 29 (by omega) (by omega)).1 mk_st.1
    · assumption
  by_contra no
  obtain ⟨n1,n2⟩ := not_or.mp no
  obtain ⟨F,R,sF,l,z⟩ := first_put n1 n2 9 e hc u
  exact single_st (m:=5) sF (by omega) (Stand.all (z.symm.trans q)).left (i:=7) (by omega)
    (show 7 < 5+(F 9).length by omega) mk_st.2.2

/-! ## `ovr` -/

theorem ov_end : ∀ i < 54, 51 < i → ∀ y ∈ (rowAt ovT.rows i).1, y < 5 ∨ 55 ≤ y := by decide +kernel

theorem ov_needs {S : Con → Prop} (h : LastRow ovT.rows e) (u : e.Uses S) : S .ovr := by
  obtain ⟨q,V,M,s,k,c,_,_,hc,_⟩ := h
  rcases ov_tape.core e (.inl rfl) hc q u with ⟨a,_⟩|⟨_,_,_,i,l1,l2,y,hy,y5,yp⟩
  · exact a
  · have := ov_end i (by omega) l2 y hy
    omega

/-! ## `put` -/

theorem puW_amt : puW.inc (pureD .seed) k11 = some [(some .seed,0)] := by krfl
theorem puT_den : puW.den 9 = puT.rows.drop 5 := by decide +kernel

theorem pu_needs {S : Con → Prop} (h : LastRow puT.rows e) (u : e.Uses S) : S .put := by
  obtain ⟨q,V,M,s,k,c,r,hs,hc,ne,_⟩ := h
  by_contra no
  obtain ⟨_,rfl⟩ := same_amt (j:=9) (sd.reads sd_desc) r ins1_key hs puW_amt hc (by decide) ne (by omega)
    (puT_den.trans q.symm)
  have := no_put no r.ok e hs hc u _ _ List.mem_cons_self
  cases this

/-! ## `hi` -/

theorem hi_st : ∀ i < 179, OpenRow (rowAt hi1T.rows i) → i = 1 ∨ i = 5 ∨ i = 7 ∨ i = 75 ∨ i = 114 ∨ i = 153 := by
  decide +kernel
theorem hi_c0 : rowAt hi1T.rows 174 = nodeRow 176 178 := by decide +kernel
theorem hi_c1 : rowAt hi1T.rows 175 = nodeRow 118 179 := by decide +kernel
theorem hi_c3 : rowAt hi1T.rows 177 = nodeRow 11 181 := by decide +kernel
theorem hi_in : ∀ i < 175, 114 ≤ i → ∀ y ∈ (rowAt hi1T.rows i).1, y < 5 ∨ 118 ≤ y := by decide +kernel
theorem hi_last : ∀ q < 175, 153 < q → ∃ y ∈ (rowAt hi1T.rows q).1, 3 ≤ y ∧ y < q+4 ∧ y ≠ 118 := by decide +kernel
theorem hi_153 : OpenRow (rowAt hi1T.rows 153) := by decide +kernel
theorem hi_inW : inW.den 118 = (hi1T.rows.take 175).drop 114 := by decide +kernel
theorem hi_len : hi1T.rows.length = 179 := hi_tape.len

theorem seg_down {A B : ℕ → Pat} (a : Segment A) (b : Segment B) (h : 4 < j) (i : ℕ) (q : A (j+i) = B (j+i)) : A j = B j := by
  have x := a.shift j h j h le_rfl i
  have y := b.shift j h j h le_rfl i
  have z : liftAt j i (A j) = liftAt j i (B j) := by rw [x,y]; exact q
  refine List.map_injective_iff.mpr ?_ z
  rintro ⟨x,n⟩ ⟨y,m⟩ h
  obtain ⟨h,rfl⟩ := Prod.mk.inj h
  refine Prod.ext (List.map_injective_iff.mpr (fun s t h => ?_) h) rfl
  unfold sh at h
  split_ifs at h <;> omega

theorem hi_part (g : s.key = some k) (h : e.inc D k = some c) (ne : c.isEmpty ≠ true) (a : Stand hi1T.rows m (e.den (m+4)))
    (l : m+(e.den (m+4)).length = 175) (q : m = 114) : Part D := by
  subst q
  refine ⟨e,s,k,c,g,h,ne,?_⟩
  have l : 114+(e.den 118).length = 175 := l
  have z : e.den 118 = inW.den 118 := by
    rw [hi_inW,List.drop_take,show 175-114 = (e.den 118).length by omega]
    exact List.prefix_iff_eq_take.mp a
  exact seg_down (word_seg h) ((show Segment inW.den from by
    obtain ⟨w1,h1⟩ := Option.isSome_iff_exists.mp par1_pure
    obtain ⟨P1,d1,_⟩ := Option.bind_eq_some_iff.mp h1
    have hW := inW_amt
    rw [d1,Option.bind_some] at hW
    exact word_seg hW)) (by omega) 39 z

/-- Without `hi`, a word that covers the first closing row contains the inner word as a part with an amount. -/
theorem hi_word {S : Con → Prop} (no : ¬ S .hi) : ∀ (e : Wd) {k : SKey} {c : Cnf} {m : ℕ}, e.Uses S → e.inc D k = some c →
    0 < m → m ≤ 175 → Stand hi1T.rows m (e.den (m+4)) → 175 < m+(e.den (m+4)).length → Part D
  | .cat x y, k, c, m, pl, h, g, l, a, l' => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.den,two] at a l'
    rw [List.length_append] at l'
    by_cases q : 175 < m+(x.den (m+4)).length
    · exact hi_word no x pl.2.1 hu g l a.left q
    · have b := a.right
      rw [show m+4+(x.den (m+4)).length = m+(x.den (m+4)).length+4 by omega] at b l'
      exact hi_word no y pl.2.2 hv (by omega) (by omega) b (by omega)
  | .cap s x, k, c, m, pl, h, g, l, a, l' => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    rw [Wd.den,capStep] at a l'
    rw [List.length_append,List.length_singleton] at l'
    by_cases q : 175 < m+(x.den (m+4)).length
    · exact hi_word no x pl.2 hu g l a.left q
    · have b := a.right.node
      have e : m+(x.den (m+4)).length = 175 := by omega
      rw [e,hi_c1] at b
      exact hi_part hk hu ne a.left e (by have := (node_inj (by omega) (by omega) b).1; omega)
  | .inn s x, k, c, m, pl, h, g, l, a, l' => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    rw [Wd.den,innStep,capStep] at a l'
    rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton] at l'
    by_cases q : 175 < m+(x.den (m+4)).length
    · exact hi_word no x pl.2 hu g l a.left.left q
    · have b := a.left.right.node
      have b' := a.right.node
      rw [List.length_append,List.length_singleton] at b'
      by_cases e : m+(x.den (m+4)).length = 175
      · rw [e,hi_c1] at b
        exact hi_part hk hu ne a.left.left e (by have := (node_inj (by omega) (by omega) b).1; omega)
      · rw [show m+((x.den (m+4)).length+1) = 175 by omega,hi_c1] at b'
        have := (node_inj (by omega) (by omega) b').1
        omega
  | .ptr s x y, k, c, m, pl, h, g, l, a, l' => by
    have st := hi_st m (by omega) (word_st h g a)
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
    by_cases q : 175 < m+(x.den (m+4)).length
    · exact hi_word no x pl.2.1 hu g l w.left q
    have b := w.right
    rw [show m+4+(x.den (m+4)).length = m+(x.den (m+4)).length+4 by omega] at b
    by_cases q' : 175 < m+(two x.den y.den (m+4)).length
    · exact hi_word no y pl.2.2 hv (by omega) (by omega) b (by omega)
    have r := a.left.right.node
    by_cases e : m+(two x.den y.den (m+4)).length = 175
    · rw [e,hi_c1] at r
      have i : (Wd.cat x y).inc D k' = some (cnfAdd u v) := by rw [Wd.inc,hu,Option.bind_some,hv]; rfl
      exact hi_part (e:=.cat x y) hk i ne (by rw [Wd.den]; exact a.left.left) (by rw [Wd.den]; exact e)
        (by have := (node_inj (by omega) (by omega) r).1; omega)
    · rw [show m+(two x.den y.den (m+4)).length = 174 by omega,hi_c0] at r
      have := (node_inj (by omega) (by omega) r).1
      omega
  | .nst s x y z, k, c, m, pl, h, g, l, a, l' => by
    have st := hi_st m (by omega) (word_st h g a)
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    have total := a.len (Wd.pos _ _)
    rw [hi_len] at total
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
    by_cases c1 : 175 < q1
    · exact hi_word no x pl.2.1 hu g l a1 (by omega)
    by_cases c2 : 175 < q2
    · exact hi_word no y pl.2.2.1 hv (by omega) (by omega) a2 (by omega)
    by_cases c3 : 175 < q3
    · exact hi_word no z pl.2.2.2 hw (by omega) (by omega) a3 (by omega)
    exfalso
    have sy := hi_st q1 (by omega) (word_st hv (by omega) a2)
    rcases (by omega : q3 = 175 ∨ q3 = 174 ∨ q3 = 173) with q|q|q
    · rw [q,hi_c1] at r1
      rw [q,hi_c3] at r3
      have := (node_inj (by omega) (by omega) r1).1
      have := (node_inj (by omega) (by omega) r3).1
      omega
    · rw [q,hi_c0] at r1
      have := (node_inj (by omega) (by omega) r1).1
      omega
    · rw [q,hi_c0] at r2
      have := (node_inj (by omega) (by omega) r2).1
      omega
  | .hi _ _ _, _, _, _, pl, _, _, _, _, _ => absurd pl.1 no
  | .ovr s x X n, k, c, m, pl, h, g, l, a, l' => by
    have st := hi_st m (by omega) (word_st h g a)
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    rw [Wd.den,Product.placed] at a l'
    rw [List.length_append,relabel_len] at l'
    by_cases q : 175 < m+(x.den (m+4)).length
    · exact hi_word no x pl.2 hu g l a.left q
    · have no' := fun i => letter_ref (i:=i) g (x.pos _) a.right
      have q1 : 153 < m+(x.den (m+4)).length := by
        by_contra z
        exact (no' 153 (by omega) (by omega)).1 hi_153
      have r := (no' 175 (by omega) (by omega)).2 118 (by rw [hi_c1]; exact node_has _ _ (by omega))
      have m75 : m = 114 := by omega
      by_cases e : m+(x.den (m+4)).length = 175
      · exact hi_part hk hu (not_or.mp ne).1 a.left e m75
      · obtain ⟨y,hy,y3,y4,y5⟩ := hi_last (m+(x.den (m+4)).length) (by omega) q1
        have := (no' _ le_rfl (by omega)).2 y hy
        omega
  | .mk s w p v, k, c, m, pl, h, g, l, a, l' => by
    rw [Wd.inc] at h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.mk_den ht] at a l'
    rw [List.length_append,rowsTo_length] at l'
    by_cases q : 175 < m+(w.den (m+4)).length
    · exact hi_word no w pl.2 hu g l a.left q
    exfalso
    have r := rows_cut (i:=175) a.right (by omega) (by omega)
    obtain ⟨u1,i,li,mi,y,hy,y5,yl⟩ := mkpos_dS w p (m+4) (by omega) ht
    rw [hi_c1] at r
    have cu := (node_inj (by omega) (by omega) r).1
    rw [a.left.get li] at hy
    have := hi_in (m+i) (by omega) (by omega) y hy
    omega
  | .one s, k, c, m, pl, h, g, l, a, l' => by
    have st := hi_st m (by omega) (word_st h g a)
    exfalso
    have rf := word_ref h (j:=m+4) (by omega) (a.mem (i:=175) l l') (y:=118) (by rw [hi_c1]; exact node_has _ _ (by omega))
    rw [Wd.den] at a l'
    exact single_st s.single g a (i:=153) (by omega) (by omega) hi_153
  | .put s X, k, c, m, pl, h, g, l, a, l' => by
    have st := hi_st m (by omega) (word_st h g a)
    exfalso
    have rf := word_ref h (j:=m+4) (by omega) (a.mem (i:=175) l l') (y:=118) (by rw [hi_c1]; exact node_has _ _ (by omega))
    rw [Wd.den] at a l'
    exact single_st (s.single.placed _) g a (i:=153) (by omega) (by omega) hi_153
  | .sm s X n, k, c, m, pl, h, g, l, a, l' => by
    have st := hi_st m (by omega) (word_st h g a)
    exfalso
    have rf := word_ref h (j:=m+4) (by omega) (a.mem (i:=175) l l') (y:=118) (by rw [hi_c1]; exact node_has _ _ (by omega))
    rw [Wd.den] at a l'
    exact single_st (s.single.placed _) g a (i:=153) (by omega) (by omega) hi_153

/-- Without `hi`, the word is not one closed row. -/
theorem hi_shut {S : Con → Prop} (no : ¬ S .hi) (pl : e.Uses S) (sh : e.shut = true) (h : e.inc D k = some c)
    (q : e.den 9 = hi1T.rows.drop 5) : False := by
  have τ := hi_tape
  have a : Stand hi1T.rows 5 (e.den (5+4)) := Stand.all q
  have q : e.den (5+4) = hi1T.rows.drop 5 := q
  have total := congrArg List.length q
  rw [List.length_drop,hi_len] at total
  cases e with
  | one s => cases sh
  | put s X => cases sh
  | sm s X n => cases sh
  | cat x y => cases sh
  | hi _ _ _ => exact no pl.1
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
    rw [show 5+(two x.den y.den (5+4)).length = 177 by omega,hi_c3] at b
    have := (node_inj (by omega) (by omega) b).1; omega
  | nst s x y z =>
    rw [Wd.den,nestS] at q a
    simp only [← List.append_assoc] at q a
    have l := (Stand.end_of τ q (by omega)).1
    rw [List.length_append,List.length_singleton] at l
    have b := a.left.right.node
    rw [show ∀ x, 5+(x+1) = 178 → 5+x = 177 from fun x h => by omega,hi_c3] at b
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
    have r := (no' 178 (by omega) (by omega)).2 157 (by rw [τ.last]; exact node_has _ _ (by omega))
    exact (no' 153 (by omega) (by omega)).1 hi_153
  | mk s w p v =>
    rw [Wd.inc] at h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.mk_den ht] at a total
    rw [List.length_append,rowsTo_length] at total
    have gp := (mkpos_dS w p (5+4) (by omega) ht).1
    have r := rows_cut (i:=178) a.right (by omega) (by omega)
    rw [τ.last] at r
    have cu := (node_inj (by omega) (by omega) r).1
    have lw : 5+(w.den (5+4)).length = 178 := by
      by_contra z
      have r := rows_cut (i:=177) a.right (by omega) (by omega)
      rw [hi_c3] at r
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
      have := hi_st _ (by omega) (word_st hy (by omega) b)
      omega
    | cap s x =>
      rw [Wd.den,capStep] at aw lw
      rw [List.length_append,List.length_singleton] at lw
      have b := aw.right.node
      rw [show 5+(x.den (5+4)).length = 177 by omega,hi_c3] at b
      have := (node_inj (by omega) (by omega) b).1; omega
    | mk s w p' v' =>
      rcases p with _|⟨_|_|_|_,_|⟨_,_⟩⟩ <;> try (simp [Wd.dS] at ht; done)
      rw [Wd.dS] at ht
      obtain ⟨t',h',_⟩ := Option.map_eq_some_iff.mp ht
      rw [Wd.mkpos] at cu
      rw [Wd.mk_den h'] at aw lw
      rw [List.length_append,rowsTo_length] at lw
      have r := rows_cut (i:=177) aw.right (by omega) (by omega)
      rw [hi_c3] at r
      have := (node_inj (by omega) (by omega) r).1
      omega
    | _ => simp [Wd.dS] at ht

theorem hi_needs {S : Con → Prop} (h : LastRow hi1T.rows e) (u : e.Uses S) : S .hi := by
  obtain ⟨q,V,M,s,k,c,_,_,hc,_,b⟩ := h
  by_contra no
  rcases b with rfl|b
  · refine part_false (hi_word no e (m:=5) u hc (by omega) (by omega) (Stand.all q) ?_)
    have l := congrArg List.length q
    rw [List.length_drop,hi_len] at l
    change 175 < 5+(e.den 9).length
    omega
  · exact hi_shut no u b hc q

/-! ## Which sets of constructors are enough -/

/-- With the constructors in `S`, used at every depth, every described tree has a described tree with the same rows. -/
def Enough (S : Con → Prop) : Prop := ∀ t : Tr, t.desc.isSome = true →
  ∃ t' : Tr, t'.rows = t.rows ∧ t'.desc.isSome = true ∧ t'.Built S

theorem last_uses {S : Con → Prop} (h : Enough S) (τ : Tape T n p) (X : Tr) (hX : IsIdx X.desc = true)
    (dX : X.desc.isSome = true) (rX : X.rows = T) : ∃ w, LastRow T w ∧ w.Uses S := by
  obtain ⟨t,r,d,b⟩ := h X dX
  obtain ⟨w,hw,l⟩ := tape_row τ hX rX t d (r.trans rX)
  exact ⟨w,l,Tr.word_uses b hw⟩

mutual
theorem Tr.built_mono {S S' : Con → Prop} (q : ∀ x, S x → S' x) : ∀ t : Tr, t.Built S → t.Built S'
  | .leaf _ _, _ => by rw [Tr.Built]; trivial
  | .src _, _ => by rw [Tr.Built]; trivial
  | .stub U, h => by rw [Tr.Built] at h ⊢; exact U.built_mono q h
  | .row _ U s w, h => by
    rw [Tr.Built] at h ⊢; exact ⟨U.built_mono q h.1,s.built_mono q h.2.1,w.built_mono q h.2.2⟩
  | .big _ U X s w, h => by
    rw [Tr.Built] at h ⊢
    exact ⟨U.built_mono q h.1,X.built_mono q h.2.1,s.built_mono q h.2.2.1,w.built_mono q h.2.2.2⟩
theorem Sp.built_mono {S S' : Con → Prop} (q : ∀ x, S x → S' x) : ∀ s : Sp, s.Built S → s.Built S'
  | .eps, _ => by rw [Sp.Built]; trivial
  | .ins _ a b, h => by rw [Sp.Built] at h ⊢; exact ⟨a.built_mono q h.1,b.built_mono q h.2⟩
theorem Wd.built_mono {S S' : Con → Prop} (q : ∀ x, S x → S' x) : ∀ e : Wd, e.Built S → e.Built S'
  | .one s, h => by rw [Wd.Built] at h ⊢; exact ⟨q _ h.1,s.built_mono q h.2⟩
  | .put s X, h => by rw [Wd.Built] at h ⊢; exact ⟨q _ h.1,s.built_mono q h.2.1,X.built_mono q h.2.2⟩
  | .sm s _ _, h => by rw [Wd.Built] at h ⊢; exact ⟨q _ h.1,s.built_mono q h.2⟩
  | .cat a b, h => by rw [Wd.Built] at h ⊢; exact ⟨q _ h.1,a.built_mono q h.2.1,b.built_mono q h.2.2⟩
  | .cap s a, h => by rw [Wd.Built] at h ⊢; exact ⟨q _ h.1,s.built_mono q h.2.1,a.built_mono q h.2.2⟩
  | .inn s a, h => by rw [Wd.Built] at h ⊢; exact ⟨q _ h.1,s.built_mono q h.2.1,a.built_mono q h.2.2⟩
  | .ptr s a b, h => by
    rw [Wd.Built] at h ⊢; exact ⟨q _ h.1,s.built_mono q h.2.1,a.built_mono q h.2.2.1,b.built_mono q h.2.2.2⟩
  | .ovr s a _ _, h => by rw [Wd.Built] at h ⊢; exact ⟨q _ h.1,s.built_mono q h.2.1,a.built_mono q h.2.2⟩
  | .nst s a b c, h => by
    rw [Wd.Built] at h ⊢
    exact ⟨q _ h.1,s.built_mono q h.2.1,a.built_mono q h.2.2.1,b.built_mono q h.2.2.2.1,c.built_mono q h.2.2.2.2⟩
  | .hi s w _, h => by rw [Wd.Built] at h ⊢; exact ⟨q _ h.1,s.built_mono q h.2.1,w.built_mono q h.2.2⟩
  | .mk s w _ _, h => by rw [Wd.Built] at h ⊢; exact ⟨q _ h.1,s.built_mono q h.2.1,w.built_mono q h.2.2⟩
end

/-- **Exactly which constructors are needed**: a set of constructors is enough if and only if it contains `put`, `cat`,
`cap`, `ovr`, `hi`, `mk` and at least one of `one`, `sm`. -/
theorem enough_iff (S : Con → Prop) : Enough S ↔
    S .put ∧ S .cat ∧ S .cap ∧ S .ovr ∧ S .hi ∧ S .mk ∧ (S .one ∨ S .sm) := by
  constructor
  · intro h
    obtain ⟨_,a,ua⟩ := last_uses h mk_tape.toTape mkT mkT_idx mkT_desc rfl
    obtain ⟨_,b,ub⟩ := last_uses h ov_tape.toTape ovT ovT_idx ovT_desc rfl
    obtain ⟨_,c,uc⟩ := last_uses h pu_tape puT puT_idx puT_desc rfl
    obtain ⟨_,d,ud⟩ := last_uses h hi_tape hi1T hi1T_idx hi1T_desc rfl
    obtain ⟨x1,x2,x3,x4⟩ := mk_needs a ua
    exact ⟨pu_needs c uc,x3,x2,ov_needs b ub,hi_needs d ud,x1,x4⟩
  · rintro ⟨a,b,c,d,e,f,g⟩ t h
    obtain ⟨z,hz⟩ : ∃ z : Bool, S (if z = true then .one else .sm) :=
      g.elim (fun g => ⟨true,g⟩) fun g => ⟨false,g⟩
    obtain ⟨t',r,q,p⟩ := red_tree z t h
    refine ⟨t',r,by rw [q]; exact h,t'.built_mono (fun x hx => ?_) p⟩
    rcases hx with hx|rfl
    · cases x <;> first | exact absurd hx id | assumption
    · exact hz

/-! ## `hi` and `nst` -/

/-- The rows of `holeT` with `hi` in place of `nst`. -/
def holeH : Tr := .row .opn sd topS
  (.cat (.one .eps) (.hi topS (.cat (.one topS) (.cat (.one lowS1) (.one ins1))) 0))
theorem holeH_desc : holeH.desc.isSome = true := by decide +kernel
theorem holeH_rows : holeH.rows = holeT.rows := by decide +kernel
theorem holeH_built : holeH.Built fun x => x = .one ∨ x = .cat ∨ x = .hi := by
  simp [holeH,Tr.Built,Sp.Built,Wd.Built,topS,lowS1,ins1,sd,par1,par2]

/-- **`hi` is not redundant for trees without `nst`**: `holeH` has only `one`, `cat`, `hi`, at every depth. -/
theorem hi_not_redundant : ¬ ∀ t : Tr, t.desc.isSome = true → t.Built (fun x => x ≠ .nst) →
    ∃ t' : Tr, t'.rows = t.rows ∧ t'.desc.isSome = true ∧ t'.Pure := fun h => by
  obtain ⟨t',r,d,p⟩ := h holeH holeH_desc (holeH.built_mono (fun x hx => by
    rcases hx with rfl|rfl|rfl <;> decide) holeH_built)
  exact hole_last_word t' (t'.last_of_pure p) d (r.trans holeH_rows)

/-- **`nst` is expressible by the others, `hi` is not**, even with `nst`. -/
theorem nst_hi : Enough (fun x => x ≠ .nst) ∧ ¬ Enough (fun x => x ≠ .hi) :=
  ⟨(enough_iff _).mpr ⟨by decide,by decide,by decide,by decide,by decide,by decide,.inl (by decide)⟩,
    fun h => ((enough_iff _).mp h).2.2.2.2.1 rfl⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

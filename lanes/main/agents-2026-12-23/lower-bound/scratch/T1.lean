import LogicUnity.CrossRepo.RoadCrossRootUniqRange
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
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

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open RawBLPWellFormed RawAffineTransient RawOrderedCopy
open LogicUnity.Lanes.AstraA8.Five (stable_M short_case)
open LogicUnity.CrossRepo.RawStableSweep (M_stabilizes)

variable {Q : Pat}
/-! ## Paths of calls with their length -/

/-- `Q` is reached from `P` by `n` calls with one result (`Unary`). -/
inductive CallN : ℕ → Pat → Pat → Prop
  | here (P : Pat) : CallN 0 P P
  | step {n : ℕ} {P P' Q : Pat} : Unary P P' → CallN n P' Q → CallN (n+1) P Q

theorem calls_of {P Q : Pat} (h : Relation.ReflTransGen Unary P Q) : ∃ n, CallN n P Q := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0,.here _⟩
  | head u _ ih => obtain ⟨n,h⟩ := ih; exact ⟨n+1,.step u h⟩

theorem CallN.gen {P Q : Pat} {n : ℕ} (h : CallN n P Q) : Relation.ReflTransGen Unary P Q := by
  induction h with
  | here => exact .refl
  | step u _ ih => exact .head u ih

open private M_extends copied_extends comp_after complete_extends from LogicUnity.Lanes.AstraA2.Prefix

/-- A stable part `D` stays, or the path goes through `D`. -/
theorem CallN.stay {D P Q : Pat} {n : ℕ} (s : Stable D) (h : CallN n P Q) (p : D <+: P) : D <+: Q ∨ ∃ m, m ≤ n ∧ CallN m D Q := by
  induction h with
  | here => exact .inl p
  | @step n P P' Q u h ih =>
    by_cases e : D = P
    · subst e; exact .inr ⟨n+1,le_rfl,.step u h⟩
    have d : D <+: P.dropLast := by
      obtain ⟨t,rfl⟩ := p
      have ht : t ≠ [] := fun q => e (by simp [q])
      rw [← List.dropLast_append_getLast ht,← List.append_assoc,List.dropLast_concat]
      exact List.prefix_append ..
    have q : D <+: P' := by
      rcases u with ⟨_,rfl⟩|⟨_,m⟩|⟨_,rfl⟩
      · exact d
      · exact M_extends d s m
      · exact d
    rcases ih q with a|⟨m,l,a⟩
    · exact .inl a
    · exact .inr ⟨m,by omega,a⟩

/-- The path from a limit row over a row from 3 on is at its end. -/
theorem lim_case {D : Pat} {s : ℕ} (n : ℕ) (b : base <+: D) (h : 0 < s) : Raw.case (D++[limRow s n]) = .limit := by
  obtain ⟨K,rfl⟩ := b
  have e : limRow s n = nodeRow s n := by unfold nodeRow limRow; rw [if_neg (by omega)]
  rw [e,case_node,if_neg (by omega)]

theorem lim_end {D Q : Pat} {s i n : ℕ} (b : base <+: D) (hs : 0 < s) (h : CallN n (D++[limRow s i]) Q) : Q = D++[limRow s i] := by
  have c := lim_case i b hs
  cases h with
  | here => rfl
  | step u _ => rcases u with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [c] at e <;> cases e

/-- One call: without the last row, or the copy. -/
theorem unary_cases {C P' : Pat} {r : Row × ℕ} (u : Unary (C++[r]) P') : P' = C ∨ (M (C++[r]) = some P' ∧ ∃ P₀, copied (C++[r]) = some P₀) := by
  rcases u with ⟨_,rfl⟩|⟨_,m⟩|⟨_,rfl⟩
  · exact .inl List.dropLast_concat
  · obtain ⟨z,hz,_⟩ := Option.map_eq_some_iff.mp m
    exact .inr ⟨m,z,hz⟩
  · exact .inl List.dropLast_concat

/-! ## The copied entries -/

/-- Where an entry goes: rows below the head stay, all others go up. -/
theorem apEntry_up {n x y : ℕ} {t : Row} {l : ℕ} (w : RowAt n (t,l)) (h : apEntry t l x = some y) :
    (x < t.headD 0 ∧ y = x) ∨ (t.headD 0 ≤ x ∧ x < y ∧ cutLo (t,l) ≤ y ∧
      (x < cutLo (t,l) → y < n ∧ (cutHi (t,l) ≤ y ∨ (x = t.headD 0 ∧ y = cutLo (t,l)))) ∧ (cutLo (t,l) ≤ x → y+cutLo (t,l) = n+x)) := by
  have inc : t.Pairwise (·<·) := w.increasing
  have own : fromEnd t 2 = n := w.own
  have c := cuts w
  have fit : l+2 ≤ t.length := w.step_fits
  have l0 : 0 < l := w.step_pos
  have big : t.length ≤ 2*l+2 := by
    have := w.step
    simp only [StepAllowed] at this; omega
  have mono : ∀ i j, i < j → j < t.length → t.getD i 0 < t.getD j 0 := by
    intro i j a b
    rw [List.getD_eq_getElem _ _ b,List.getD_eq_getElem _ _ (a.trans b)]
    exact List.pairwise_iff_getElem.mp inc _ _ _ _ a
  have mono' : ∀ i j, i ≤ j → j < t.length → t.getD i 0 ≤ t.getD j 0 := fun i j a b => by
    rcases a.eq_or_lt with rfl|a
    · exact le_rfl
    · exact (mono i j a b).le
  change cutLo (t,l) < cutHi (t,l) ∧ cutHi (t,l) ≤ n at c
  unfold apEntry at h
  split at h
  · cases h
  split at h
  · next a => exact .inl ⟨a,(Option.some.inj h).symm⟩
  next a =>
  right
  refine ⟨not_lt.mp a,?_⟩
  split at h
  · next b =>
    split at h
    · next mem =>
      have hi : t.idxOf x < t.length := List.idxOf_lt_length_iff.mpr mem
      have ex : t.getD (t.idxOf x) 0 = x := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_idxOf hi
      generalize t.idxOf x = i at *
      have ey : t.getD (i+l) 0 = y := Option.some.inj h
      have il : i < t.length-(l+2) := by
        by_contra k
        have := mono' (t.length-(l+2)) i (by omega) hi
        rw [ex] at this
        change x < t.getD (t.length-(l+2)) 0 at b
        omega
      have e1 : cutLo (t,l) = t.getD (t.length-(l+2)) 0 := rfl
      have e2 : cutHi (t,l) = t.getD (t.length-(l+1)) 0 := rfl
      have e3 : n = t.getD (t.length-2) 0 := own.symm
      have a1 := mono i (i+l) (by omega) (by omega)
      have a2 := mono' (t.length-(l+2)) (i+l) (by omega) (by omega)
      have a3 := mono (i+l) (t.length-2) (by omega) (by omega)
      refine ⟨by omega,by omega,fun _ => ⟨by omega,?_⟩,fun k => ?_⟩
      · by_cases z : t.length-(l+1) ≤ i+l
        · left; have := mono' _ _ z (by omega); omega
        · right
          have i0 : i = 0 := by omega
          subst i0
          refine ⟨by rw [head_getD]; exact ex.symm,?_⟩
          rw [e1,← ey]; congr 1; omega
      · change x < cutLo (t,l) at b; omega
    · cases h
  · next b =>
    have : fromEnd t 2+x-fromEnd t (l+2) = y := Option.some.inj h
    have b' : ¬ x < cutLo (t,l) := b
    rw [own] at this
    change n+x-cutLo (t,l) = y at this
    refine ⟨by omega,by omega,fun k => absurd k b',fun _ => by omega⟩

/-- The rows a copying row writes. -/
theorem copied_rows {C P₀ : Pat} {r : Row × ℕ} (v : Valid (C++[r])) (h : copied (C++[r]) = some P₀) :
    ∃ I : Pat, P₀ = C++I ∧ I.length = cutHi r-cutLo r ∧ 0 < cutLo r ∧ ∀ (k : ℕ) (y : Row × ℕ), I[k]? = some y →
      ∃ x, C[cutLo r-1+k]? = some x ∧ remap r x = some y := by
  have w : RowAt (C.length+1) r := by
    have := v.rows C.length (by simp)
    simpa using this
  have c := cuts w
  obtain ⟨t,l⟩ := r
  have lb := v.base_len
  unfold copied at h
  split at h
  · cases h
  rw [List.getLast?_concat] at h
  change (if t.length < l+2 ∨ cutLo (t,l) < 1 then none else
    (optMap (remap (t,l)) (spanRows (C++[(t,l)]) (t,l))).map ((C++[(t,l)]).dropLast++·)) = _ at h
  split at h
  · cases h
  next ok =>
  obtain ⟨W,hW,rfl⟩ := Option.map_eq_some_iff.mp h
  have pos : 0 < cutLo (t,l) := by omega
  rw [span_snoc pos c.1 c.2] at hW
  have rel := optMap_rel _ hW
  have len : (spanRows C (t,l)).length = cutHi (t,l)-cutLo (t,l) := by
    unfold spanRows
    rw [List.length_take,List.length_drop]; omega
  refine ⟨W,by rw [List.dropLast_concat],by rw [← rel.length_eq,len],pos,fun k y hy => ?_⟩
  obtain ⟨kW,rfl⟩ := List.getElem?_eq_some_iff.mp hy
  have kS : k < (spanRows C (t,l)).length := by rw [rel.length_eq]; exact kW
  refine ⟨(spanRows C (t,l))[k],?_,rel.get kS kW⟩
  have := List.getElem?_eq_getElem kS
  rw [← this]
  unfold spanRows
  rw [List.getElem?_take_of_lt (by rw [len] at kS; exact kS),List.getElem?_drop]

theorem remap_lim {r z : Row × ℕ} {s j : ℕ} (h : remap r (limRow s j) = some z) : ∃ a b c d e f, z = ([a,b,c,d,e,f],3) ∧
    apEntry r.1 r.2 0 = some a ∧ apEntry r.1 r.2 1 = some b ∧ apEntry r.1 r.2 2 = some c ∧ apEntry r.1 r.2 s = some d := by
  unfold remap ap at h
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  split at hu
  · cases hu
  have q := optMap_rel _ hu
  simp only [limRow] at q
  rcases q with _|⟨h0,q⟩; rcases q with _|⟨h1,q⟩; rcases q with _|⟨h2,q⟩; rcases q with _|⟨h3,q⟩
  rcases q with _|⟨h4,q⟩; rcases q with _|⟨h5,q⟩; cases q
  exact ⟨_,_,_,_,_,_,rfl,h0,h1,h2,h3⟩

theorem remap_four {r z : Row × ℕ} {a b c d l : ℕ} (h : remap r ([a,b,c,d],l) = some z) : ∃ a' b' c' d', z = ([a',b',c',d'],l) ∧
    apEntry r.1 r.2 a = some a' ∧ apEntry r.1 r.2 b = some b' := by
  unfold remap ap at h
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  split at hu
  · cases hu
  have q := optMap_rel _ hu
  rcases q with _|⟨h0,q⟩; rcases q with _|⟨h1,q⟩; rcases q with _|⟨h2,q⟩; rcases q with _|⟨h3,q⟩; cases q
  exact ⟨_,_,_,_,rfl,h0,h1⟩

/-! ## Flat tapes -/

/-- **Flat tapes**: after the stem the rows 4 and 5 of the class, then limit rows over rows from 5 on, and rows `(3,4,j,j+1)/1`. -/
def FlatTape (Q : Pat) : Prop := stem++firstTwo <+: Q ∧ ∀ i x, 5 ≤ i → Q[i]? = some x →
  (∃ s, 5 ≤ s ∧ s ≤ i ∧ x = limRow s (i+1)) ∨ x = BOGainMultiplication.stub (i+1)

theorem pre_get {D Q : Pat} (p : D <+: Q) {i : ℕ} {x : Row × ℕ} (h : D[i]? = some x) : Q[i]? = some x := by
  obtain ⟨t,rfl⟩ := p
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem FlatTape.at (f : FlatTape Q) {i : ℕ} {x : Row × ℕ} (h : Q[i]? = some x) (hi : 3 ≤ i) :
    (i = 3 ∧ x = limRow 3 4) ∨ (i = 4 ∧ x = BOGainMultiplication.stub 5) ∨
    (5 ≤ i ∧ ((∃ s, 5 ≤ s ∧ s ≤ i ∧ x = limRow s (i+1)) ∨ x = BOGainMultiplication.stub (i+1))) := by
  by_cases a : 5 ≤ i
  · exact .inr (.inr ⟨a,f.2 i x a h⟩)
  obtain ⟨t,rfl⟩ := f.1
  rw [List.getElem?_append_left (by simp [stem,base,firstTwo,Above.leaf]; omega)] at h
  rcases (show i = 3 ∨ i = 4 by omega) with rfl|rfl
  · exact .inl ⟨rfl,(Option.some.inj h).symm⟩
  · exact .inr (.inl ⟨rfl,(Option.some.inj h).symm⟩)

theorem FlatTape.len (f : FlatTape Q) : 5 ≤ Q.length := f.1.length_le

/-- The completions keep a stable part. -/
theorem keep_pre {D z : Pat} (he : D <+: z) (hs : Stable D) :
    D <+: ((List.range z.length).reverse.filter (fun k => suitable (z.getD k ([],0)).1)).foldl (fun acc k => fullcomp acc (k+1)) z := by
  apply complete_extends he hs
  intro k hk hlt
  have H := (List.mem_filter.mp hk).2
  obtain ⟨t,rfl⟩ := he
  simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left hlt] using H

theorem apEntry_low {n x y : ℕ} {t : Row} {l : ℕ} (w : RowAt n (t,l)) (hx : x < t.headD 0) (h : apEntry t l x = some y) : y = x := by
  rcases apEntry_up w h with ⟨_,e⟩|⟨a,_⟩
  · exact e
  · omega

theorem four_root {a b p q : ℕ} (h : a < b) (k : b ≤ p) : apEntry [a,b,p,q] 1 a = some b := by
  simp only [apEntry,fromEnd]
  simp only [List.length_cons,List.length_nil,List.getD_cons_succ,List.getD_cons_zero,List.headD_cons,Nat.reduceAdd,Nat.reduceSub]
  rw [if_neg (by omega),if_neg (by omega),if_pos h,if_pos (by simp)]
  simp

/-! ## The two cases that end a path -/

theorem snoc_of_get {D : Pat} (h : 0 < D.length) : ∃ D' x, D = D'++[x] ∧ D[D.length-1]? = some x := by
  have n : D ≠ [] := List.ne_nil_of_length_pos h
  exact ⟨D.dropLast,D.getLast n,(List.dropLast_append_getLast n).symm,by rw [← List.getLast?_eq_getElem?,List.getLast?_eq_getLast_of_ne_nil n]⟩

theorem base_pre {D Q : Pat} (f : FlatTape Q) (p : D <+: Q) (h : 2 ≤ D.length) : base <+: D := by
  refine List.prefix_of_prefix_length_le ?_ p (by simpa [base] using h)
  exact (show base <+: stem++firstTwo from ⟨(stem++firstTwo).drop 2,by decide⟩).trans f.1

/-- A row `(3,4,j,j+1)/1` after a flat part leads to no flat tape with more rows. -/
theorem stub_dead (f : FlatTape Q) : ∀ (n : ℕ) (D : Pat), Stable D → D <+: Q → 4 ≤ D.length →
    Valid (D++[BOGainMultiplication.stub (D.length+1)]) → CallN n (D++[BOGainMultiplication.stub (D.length+1)]) Q → Q.length ≤ D.length+1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D st p l4 v h
  have bD := base_pre f p (by omega)
  cases h with
  | here => simp
  | @step n _ P' _ u h =>
    rcases unary_cases u with hP|⟨m,P₀,cp⟩
    · rw [hP] at h
      obtain ⟨D',x,e,gx⟩ := snoc_of_get (D:=D) (by omega)
      have lD : D.length = D'.length+1 := by rw [e]; simp
      have gQ := pre_get p gx
      have pD : D' <+: Q := (show D' <+: D from ⟨[x],e.symm⟩).trans p
      have vD : Valid D := RawBLPWellFormed.Valid.prefix v bD (List.prefix_append ..)
      have sD : Stable D' := stable_prefix vD st ⟨[x],e.symm⟩
      rcases f.at gQ (by omega) with ⟨_,rfl⟩|⟨i,rfl⟩|⟨i,⟨s,s5,_,rfl⟩|rfl⟩
      · rw [e] at h
        rw [lim_end (base_pre f pD (by omega)) (by decide) h]; simp; omega
      · have i' : D'.length = 4 := by omega
        rw [e] at h vD
        have := ih n (by omega) D' sD pD (by omega) (by rw [i']; exact vD) (by rw [i']; exact h)
        omega
      · rw [e] at h
        rw [lim_end (base_pre f pD (by omega)) (by omega) h]; simp; omega
      · have i' : D.length-1+1 = D'.length+1 := by omega
        rw [i'] at e
        rw [e] at h vD
        have := ih n (by omega) D' sD pD (by omega) vD h
        omega
    · obtain ⟨I,rfl,lI,_,g⟩ := copied_rows v cp
      have lo : cutLo (BOGainMultiplication.stub (D.length+1)) = 4 := rfl
      have hi : cutHi (BOGainMultiplication.stub (D.length+1)) = D.length+1 := rfl
      rw [lo] at g lI; rw [hi] at lI
      cases I with
      | nil => simp at lI; omega
      | cons y I =>
        obtain ⟨x,gx,rx⟩ := g 0 y rfl
        have gQ := pre_get p gx
        have ex : x = limRow 3 4 := by
          rcases f.at gQ (by omega) with ⟨_,rfl⟩|⟨i,_⟩|⟨i,_⟩
          · rfl
          · omega
          · omega
        subst ex
        obtain ⟨a,b,c,d,e,k,rfl,h0,h1,h2,h3⟩ := remap_lim rx
        have w : RowAt (D.length+1) ([3,4,D.length+1,D.length+1+1],1) := by
          have := v.rows D.length (by simp)
          simpa [BOGainMultiplication.stub] using this
        have q0 := apEntry_low w (show 0 < 3 by decide) h0
        have q1 := apEntry_low w (show 1 < 3 by decide) h1
        have q2 := apEntry_low w (show 2 < 3 by decide) h2
        have q3 : 4 = d := Option.some.inj ((four_root (by decide) (by omega)).symm.trans h3)
        subst q0 q1 q2; subst q3
        have vP : Valid (D++([0,1,2,4,e,k],3)::I) := copied_valid v cp
        have vP' := M_valid v m
        have sP' := M_stabilizes v m
        have w' : RowAt (D.length+1) ([0,1,2,4,e,k],3) := by
          have := vP.rows D.length (by simp)
          simpa using this
        have e1 : e = D.length+1 := w'.own
        have e2 : k = D.length+1+1 := w'.next
        subst e1 e2
        have s1 : Stable (D++[limRow 4 (D.length+1)]) := stable_append_unsuitable st (by simp [suitable,limRow])
        have pp : D++[limRow 4 (D.length+1)] <+: P' := by
          obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp m
          rw [cp] at hz
          obtain rfl := Option.some.inj hz
          have he : D++[limRow 4 (D.length+1)] <+: D++([0,1,2,4,D.length+1,D.length+1+1],3)::I := ⟨I,by simp [limRow]⟩
          exact keep_pre he s1
        rcases h.stay s1 pp with q|⟨m',_,q⟩
        · have := pre_get q (i:=D.length) (x:=limRow 4 (D.length+1)) (by simp)
          rcases f.at this (by omega) with ⟨i,_⟩|⟨_,i⟩|⟨_,⟨s,s5,_,i⟩|i⟩
          · omega
          · simp [limRow,BOGainMultiplication.stub] at i
          · simp [limRow] at i; omega
          · simp [limRow,BOGainMultiplication.stub] at i
        · rw [lim_end bD (by decide) q]; simp

theorem last_row {D : Pat} {r : Row × ℕ} (v : Valid (D++[r])) : RowAt (D.length+1) r := by
  have := v.rows D.length (by simp)
  simpa using this

/-- Rows copied from the fourth row on have even length, so nothing is completed. -/
theorem even_copy (f : FlatTape Q) {C P' P₀ : Pat} {r : Row × ℕ} (v : Valid (C++[r])) (st : Stable C) (p : C <+: Q) (lo : 4 ≤ cutLo r)
    (cp : copied (C++[r]) = some P₀) (m : M (C++[r]) = some P') : P' = P₀ ∧ Stable P₀ := by
  obtain ⟨I,rfl,_,_,g⟩ := copied_rows v cp
  have ev : ∀ y ∈ I, suitable y.1 = false := by
    intro y my
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp my
    obtain ⟨x,gx,rx⟩ := g k y hk
    rcases f.at (pre_get p gx) (by omega) with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,⟨s,_,_,rfl⟩|rfl⟩
    · obtain ⟨_,_,_,_,_,_,rfl,_⟩ := remap_lim rx; simp [suitable]
    · obtain ⟨_,_,_,_,rfl,_⟩ := remap_four rx; simp [suitable]
    · obtain ⟨_,_,_,_,_,_,rfl,_⟩ := remap_lim rx; simp [suitable]
    · obtain ⟨_,_,_,_,rfl,_⟩ := remap_four rx; simp [suitable]
  have s : Stable (C++I) := by
    intro tail x mx hx
    rcases List.mem_append.mp mx with k|k
    · rw [List.append_assoc]; exact st _ _ k hx
    · rw [ev x k] at hx; cases hx
  have := stable_M (copied_valid v cp) s cp
  exact ⟨Option.some.inj (m.symm.trans this),s⟩

/-- **The second copy.** The row `(a,b,j,j+1)/1` after a flat part that ends in a limit row: the path ends with the copy, or without it. -/
theorem node_end (f : FlatTape Q) {D : Pat} {a b n s i : ℕ} (st : Stable D) (p : D <+: Q) (la : D[D.length-1]? = some (limRow s i)) (hs : 3 ≤ s)
    (l4 : 4 ≤ D.length) (ha : 3 ≤ a) (hb : 4 ≤ b) (hD : b ≤ D.length)
    (v : Valid (D++[([a,b,D.length+1,D.length+2],1)])) (h : CallN n (D++[([a,b,D.length+1,D.length+2],1)]) Q) :
    Q.length ≤ D.length+1 ∨ (Q.length+b = 2*D.length+1 ∧ ∃ P₀, copied (D++[([a,b,D.length+1,D.length+2],1)]) = some P₀) := by
  have bD := base_pre f p (by omega)
  obtain ⟨D',x,e,gx⟩ := snoc_of_get (D:=D) (by omega)
  obtain rfl : limRow s i = x := Option.some.inj (la.symm.trans gx)
  have lD : D.length = D'.length+1 := by rw [e]; simp
  have pD : D' <+: Q := (show D' <+: D from ⟨_,e.symm⟩).trans p
  cases h with
  | here => left; simp
  | @step n _ P' _ u h =>
    rcases unary_cases u with hP|⟨m,P₀,cp⟩
    · left
      rw [hP,e] at h
      rw [lim_end (base_pre f pD (by omega)) (by omega) h]; simp; omega
    · right
      refine ⟨?_,P₀,cp⟩
      have lo : cutLo (([a,b,D.length+1,D.length+2],1) : Row × ℕ) = b := rfl
      have hi : cutHi (([a,b,D.length+1,D.length+2],1) : Row × ℕ) = D.length+1 := rfl
      obtain ⟨rfl,_⟩ := even_copy f v st p (by rw [lo]; exact hb) cp m
      have vP := copied_valid v cp
      obtain ⟨I,rfl,lI,_,g⟩ := copied_rows v cp
      rw [lo] at g lI; rw [hi] at lI
      obtain ⟨I',y,eI,gy⟩ := snoc_of_get (D:=I) (by omega)
      obtain ⟨x,gx',rx⟩ := g _ _ gy
      rw [show b-1+(I.length-1) = D.length-1 by omega,la] at gx'
      obtain rfl := Option.some.inj gx'
      obtain ⟨a0,a1,a2,a3,a4,a5,rfl,h0,h1,h2,h3⟩ := remap_lim rx
      have w := last_row v
      have q0 := apEntry_low w (show 0 < a by omega) h0
      have q1 := apEntry_low w (show 1 < a by omega) h1
      have q2 := apEntry_low w (show 2 < a by omega) h2
      subst q0 q1 q2
      have q3 : 0 < a3 := by
        rcases apEntry_up w h3 with ⟨_,e⟩|⟨_,e,_⟩ <;> omega
      rw [eI,← List.append_assoc] at h vP
      have w' := last_row vP
      have e1 : a4 = (D++I').length+1 := w'.own
      have e2 : a5 = (D++I').length+1+1 := w'.next
      subst e1 e2
      have := lim_end (bD.trans (List.prefix_append ..)) q3 h
      rw [this]
      have l1 := congrArg List.length eI
      simp only [List.length_append,List.length_singleton] at l1 ⊢
      omega

/-! ## A copy of several rows -/

/-- The bound: `c` rows before the last one, `q` rows at the end. -/
def Bd (c q : ℕ) : Prop := q ≤ c+2 ∨ q+4 ≤ 2*c ∨ q+13 ≤ 3*c

theorem four_mem {a b p q x y : ℕ} (h : apEntry [a,b,p,q] 1 x = some y) (l : a < x) (bp : b ≤ p) (pq : p ≤ q) : b ≤ x := by
  by_contra k
  have c2 : fromEnd [a,b,p,q] (1+1) = p := rfl
  have c3 : fromEnd [a,b,p,q] (1+2) = b := rfl
  unfold apEntry at h
  rw [c2,c3,if_neg (by omega),if_neg (by simp; omega),if_pos (by omega)] at h
  split at h
  · next m => simp only [List.mem_cons,List.not_mem_nil,or_false] at m; omega
  · cases h

/-- What the head of the copying row must be if rows of the flat tape are written. -/
theorem head_of_lim (f : FlatTape Q) {t : Row} {l n i s j : ℕ} {z : Row × ℕ} (w : RowAt n (t,l)) (hi : 5 ≤ i)
    (rx : remap (t,l) (limRow s j) = some z) (q : Q[i]? = some z) : 3 ≤ t.headD 0 ∧ ∃ s', z = limRow s' (i+1) ∧ 5 ≤ s' := by
  obtain ⟨a,b,c,d,e,k,rfl,h0,h1,h2,h3⟩ := remap_lim rx
  rcases f.2 i _ hi q with ⟨s',s5,_,e⟩|e
  · refine ⟨?_,s',e,s5⟩
    simp only [limRow,Prod.mk.injEq,List.cons.injEq] at e
    obtain ⟨⟨_,_,rfl,_⟩,_⟩ := e
    rcases apEntry_up w h2 with ⟨e,_⟩|⟨_,e,_⟩
    · exact e
    · omega
  · simp [BOGainMultiplication.stub] at e

theorem head_of_stub (f : FlatTape Q) {t : Row} {l n i j : ℕ} {z : Row × ℕ} (w : RowAt n (t,l)) (hi : 5 ≤ i)
    (rx : remap (t,l) (BOGainMultiplication.stub j) = some z) (q : Q[i]? = some z) : 5 ≤ t.headD 0 := by
  obtain ⟨a,b,c,d,rfl,h0,h1⟩ := remap_four rx
  rcases f.2 i _ hi q with ⟨s',s5,_,e⟩|e
  · simp [limRow] at e
  · simp only [BOGainMultiplication.stub,Prod.mk.injEq,List.cons.injEq] at e
    obtain ⟨⟨_,rfl,_⟩,_⟩ := e
    rcases apEntry_up w h1 with ⟨e,_⟩|⟨_,e,_⟩
    · exact e
    · omega

/-- **A copy of which more than one row stays.** -/
theorem big_copy (f : FlatTape Q) {C I₁ I₂ : Pat} {r y : Row × ℕ} {n : ℕ} (v : Valid (C++[r])) (p : C <+: Q)
    (lo : 4 ≤ cutLo r) (cp : copied (C++[r]) = some (C++(I₁++y::I₂))) (s0 : Stable (C++(I₁++y::I₂))) (ne : 0 < I₁.length) (p1 : C++I₁ <+: Q)
    (h : CallN n (C++I₁++[y]) Q) : Bd C.length Q.length := by
  have v0 := copied_valid v cp
  have w := last_row v
  have cu := cuts w
  obtain ⟨I,eI,lI,_,g⟩ := copied_rows v cp
  obtain rfl := List.append_cancel_left eI
  obtain ⟨t,l⟩ := r
  have hl : t.headD 0 ≤ cutLo (t,l) := head_le_cut w.increasing w.step_fits
  have sD : Stable (C++I₁) := stable_prefix v0 s0 ⟨y::I₂,by simp⟩
  have vD : Valid (C++I₁++[y]) := RawBLPWellFormed.Valid.prefix v0 ((base_pre f p1 (by
    have := v.base_len; simp at this ⊢; omega)).trans (List.prefix_append ..)) ⟨I₂,by simp⟩
  simp only [List.length_append,List.length_cons] at lI
  obtain ⟨L,hL⟩ : ∃ L, C.length = L := ⟨_,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k, I₁.length = k := ⟨_,rfl⟩
  rw [hL] at cu w
  have img : ∀ j z, I₁[j]? = some z → ∃ x, C[cutLo (t,l)-1+j]? = some x ∧ remap (t,l) x = some z ∧ Q[L+j]? = some z := by
    intro j z hz
    have hj := (List.getElem?_eq_some_iff.mp hz).1
    obtain ⟨x,a,b⟩ := g j z (by rw [List.getElem?_append_left hj]; exact hz)
    refine ⟨x,a,b,pre_get p1 ?_⟩
    rw [List.getElem?_append_right (by omega),hL,Nat.add_sub_cancel_left]; exact hz
  have gy : ∃ x, C[cutLo (t,l)-1+k]? = some x ∧ remap (t,l) x = some y := g k y (by rw [List.getElem?_append_right (by omega),hk]; simp)
  obtain ⟨x,gx,rx⟩ := gy
  have kL : cutLo (t,l)+k ≤ L := by
    have := (List.getElem?_eq_some_iff.mp gx).1; omega
  have stubs : ∀ j i, j < k → C[cutLo (t,l)-1+j]? = some (BOGainMultiplication.stub i) → 5 ≤ t.headD 0 := by
    intro j i hj hx
    obtain ⟨x',a,b,c⟩ := img j _ (List.getElem?_eq_getElem (by omega))
    obtain rfl := Option.some.inj (hx.symm.trans a)
    exact head_of_stub f w (by omega) b c
  have row5 : 5 ≤ L → C[4]? = some (BOGainMultiplication.stub 5) := by
    intro h5
    have gC : C[4]? = some C[4] := List.getElem?_eq_getElem (by omega)
    rcases f.at (pre_get p gC) (by omega) with ⟨i,_⟩|⟨_,e⟩|⟨i,_⟩
    · omega
    · rw [gC,e]
    · omega
  have head3 : 3 ≤ t.headD 0 := by
    obtain ⟨x',a,b,c⟩ := img 0 _ (List.getElem?_eq_getElem (by omega))
    rcases f.at (pre_get p a) (by omega) with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,⟨s,_,_,rfl⟩|rfl⟩
    · exact (head_of_lim f w (by omega) b c).1
    · exact (show 3 ≤ 5 by decide).trans (head_of_stub f w (by omega) b c)
    · exact (head_of_lim f w (by omega) b c).1
    · exact (show 3 ≤ 5 by decide).trans (head_of_stub f w (by omega) b c)
  have four : cutLo (t,l) = 4 → k = 1 := by
    intro e
    by_contra k1
    have := stubs 1 5 (by omega) (by rw [e]; exact row5 (by omega))
    omega
  have near : Q.length ≤ L+k+1 → Bd C.length Q.length := by
    intro hq
    rw [hL]
    by_cases e : cutLo (t,l) = 4
    · have := four e; exact .inl (by omega)
    · exact .inr (.inl (by omega))
  have lD : (C++I₁).length = L+k := by rw [List.length_append,hL,hk]
  have wy := last_row vD
  rw [lD] at wy
  have bD : base <+: C++I₁ := base_pre f p1 (by omega)
  have lim : ∀ s i, 3 ≤ s → x = limRow s i → Bd C.length Q.length := by
    rintro s i hs rfl
    obtain ⟨a,b,c,d,e,q,rfl,h0,h1,h2,h3⟩ := remap_lim rx
    have q0 := apEntry_low w (show 0 < t.headD 0 by omega) h0
    have q1 := apEntry_low w (show 1 < t.headD 0 by omega) h1
    have q2 := apEntry_low w (show 2 < t.headD 0 by omega) h2
    have q3 : 0 < d := by rcases apEntry_up w h3 with ⟨_,e⟩|⟨_,e,_⟩ <;> omega
    have e1 : e = L+k+1 := wy.own
    have e2 : q = L+k+1+1 := wy.next
    subst q0 q1 q2 e1 e2
    refine near ?_
    rw [lim_end bD q3 h]; simp; omega
  have node : ∀ i, x = BOGainMultiplication.stub i → Bd C.length Q.length := by
    rintro i rfl
    obtain ⟨a,b,c,d,rfl,h0,h1⟩ := remap_four rx
    have e1 : c = L+k+1 := wy.own
    have e2 : d = L+k+1+1 := wy.next
    subst e1 e2
    by_cases h5 : 5 ≤ t.headD 0
    · have q0 := apEntry_low w (show 3 < t.headD 0 by omega) h0
      have q1 := apEntry_low w (show 4 < t.headD 0 by omega) h1
      subst q0 q1
      have := stub_dead f n (C++I₁) sD p1 (by omega) (by rw [lD]; exact vD) (by rw [lD]; exact h)
      exact near (by omega)
    have ab : a < b := by
      have := wy.increasing
      simp only [Increasing,List.pairwise_cons,List.mem_cons] at this
      exact this.1 b (.inl rfl)
    have a3 : 3 ≤ a := by rcases apEntry_up w h0 with ⟨_,e⟩|⟨_,e,_⟩ <;> omega
    rcases apEntry_up w h1 with ⟨e,_⟩|⟨h4,b4,_,low,high⟩
    · omega
    obtain ⟨z,hz⟩ : ∃ z, I₁[k-1]? = some z := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨x',ga,gb,gc⟩ := img _ _ hz
    have lastz : ∃ s, z = limRow s (L+(k-1)+1) ∧ 5 ≤ s := by
      rcases f.at (pre_get p ga) (by omega) with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,⟨s,_,_,rfl⟩|rfl⟩
      · exact (head_of_lim f w (by omega) gb gc).2
      · exact absurd (head_of_stub f w (by omega) gb gc) h5
      · exact (head_of_lim f w (by omega) gb gc).2
      · exact absurd (head_of_stub f w (by omega) gb gc) h5
    obtain ⟨s,rfl,s5⟩ := lastz
    have la : (C++I₁)[(C++I₁).length-1]? = some (limRow s (L+(k-1)+1)) := by
      rw [lD,List.getElem?_append_right (by omega),hL,show L+k-1-L = k-1 by omega]; exact hz
    have fin := fun hb => node_end f (n:=n) sD p1 la (by omega) (by omega) a3 (by omega) (b:=b) hb (by rw [lD]; exact vD) (by rw [lD]; exact h)
    rw [lD] at fin
    by_cases e4 : cutLo (t,l) = 4
    · have k1 := four e4
      have := high (by omega)
      have bb : b = L+1 := by omega
      rcases fin (by omega) with q|⟨q,_⟩
      · exact near (by omega)
      · exact near (by omega)
    have e5 : cutLo (t,l) ≠ 5 := by
      intro e
      exact h5 (stubs 0 5 (by omega) (by rw [e]; exact row5 (by omega)))
    obtain ⟨bn,c⟩ := low (by omega)
    rcases fin (by omega) with q|⟨q,P₀,cq⟩
    · exact near (by omega)
    rcases c with c|⟨c4,c⟩
    · rw [hL]
      exact .inr (.inr (by omega))
    · exfalso
      have q0 := apEntry_low w (show 3 < t.headD 0 by omega) h0
      subst q0
      have vD' : Valid (C++I₁++[([3,b,L+k+1,L+k+2],1)]) := vD
      obtain ⟨J,_,lJ,_,gJ⟩ := copied_rows vD' cq
      have lo' : cutLo (([3,b,L+k+1,L+k+2],1) : Row × ℕ) = b := rfl
      have hi' : cutHi (([3,b,L+k+1,L+k+2],1) : Row × ℕ) = L+k+1 := rfl
      rw [lo',hi'] at lJ; rw [lo'] at gJ
      obtain ⟨x1,g1,r1⟩ := gJ 0 _ (List.getElem?_eq_getElem (by omega))
      rw [List.getElem?_append_left (by omega)] at g1
      rcases f.at (pre_get p g1) (by omega) with ⟨i,_⟩|⟨i,_⟩|⟨_,⟨s',s5',sb,rfl⟩|rfl⟩
      · omega
      · omega
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,h3⟩ := remap_lim r1
        have := four_mem h3 (by omega) (by omega) (by omega)
        omega
      · have := stubs 0 _ (by omega) (by rw [← c]; exact g1)
        omega
  rcases f.at (pre_get p gx) (by omega) with ⟨_,e⟩|⟨_,e⟩|⟨_,⟨s,s5,_,e⟩|e⟩
  · exact lim _ _ (by decide) e
  · exact node _ e
  · exact lim _ _ (by omega) e
  · exact node _ e

/-! ## A copy that begins in the first three rows -/

theorem remap_rel {r z : Row × ℕ} {s : Row} {l : ℕ} (h : remap r (s,l) = some z) : z.2 = l ∧ List.Forall₂ (fun x y => apEntry r.1 r.2 x = some y) s z.1 := by
  unfold remap ap at h
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  split at hu
  · cases hu
  exact ⟨rfl,optMap_rel _ hu⟩

theorem fold_after {C : Pat} : ∀ (ks : List ℕ) {q : Pat}, C <+: q → (∀ k ∈ ks, C.length ≤ k) → C <+: ks.foldl (fun acc k => fullcomp acc (k+1)) q
  | [], _, h, _ => h
  | k::ks, q, h, a => by
    refine fold_after ks (q:=fullcomp q (k+1)) ?_ fun j m => a j (.tail _ m)
    unfold fullcomp
    split
    · exact h
    · exact comp_after h (a k List.mem_cons_self) _

theorem fold_triv {C : Pat} (s : Stable C) : ∀ (ks : List ℕ) {q : Pat}, C <+: q → (∀ k ∈ ks, k < C.length ∧ suitable (C.getD k ([],0)).1 = true) →
    ks.foldl (fun acc k => fullcomp acc (k+1)) q = q
  | [], _, _, _ => rfl
  | k::ks, q, h, a => by
    obtain ⟨hk,su⟩ := a k List.mem_cons_self
    have gk : C[k]? = some C[k] := List.getElem?_eq_getElem hk
    have t : Triv q C[k] := by
      obtain ⟨xs,rfl⟩ := h
      exact s xs _ (List.getElem_mem hk) (by simpa [List.getD_eq_getElem?_getD,gk] using su)
    rw [List.foldl_cons,fullcomp_triv (pre_get h gk) t]
    exact fold_triv s ks h fun j m => a j (.tail _ m)

/-- The completion of the first row of the copy. -/
theorem comp_split {C I P' : Pat} {z r : Row × ℕ} (s : Stable C) (cp : copied (C++[r]) = some (C++z::I)) (su : suitable z.1 = true)
    (m : M (C++[r]) = some P') : ∃ J, P' = fullcomp (C++z::J) (C.length+1) := by
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp m
  obtain rfl := Option.some.inj (cp.symm.trans hq)
  have e : (C++z::I).length = C.length+1+I.length := by simp; omega
  have gz : ∀ J : Pat, ((C++z::J).getD C.length ([],0)) = z := fun J => by simp [List.getD_eq_getElem?_getD]
  rw [e,List.range_add,List.range_succ,List.reverse_append,List.reverse_append,List.filter_append,List.filter_append,List.foldl_append,List.foldl_append]
  have a1 := fold_after (C:=C++[z]) (((List.range I.length).map (C.length+1+·)).reverse.filter fun k => suitable ((C++z::I).getD k ([],0)).1)
    (q:=C++z::I) ⟨I,by simp⟩ (by
      intro k hk
      have := (List.mem_filter.mp hk).1
      simp only [List.mem_reverse,List.mem_map] at this
      obtain ⟨j,_,rfl⟩ := this
      simp)
  obtain ⟨J,hJ⟩ := a1
  rw [← hJ]
  refine ⟨J,?_⟩
  have fl : ([C.length].reverse.filter fun k => suitable ((C++z::I).getD k ([],0)).1) = [C.length] := by
    rw [List.reverse_singleton,List.filter_cons,gz,if_pos su]; rfl
  rw [fl,List.foldl_cons,List.foldl_nil,List.append_assoc,List.singleton_append]
  refine fold_triv s _ ?_ ?_
  · unfold fullcomp
    split
    · exact List.prefix_append ..
    · exact comp_after (List.prefix_append ..) le_rfl _
  · intro k hk
    have := List.mem_filter.mp hk
    have hk' : k < C.length := by simpa using this.1
    refine ⟨hk',?_⟩
    have := this.2
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left hk'] using this

/-- What a completion writes for the row `(x,y,u,p,p+1)/2`. -/
theorem comp_rows (C J : Pat) (x y u p q : ℕ) (T : List ℕ) : (T = [] ∧ comp (C++([x,y,u,p,q],2)::J) (C.length+1) T = C++([x,y,u,p,q],2)::J) ∨
    ∃ J', comp (C++([x,y,u,p,q],2)::J) (C.length+1) T = C++([x,y]++(T.insertionSort (·≤·)).take 1++[u,p]++[C.length+2],3)::
      (if 2 ≤ T.length then ([x,y]++(T.insertionSort (·≤·)).take 2++[u,p]++[C.length+2,C.length+3],4)
        else ([x,y]++(T.insertionSort (·≤·))++[u,p]++[C.length+2,C.length+3],3))::J' := by
  by_cases h : T = []
  · left; subst h; exact ⟨rfl,by simp [comp]⟩
  right
  have l : (T.insertionSort (·≤·)).length = T.length := List.length_insertionSort ..
  have pos : T.length ≠ 0 := fun k => h (List.length_eq_zero_iff.mp k)
  obtain ⟨m,hm⟩ : ∃ m, T.length = m+1 := ⟨T.length-1,by omega⟩
  unfold comp
  simp only [Nat.add_sub_cancel,l]
  rw [if_neg pos]
  simp only [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,List.take_left]
  rw [hm,List.range_succ_eq_map]
  by_cases h2 : 2 ≤ m+1
  · obtain ⟨m,rfl⟩ : ∃ i, m = i+1 := ⟨m-1,by omega⟩
    rw [if_pos h2,List.range_succ_eq_map]
    simp [List.range'_succ]
  · obtain rfl : m = 0 := by omega
    rw [if_neg h2]
    simp [List.range'_succ]

/-- The chain down to 1 ends in 2 and 1. -/
theorem chain_two {Z : Pat} {u : ℕ} (h2 : fromEnd (Z.getD 1 ([],0)).1 3 = 1)
    (h : ∀ i, 3 ≤ i → i ≤ u → 2 ≤ fromEnd (Z.getD (i-1) ([],0)).1 3 ∧ fromEnd (Z.getD (i-1) ([],0)).1 3 < i) :
    ∀ (n x : ℕ), 2 ≤ x → x ≤ u → x ≤ n → ∃ A : List ℕ, chainXs Z 1 n x = A++[2,1] ∧ (∀ a ∈ A, 2 < a) ∧ (3 ≤ x → ∃ A', A = x::A')
  | 0, x, a, _, c => by omega
  | n+1, x, a, b, c => by
    rw [chainXs,if_pos (by omega)]
    by_cases e : x = 2
    · subst e
      refine ⟨[],?_,by simp,by omega⟩
      rw [h2]
      cases n with
      | zero => rfl
      | succ n => rw [chainXs,if_neg (by decide)]; rfl
    · obtain ⟨p,q⟩ := h x (by omega) b
      obtain ⟨A,e,k,_⟩ := chain_two h2 h n _ p (by omega) (by omega)
      rw [e]
      exact ⟨x::A,rfl,fun a m => by rcases List.mem_cons.mp m with rfl|m; · omega
                                    · exact k a m,fun _ => ⟨A,rfl⟩⟩

theorem sort_two {A : List ℕ} (h : ∀ a ∈ A, 2 < a) : ∃ R, (A++[2]).insertionSort (·≤·) = 2::R := by
  have pm := List.perm_insertionSort (·≤·) (A++[2])
  have so := List.pairwise_insertionSort (·≤·) (A++[2])
  cases e : (A++[2]).insertionSort (·≤·) with
  | nil => rw [e] at pm; exact absurd pm.length_eq (by simp)
  | cons x R =>
    rw [e] at pm so
    have m2 : 2 ∈ x::R := pm.mem_iff.mpr (by simp)
    have mx : x ∈ A++[2] := pm.mem_iff.mp List.mem_cons_self
    have x2 : x ≤ 2 := by
      rcases List.mem_cons.mp m2 with e|m
      · omega
      · exact (List.pairwise_cons.mp so).1 2 m
    rcases List.mem_append.mp mx with m|m
    · have := h x m; omega
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨R,rfl⟩

theorem flat_first (f : FlatTape Q) : Q[0]? = some ([0,1,2],1) ∧ Q[1]? = some ([0,1,2,3],1) ∧ Q[2]? = some ([0,1,2,3,4],2) :=
  ⟨pre_get f.1 (by decide),pre_get f.1 (by decide),pre_get f.1 (by decide)⟩

/-- The next row of a flat tape. -/
theorem next_row (f : FlatTape Q) {C : Pat} {z : Row × ℕ} (h : C++[z] <+: Q) (l : 2 ≤ C.length) :
    (C.length = 2 ∧ z = ([0,1,2,3,4],2)) ∨ (∃ s, 3 ≤ s ∧ z = limRow s (C.length+1)) ∨ (4 ≤ C.length ∧ z = BOGainMultiplication.stub (C.length+1)) := by
  have g : Q[C.length]? = some z := pre_get h (by simp)
  by_cases e : C.length = 2
  · rw [e,(flat_first f).2.2] at g
    exact .inl ⟨e,(Option.some.inj g).symm⟩
  rcases f.at g (by omega) with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,⟨s,s5,_,rfl⟩|rfl⟩
  · exact .inr (.inl ⟨3,le_rfl,by rw [i]⟩)
  · exact .inr (.inr ⟨by omega,by rw [i]⟩)
  · exact .inr (.inl ⟨s,by omega,rfl⟩)
  · exact .inr (.inr ⟨by omega,rfl⟩)

/-- **A copy that begins in the first three rows**: one row; or its first row is in no flat tape; or a limit row and a row that is in none. -/
theorem low_start (f : FlatTape Q) {C P' P₀ : Pat} {r : Row × ℕ} (v : Valid (C++[r])) (st : Stable C) (p : C <+: Q) (lo : cutLo r ≤ 3)
    (cp : copied (C++[r]) = some P₀) (m : M (C++[r]) = some P') :
    (∃ z, P' = C++[z]) ∨ (∃ z, C++[z] <+: P' ∧ ¬ C++[z] <+: Q) ∨
    ∃ u x y, 3 ≤ u ∧ u ≤ C.length ∧ C++[limRow u (C.length+1),y] <+: P' ∧
      (y = ([0,1,2,x,u,C.length+1,C.length+2,C.length+3],4) ∨ y = ([0,1,2,u,C.length+1,C.length+2,C.length+3],3)) := by
  have v0 := copied_valid v cp
  have w := last_row v
  have cu := cuts w
  have hb := v.base_len
  obtain ⟨I,rfl,lI,pos,g⟩ := copied_rows v cp
  obtain ⟨t,l⟩ := r
  obtain ⟨q0,q1,q2⟩ := flat_first f
  have l2 : 2 ≤ C.length := by
    by_contra k
    have k1 : C.length = 1 := by simp at hb; omega
    have : base.length ≤ C.length ∨ C.length < base.length := le_or_gt _ _
    have vs := v.starts
    have := w.own
    have a := v.rows 1 (by simp; omega)
    have e : (C++[(t,l)])[1]'(by simp; omega) = ([0,1,2,3],1) := by
      obtain ⟨T,hT⟩ := vs
      have : (C++[(t,l)])[1]? = some ([0,1,2,3],1) := by rw [← hT]; rfl
      exact (List.getElem?_eq_some_iff.mp this).2
    have e2 : (t,l) = (([0,1,2,3],1) : Row × ℕ) := by
      rw [← e,List.getElem_append_right (by omega)]; simp [k1]
    rw [e2] at cp
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp k1
    simp [copied] at cp
  cases I with
  | nil => simp at lI; omega
  | cons z I =>
  obtain ⟨x,gx,rx⟩ := g 0 z rfl
  have gQ := pre_get p gx
  have wz : RowAt (C.length+1) z := by
    have := v0.rows C.length (by simp)
    simpa using this
  have keep : Stable (C++[z]) → C++[z] <+: P' := fun s => by
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp m
    rw [cp] at hq
    obtain rfl := Option.some.inj hq
    exact keep_pre ⟨I,by simp⟩ s
  rcases (show cutLo (t,l) = 1 ∨ cutLo (t,l) = 2 ∨ cutLo (t,l) = 3 by omega) with e|e|e <;> rw [e] at gQ gx
  · obtain rfl : (([0,1,2],1) : Row × ℕ) = x := Option.some.inj (q0.symm.trans gQ)
    obtain ⟨_,rel⟩ := remap_rel rx
    obtain ⟨z,lz⟩ := z
    have hl : z.length = 3 := rel.length_eq.symm
    refine .inr (.inl ⟨_,keep (stable_append_unsuitable st (by simp [suitable,hl])),fun h => ?_⟩)
    rcases next_row f h l2 with ⟨_,e⟩|⟨_,_,e⟩|⟨_,e⟩
    all_goals rw [(Prod.mk.inj e).1] at hl; simp at hl
  · obtain rfl : (([0,1,2,3],1) : Row × ℕ) = x := Option.some.inj (q1.symm.trans gQ)
    obtain ⟨a,b,c,d,rfl,h0,h1⟩ := remap_four rx
    have s1 : Stable (C++[(([a,b,c,d],1) : Row × ℕ)]) := stable_append_unsuitable st (by simp [suitable])
    by_cases h : C++[(([a,b,c,d],1) : Row × ℕ)] <+: Q
    · left
      have a3 : a = 3 := by
        rcases next_row f h l2 with ⟨_,e⟩|⟨_,_,e⟩|⟨_,e⟩
        · simp at e
        · simp [limRow] at e
        · simp only [BOGainMultiplication.stub,Prod.mk.injEq,List.cons.injEq] at e; exact e.1.1
      subst a3
      have : cutHi (t,l) ≤ 3 := by
        rcases apEntry_up w h0 with ⟨_,e⟩|⟨_,_,_,low,_⟩
        · omega
        · rcases (low (by omega)).2 with k|⟨_,k⟩ <;> omega
      have : I = [] := List.length_eq_zero_iff.mp (by simp at lI; omega)
      subst this
      exact ⟨_,Option.some.inj (m.symm.trans (stable_M v0 s1 cp))⟩
    · exact .inr (.inl ⟨_,keep s1,h⟩)
  · obtain rfl : (([0,1,2,3,4],2) : Row × ℕ) = x := Option.some.inj (q2.symm.trans gQ)
    have l3 : 3 ≤ C.length := by have := (List.getElem?_eq_some_iff.mp gx).1; omega
    obtain ⟨e2,q⟩ := remap_rel rx
    obtain ⟨z,lz⟩ := z
    obtain rfl : lz = 2 := e2
    rcases q with _|⟨h0,q⟩; rcases q with _|⟨h1,q⟩; rcases q with _|⟨h2,q⟩; rcases q with _|⟨h3,q⟩; rcases q with _|⟨h4,q⟩; cases q
    rename_i a b c d e'
    have e1 : d = C.length+1 := wz.own
    have e2 : e' = C.length+1+1 := wz.next
    subst e1 e2
    have nz : ¬ C++[(([a,b,c,C.length+1,C.length+1+1],2) : Row × ℕ)] <+: Q := fun h => by
      rcases next_row f h l2 with ⟨i,_⟩|⟨_,_,e⟩|⟨_,e⟩
      · omega
      · simp [limRow] at e
      · simp [BOGainMultiplication.stub] at e
    by_cases h3 : 3 ≤ t.headD 0
    · have r0 := apEntry_low w (show 0 < t.headD 0 by omega) h0
      have r1 := apEntry_low w (show 1 < t.headD 0 by omega) h1
      have r2 := apEntry_low w (show 2 < t.headD 0 by omega) h2
      subst r0 r1 r2
      refine .inr (.inl ⟨_,keep ?_,nz⟩)
      intro tail x mx hx
      rcases List.mem_append.mp mx with k|k
      · rw [List.append_assoc]; exact st _ _ k hx
      · obtain rfl := List.mem_singleton.mp k
        refine triv_root _ ?_ _
        have : (C++[(([0,1,2,C.length+1,C.length+1+1],2) : Row × ℕ)]++tail)[1]? = some ([0,1,2,3],1) := by
          rw [List.append_assoc,List.getElem?_append_left (by omega),← q1]
          obtain ⟨T,rfl⟩ := p
          rw [List.getElem?_append_left (by omega)]
        rw [List.getD_eq_getElem?_getD,this]; rfl
    obtain ⟨J,hJ⟩ := comp_split st cp (by simp [suitable]) m
    have gz : (C++(([a,b,c,C.length+1,C.length+1+1],2) : Row × ℕ)::J)[C.length]? = some ([a,b,c,C.length+1,C.length+1+1],2) := by simp
    unfold fullcomp at hJ
    simp only [Nat.add_sub_cancel,gz] at hJ
    obtain ⟨T,hT⟩ : ∃ T, T = ((chainXs (C++(([a,b,c,C.length+1,C.length+1+1],2) : Row × ℕ)::J) b c c).drop 1).dropLast := ⟨_,rfl⟩
    have hJ' : P' = comp (C++(([a,b,c,C.length+1,C.length+1+1],2) : Row × ℕ)::J) (C.length+1) T := by rw [hJ,hT]; rfl
    rcases comp_rows C J a b c (C.length+1) (C.length+1+1) T with ⟨_,k⟩|⟨J',k⟩
    · rw [k] at hJ'
      exact .inr (.inl ⟨_,⟨J,by rw [hJ']; simp⟩,nz⟩)
    rw [k] at hJ'
    by_cases h2' : t.headD 0 = 2
    · have r0 := apEntry_low w (show 0 < t.headD 0 by omega) h0
      have r1 := apEntry_low w (show 1 < t.headD 0 by omega) h1
      subst r0 r1
      rcases apEntry_up w h2 with ⟨_,_⟩|⟨_,_,c3,low,_⟩
      · omega
      have cC := (low (by omega)).1
      rw [e] at c3
      have getC : ∀ i, i < C.length → (C++(([0,1,c,C.length+1,C.length+1+1],2) : Row × ℕ)::J)[i]? = Q[i]? := fun i hi => by
        rw [List.getElem?_append_left hi]
        exact (pre_get p (List.getElem?_eq_getElem hi)).symm ▸ List.getElem?_eq_getElem hi
      obtain ⟨A,eA,kA,nA⟩ := chain_two (Z:=C++(([0,1,c,C.length+1,C.length+1+1],2) : Row × ℕ)::J) (u:=c)
        (by rw [List.getD_eq_getElem?_getD,getC 1 (by omega),q1]; rfl)
        (by
          intro i i3 ic
          rw [List.getD_eq_getElem?_getD,getC (i-1) (by omega)]
          by_cases i4 : i = 3
          · subst i4; rw [q2]; decide
          have hq : i-1 < Q.length := by have := p.length_le; omega
          have gi : Q[i-1]? = some Q[i-1] := List.getElem?_eq_getElem hq
          rcases f.at gi (by omega) with ⟨j,x⟩|⟨j,x⟩|⟨j,⟨s,s5,_,x⟩|x⟩ <;> rw [gi,x]
          · obtain rfl : i = 4 := by omega
            decide
          · obtain rfl : i = 5 := by omega
            decide
          · change 2 ≤ s ∧ s < i; omega
          · change 2 ≤ 4 ∧ 4 < i; omega) c c (by omega) le_rfl le_rfl
      obtain ⟨A',rfl⟩ := nA c3
      have eT : T = A'++[2] := by
        rw [hT,eA,show c::A'++[2,1] = (c::(A'++[2]))++[1] by simp]
        simp
      obtain ⟨R,hR⟩ := sort_two (A:=A') fun a m => kA a (.tail _ m)
      have lR : T.length = R.length+1 := by
        have := congrArg List.length hR
        rw [List.length_insertionSort,← eT] at this; simpa using this
      rw [eT,hR,← eT] at hJ'
      cases R with
      | nil =>
        rw [if_neg (by rw [lR]; simp)] at hJ'
        exact .inr (.inr ⟨c,0,_,c3,by omega,⟨J',by rw [hJ']; simp [limRow]⟩,.inr rfl⟩)
      | cons x R =>
        rw [if_pos (by rw [lR]; simp)] at hJ'
        exact .inr (.inr ⟨c,x,_,c3,by omega,⟨J',by rw [hJ']; simp [limRow]⟩,.inl rfl⟩)
    · refine .inr (.inl ⟨_,⟨_,by rw [hJ']; simp only [List.append_assoc,List.singleton_append]; rfl⟩,fun h => ?_⟩)
      have bad : a = 0 → b = 1 → False := by
        rintro rfl rfl
        rcases apEntry_up w h0 with ⟨_,_⟩|⟨_,k,_⟩
        · rcases apEntry_up w h1 with ⟨_,_⟩|⟨_,k,_⟩ <;> omega
        · omega
      rcases next_row f h l2 with ⟨i,_⟩|⟨_,_,e⟩|⟨_,e⟩
      · omega
      · simp only [limRow,Prod.mk.injEq,List.cons_append,List.cons.injEq] at e
        exact bad e.1.1 e.1.2.1
      · simp [BOGainMultiplication.stub] at e

/-! ## All paths -/

/-- The row that a completion leaves behind the first limit row: at most one more row comes from it. -/
theorem weird_end (f : FlatTape Q) {D : Pat} {y : Row × ℕ} {u p n x : ℕ} (hp : D.length = p) (st : Stable D) (l4 : 4 ≤ D.length) (hu : 3 ≤ u)
    (la : D[D.length-1]? = some (limRow u p)) (q1 : D[1]? = some ([0,1,2,3],1)) (v : Valid (D++[y]))
    (hy : y = ([0,1,2,x,u,p,p+1,p+2],4) ∨ y = ([0,1,2,u,p,p+1,p+2],3)) (h : CallN n (D++[y]) Q) : Q.length ≤ D.length+1 := by
  have bD : base <+: D := List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by simp [base]; omega)
  have eD : ∀ {m R}, CallN m D R → R = D := by
    intro m R h
    obtain ⟨D',z,e,gz⟩ := snoc_of_get (D:=D) (by omega)
    obtain rfl := Option.some.inj (la.symm.trans gz)
    rw [e] at h ⊢
    refine lim_end ?_ (by omega) h
    exact List.prefix_of_prefix_length_le bD ⟨_,e.symm⟩ (by have := congrArg List.length e; simp [base] at this ⊢; omega)
  cases h with
  | here => simp
  | @step n _ P' _ uu h =>
  rcases unary_cases uu with hP|⟨m,P₀,cp⟩
  · rw [hP] at h; rw [eD h]; omega
  have v0 := copied_valid v cp
  have vP := M_valid v m
  have sP := M_stabilizes v m
  have wy := last_row v
  obtain ⟨I,rfl,lI,_,g⟩ := copied_rows v cp
  obtain ⟨hi,lo,ih,a0,a1,hiu⟩ : ∃ hi, cutLo y = 2 ∧ cutHi y = hi ∧ apEntry y.1 y.2 0 = some u ∧ apEntry y.1 y.2 1 = some p ∧ 2 < hi ∧ hi ≤ u := by
    have k := wy.increasing
    rcases hy with rfl|rfl
    · simp only [Increasing,List.pairwise_cons,List.mem_cons] at k
      have x2 : 2 < x := k.2.2.1 x (.inl rfl)
      have xu : x < u := k.2.2.2.1 u (.inl rfl)
      have x0 : x ≠ 0 := by omega
      exact ⟨x,rfl,rfl,by simp [apEntry,fromEnd],by simp [apEntry,fromEnd,x0],x2,xu.le⟩
    · have u0 : u ≠ 0 := by omega
      exact ⟨u,rfl,rfl,by simp [apEntry,fromEnd],by simp [apEntry,fromEnd,u0],by omega,le_rfl⟩
  rw [lo] at g lI; rw [ih] at lI
  cases I with
  | nil => simp at lI; omega
  | cons z I =>
  obtain ⟨x',gx,rx⟩ := g 0 z rfl
  obtain rfl := Option.some.inj (q1.symm.trans gx)
  obtain ⟨a,b,c,d,rfl,h0,h1⟩ := remap_four rx
  obtain rfl : u = a := Option.some.inj (a0.symm.trans h0)
  obtain rfl : p = b := Option.some.inj (a1.symm.trans h1)
  have wz : RowAt (D.length+1) ([u,p,c,d],1) := by
    have := v0.rows D.length (by simp)
    simpa using this
  have e1 : c = D.length+1 := wz.own
  have e2 : d = D.length+2 := wz.next
  subst e1 e2
  have s1 : Stable (D++[(([u,p,D.length+1,D.length+2],1) : Row × ℕ)]) := stable_append_unsuitable st (by simp [suitable])
  have v1 : Valid (D++[(([u,p,D.length+1,D.length+2],1) : Row × ℕ)]) :=
    RawBLPWellFormed.Valid.prefix v0 (bD.trans (List.prefix_append ..)) ⟨I,by simp⟩
  have key : ∃ k, CallN k (D++[(([u,p,D.length+1,D.length+2],1) : Row × ℕ)]) Q := by
    by_cases h3 : hi = 3
    · have : I = [] := List.length_eq_zero_iff.mp (by simp at lI; omega)
      subst this
      obtain rfl := Option.some.inj (m.symm.trans (stable_M v0 s1 cp))
      exact ⟨n,h⟩
    · have pp : D++[(([u,p,D.length+1,D.length+2],1) : Row × ℕ)] <+: P' := by
        obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp m
        rw [cp] at hq
        obtain rfl := Option.some.inj hq
        exact keep_pre ⟨I,by simp⟩ s1
      rcases h.stay s1 pp with q|⟨k,_,q⟩
      · exfalso
        rcases next_row f q (by omega) with ⟨i,_⟩|⟨_,_,e⟩|⟨_,e⟩
        · omega
        · simp [limRow] at e
        · simp only [BOGainMultiplication.stub,Prod.mk.injEq,List.cons.injEq] at e
          have := e.1.1; omega
      · exact ⟨k,q⟩
  obtain ⟨k,hk⟩ := key
  rcases hk.stay st (List.prefix_append ..) with q|⟨_,_,q⟩
  · rcases node_end f st q la hu l4 hu (by omega) (by omega) v1 hk with r|⟨r,_⟩ <;> omega
  · rw [eD q]; omega

theorem Bd.mono {c d q : ℕ} (h : Bd c q) (l : c ≤ d) : Bd d q := by
  rcases h with h|h|h
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

theorem cut_list {Q D : Pat} : ∀ I : Pat, D <+: Q → (D++I <+: Q) ∨ ∃ I₁ y I₂, I = I₁++y::I₂ ∧ D++I₁ <+: Q ∧ ¬ D++I₁++[y] <+: Q := by
  intro I
  induction I generalizing D with
  | nil => intro h; left; simpa using h
  | cons y I ih =>
    intro h
    by_cases k : D++[y] <+: Q
    · rcases ih k with a|⟨I₁,z,I₂,rfl,a,b⟩
      · left; simpa using a
      · exact .inr ⟨y::I₁,z,I₂,rfl,by simpa using a,by simpa using b⟩
    · exact .inr ⟨[],y,I,rfl,by simpa using h,by simpa using k⟩

theorem base_end {n : ℕ} (h : CallN n base Q) : Q = base := by
  have c : Raw.case base = .zero := by decide
  cases h with
  | here => rfl
  | step u _ => rcases u with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [c] at e <;> cases e

/-- **Every path of calls to a flat tape**: the bound. -/
theorem path_bound (f : FlatTape Q) : ∀ (N : ℕ) (C : Pat) (r : Row × ℕ), Stable C → Valid (C++[r]) → CallN N (C++[r]) Q → Bd C.length Q.length := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro C r st v h
  have f5 := f.len
  have hb := v.base_len
  simp only [List.length_append,List.length_singleton] at hb
  by_cases c2 : 2 ≤ C.length
  swap
  · have e : base = C++[r] := v.starts.eq_of_length (by simp [base]; omega)
    rw [← e] at h
    have := base_end h
    rw [this] at f5
    exact absurd f5 (by decide)
  have through : ∀ m, m < N → CallN m C Q → Bd C.length Q.length := by
    intro m hm hc
    obtain ⟨C',x,e,_⟩ := snoc_of_get (D:=C) (by omega)
    have lC : C.length = C'.length+1 := by rw [e]; simp
    have bC : base <+: C := List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by simpa [base] using c2)
    have vC : Valid C := RawBLPWellFormed.Valid.prefix v bC (List.prefix_append ..)
    have sC : Stable C' := stable_prefix vC st ⟨_,e.symm⟩
    rw [e] at hc vC
    exact (ih m hm C' x sC vC hc).mono (by omega)
  cases h with
  | here => exact .inl (by simp)
  | @step n _ P' _ u h =>
  rcases unary_cases u with hP|⟨m,P₀,cp⟩
  · rw [hP] at h; exact through n (by omega) h
  have v0 := copied_valid v cp
  have vP := M_valid v m
  have sP := M_stabilizes v m
  have keep : C <+: P' := by
    refine M_extends ?_ st m
    rw [List.dropLast_concat]
  rcases h.stay st keep with p|⟨k,kn,hk⟩
  swap
  · exact through k (by omega) hk
  have again : ∀ z, C++[z] <+: P' → ¬ C++[z] <+: Q → Bd C.length Q.length := by
    intro z a b
    have s1 := stable_prefix vP sP a
    rcases h.stay s1 a with q|⟨k,kn,hk⟩
    · exact absurd q b
    · refine ih k (by omega) C z st ?_ hk
      exact RawBLPWellFormed.Valid.prefix vP (List.prefix_of_prefix_length_le vP.starts a (by simp [base]; omega)) a
  by_cases lo : 4 ≤ cutLo r
  · obtain ⟨rfl,s0⟩ := even_copy f v st p lo cp m
    obtain ⟨I,rfl,lI,_,g⟩ := copied_rows v cp
    have cu := cuts (last_row v)
    have bC : base <+: C := base_pre f p (by omega)
    have split : ∀ (I₁ I₂ : Pat) (y : Row × ℕ) (k : ℕ), k ≤ n → I = I₁++y::I₂ → C++I₁ <+: Q → CallN k (C++I₁++[y]) Q → Bd C.length Q.length := by
      intro I₁ I₂ y k kn e a b
      subst e
      cases I₁ with
      | nil =>
        rw [List.append_nil] at b
        exact ih k (by omega) C y st (RawBLPWellFormed.Valid.prefix v0 (bC.trans (List.prefix_append ..)) ⟨I₂,by simp⟩) b
      | cons z I₁ => exact big_copy f v p lo cp s0 (by simp) a b
    rcases cut_list I p with a|⟨I₁,y,I₂,e,a,b⟩
    · obtain ⟨I₁,y,e,_⟩ := snoc_of_get (D:=I) (by omega)
      refine split I₁ [] y n le_rfl e ?_ (by rw [e,← List.append_assoc] at h; exact h)
      exact (show C++I₁ <+: C++I from ⟨[y],by rw [e]; simp⟩).trans a
    · have pre : C++I₁++[y] <+: C++I := ⟨I₂,by rw [e]; simp⟩
      rcases h.stay (stable_prefix v0 s0 pre) pre with q|⟨k,kn,hk⟩
      · exact absurd q b
      · exact split I₁ I₂ y k kn e a hk
  · rcases low_start f v st p (by omega) cp m with ⟨z,rfl⟩|⟨z,a,b⟩|⟨u,x,y,u3,uC,a,hy⟩
    · exact ih n (by omega) C z st vP h
    · exact again z a b
    · have bC : base <+: C := base_pre f p (by omega)
      have a' : C++[limRow u (C.length+1)]++[y] <+: P' := by simpa using a
      have s1 := stable_prefix vP sP a'
      have v1 : Valid (C++[limRow u (C.length+1)]++[y]) :=
        RawBLPWellFormed.Valid.prefix vP (bC.trans ((List.prefix_append ..).trans (List.prefix_append ..))) a'
      have lD : (C++[limRow u (C.length+1)]).length = C.length+1 := by simp
      rcases h.stay s1 a' with q|⟨k,_,hk⟩
      · exfalso
        rcases next_row f q (by omega) with ⟨i,_⟩|⟨_,_,e⟩|⟨_,e⟩
        · omega
        · rcases hy with rfl|rfl <;> simp [limRow] at e
        · rcases hy with rfl|rfl <;> simp [BOGainMultiplication.stub] at e
      · left
        have := weird_end f lD (stable_prefix v1 s1 (List.prefix_append ..)) (by omega) u3 (by rw [lD]; simp)
          (by rw [List.getElem?_append_left (by omega)]
              have := List.getElem?_eq_getElem (l:=C) (i:=1) (by omega)
              rw [this]; exact (pre_get p this).symm.trans (flat_first f).2.1) v1 hy hk
        omega

/-! ## The bounds -/

/-- **A lower bound for all tapes that lead to the class by calls.** `P` is valid, without its last row it is stable, `Q` is flat, and `Q` is reached from `P` by any number of calls with
one result. Then `Q` has at most `max (p+1, 2p-6, 3p-16)` rows, `p` the number of rows of `P`. -/
theorem calls_bound (f : FlatTape Q) {P : Pat} (v : Valid P) (s : Stable P.dropLast) (h : Relation.ReflTransGen Unary P Q) :
    Q.length ≤ P.length+1 ∨ Q.length+6 ≤ 2*P.length ∨ Q.length+16 ≤ 3*P.length := by
  have b := v.base_len
  obtain ⟨C,r,e,_⟩ := snoc_of_get (D:=P) (by omega)
  subst e
  rw [List.dropLast_concat] at s
  obtain ⟨n,h⟩ := calls_of h
  have k := path_bound f n C r s v h
  simp only [List.length_append,List.length_singleton] at b ⊢
  rcases k with k|k|k <;> omega

/-- **One call**: at most `max (p, 2p-6)` rows. -/
theorem call_bound (f : FlatTape Q) {P : Pat} (v : Valid P) (s : Stable P.dropLast) (h : Unary P Q) : Q.length ≤ P.length ∨ Q.length+6 ≤ 2*P.length := by
  have b := v.base_len
  have f5 := f.len
  obtain ⟨C,r,e,_⟩ := snoc_of_get (D:=P) (by omega)
  subst e
  rw [List.dropLast_concat] at s
  have st := s
  simp only [List.length_append,List.length_singleton] at b ⊢
  rcases unary_cases h with hP|⟨m,P₀,cp⟩
  · left; rw [hP]; omega
  have p : C <+: Q := M_extends (by rw [List.dropLast_concat]) st m
  by_cases lo : 4 ≤ cutLo r
  · obtain ⟨rfl,s0⟩ := even_copy f v st p lo cp m
    have cu := cuts (last_row v)
    have w := last_row v
    obtain ⟨I,rfl,lI,_,g⟩ := copied_rows v cp
    have lQ : (C++I).length = C.length+I.length := List.length_append
    rw [lQ]
    by_cases k : I.length ≤ 1
    · left; omega
    obtain ⟨t,l⟩ := r
    have hl : t.headD 0 ≤ cutLo (t,l) := head_le_cut w.increasing w.step_fits
    by_cases e4 : cutLo (t,l) = 4
    · exfalso
      obtain ⟨x,a,b⟩ := g 1 I[1] (List.getElem?_eq_getElem (by omega))
      rw [e4] at a
      rcases f.at (pre_get p a) (by omega) with ⟨i,_⟩|⟨_,rfl⟩|⟨i,_⟩
      · omega
      · have := head_of_stub f w (i:=C.length+1) (by omega) b (by
          rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem (by omega))
        omega
      · omega
    · right; omega
  · rcases low_start f v st p (by omega) cp m with ⟨z,rfl⟩|⟨z,a,b⟩|⟨u,x,y,u3,uC,a,hy⟩
    · left; simp
    · exact absurd a b
    · exfalso
      have a' : C++[limRow u (C.length+1)]++[y] <+: Q := by simpa using a
      rcases next_row f a' (by simp; omega) with ⟨i,_⟩|⟨_,_,e⟩|⟨_,e⟩
      · simp at i; omega
      · rcases hy with rfl|rfl <;> simp [limRow] at e
      · rcases hy with rfl|rfl <;> simp [BOGainMultiplication.stub] at e

theorem limRow_inj {s i s' i' : ℕ} (h : limRow s i = limRow s' i') : s = s' ∧ i = i' := by
  simp only [limRow,Prod.mk.injEq,List.cons.injEq] at h
  exact ⟨h.1.2.2.2.1,h.1.2.2.2.2.1⟩

/-- `flat` for a list of rows with own numbers. -/
theorem flat_of {V : Pat} (v : Valid (stem++V)) (p : firstTwo <+: V) (h : ∀ x ∈ V.drop 2, (∃ s i, 5 ≤ s ∧ x = limRow s i) ∨ ∃ j, x = BOGainMultiplication.stub j) :
    FlatTape (stem++V) := by
  refine ⟨(List.prefix_append_right_inj _).mpr p,fun i x hi g => ?_⟩
  obtain ⟨hl,ex⟩ := List.getElem?_eq_some_iff.mp g
  have w := v.rows i hl
  rw [ex] at w
  have l3 : stem.length = 3 := by decide
  have m : x ∈ V.drop 2 := by
    rw [List.getElem?_append_right (by omega),l3] at g
    refine List.mem_iff_getElem?.mpr ⟨i-5,?_⟩
    rw [List.getElem?_drop,show 2+(i-5) = i-3 by omega]; exact g
  rcases h x m with ⟨s,j,s5,rfl⟩|⟨j,rfl⟩
  · have e : j = i+1 := w.own
    subst e
    have inc := w.increasing
    simp only [limRow,Increasing,List.pairwise_cons,List.mem_cons] at inc
    have := inc.2.2.2.1 (i+1) (.inl rfl)
    exact .inl ⟨s,s5,by omega,rfl⟩
  · have e : j = i+1 := w.own
    subst e
    exact .inr rfl

/-! ## The shortest tapes of the class are flat -/

/-- All rows of a word are limit rows over rows from 3 on. -/
def Lims (X : Pat) : Prop := ∀ x ∈ X, ∃ s n, 3 ≤ s ∧ 4 ≤ n ∧ x = limRow s n

theorem Lims.app {X Y : Pat} (a : Lims X) (b : Lims Y) : Lims (X++Y) := fun x m => (List.mem_append.mp m).elim (a x) (b x)

theorem Lims.rel {X : Pat} (h : Lims X) (p d : ℕ) : Lims (relabel p d X) := by
  intro x m
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  obtain ⟨s,n,a,b,rfl⟩ := h y my
  rw [limRow_jump b]
  exact ⟨_,_,by unfold jump sh; split_ifs <;> omega,by omega,rfl⟩

theorem Lims.cop {X : Pat} (h : Lims X) : ∀ k, Lims (RawTransientClosure.copies 4 X k)
  | 0 => fun _ m => by cases m
  | k+1 => by
    rw [RawTransientClosure.copies]
    refine (h.cop k).app fun x m => ?_
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    obtain ⟨s,n,a,b,rfl⟩ := h y my
    rw [limRow_shift le_rfl]
    refine ⟨sh 4 (X.length*k) s,sh 4 (X.length*k) n,?_,?_,?_⟩
    · unfold sh; split_ifs <;> omega
    · unfold sh; split_ifs <;> omega
    · simp only [limRow,Prod.mk.injEq,List.cons.injEq,and_true,true_and]; unfold sh; split_ifs <;> omega

theorem cut_lims : ∀ g : ONote, Lims (cutW g)
  | .zero => fun _ m => by cases m
  | .oadd e m r => by
    have a : Lims atomRows := fun x m => ⟨3,4,le_rfl,le_rfl,List.mem_singleton.mp m⟩
    rw [cutW,product_place]
    exact ((a.app ((cut_lims e).rel _ _)).cop _).app ((cut_lims r).rel _ _)

/-- The rows after the first two in a flat tape. -/
def FlatRow (x : Row × ℕ) : Prop := (∃ s i, 5 ≤ s ∧ x = limRow s i) ∨ ∃ j, x = BOGainMultiplication.stub j

theorem rowsD_flat (g : ONote) {j : ℕ} (hj : 5 ≤ j) : ∀ x ∈ rowsD g j, FlatRow x := by
  intro x m
  unfold rowsD at m
  split at m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact .inr ⟨_,rfl⟩
    · exact .inl ⟨_,_,hj,rfl⟩
    · exact .inl ⟨_,_,by omega,rfl⟩
  · rw [Product.placed] at m
    rcases List.mem_append.mp m with m|m
    · have ep : epsStep j = [BOGainMultiplication.stub j,limRow j (j+1)] := by
        simp [epsStep,BOGainMultiplication.stub,nodeRow,limRow,show j ≠ 0 by omega]
      rw [ep] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact .inr ⟨_,rfl⟩
      · exact .inl ⟨_,_,hj,rfl⟩
    · obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      obtain ⟨s,n,a,b,rfl⟩ := cut_lims g y my
      rw [limRow_jump b]
      have : (epsStep j).length = 2 := rfl
      refine .inl ⟨_,_,?_,rfl⟩
      rw [this]; unfold jump sh; split_ifs <;> omega

theorem rowsDs_flat : ∀ (c : List ONote) (U : Pat), 1 ≤ U.length → (∀ x ∈ U.drop 2, FlatRow x) → 2 ≤ U.length → ∀ x ∈ (rowsDs U c).drop 2, FlatRow x
  | [], _, _, h, _ => h
  | g::c, U, l, h, l2 => by
    refine rowsDs_flat c _ (by simp; omega) ?_ (by simp; omega)
    intro x m
    rw [List.drop_append_of_le_length l2] at m
    rcases List.mem_append.mp m with m|m
    · exact h x m
    · exact rowsD_flat g (by rw [slot_eq]; omega) x m

/-- **The shortest tape of the class at `ε_f` is flat.** -/
theorem tapeS_flat {f : NONote} (h : Att (.low f)) : FlatTape (stem++tapeS (.low f)) := by
  obtain ⟨o,_⟩ := tapeS_good h
  refine flat_of o.toL.valid ((List.prefix_append_right_inj _).mp (tape_first h)) ?_
  rw [tapeS_rows h]
  refine rowsDs_flat _ _ (by decide) ?_ (by decide)
  intro x m
  rw [show (Product.advance atomRows).drop 2 = [limRow 5 6] by decide] at m
  exact .inl ⟨5,6,le_rfl,List.mem_singleton.mp m⟩

/-- Calls with one result keep a limit rank. -/
theorem calls_rank {P Q : Pat} {x : O} (hx : ∀ y, x ≠ y+1) (h : Relation.ReflTransGen Unary P Q) (r : HasRankRaw P x) : HasRankRaw Q x := by
  induction h with
  | refl => exact r
  | tail _ u ih =>
    rcases u with ⟨c,rfl⟩|⟨c,m⟩|⟨c,rfl⟩
    · cases ih with
      | del _ h => exact h
      | zero e | succ e _ | lim _ _ e _ _ | trans e _ _ => rw [c] at e; cases e
    · cases ih with
      | trans _ e h => rw [m] at e; cases e; exact h
      | zero e | succ e _ | lim _ _ e _ _ | del e _ => rw [c] at e; cases e
    · cases ih with
      | succ _ h => exact absurd rfl (hx _)
      | zero e | del e _ | lim _ _ e _ _ | trans e _ _ => rw [c] at e; cases e

theorem eps_not_succ (a : O) : ∀ y, ε_ a ≠ y+1 := by
  intro y e
  have l : Order.IsSuccLimit (ε_ a) := by
    rw [← omega0_opow_epsilon a]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos a).ne'
  exact l.2 y (by rw [e]; exact Order.covBy_add_one y)

/-- A stable tape stays stable without its last row. -/
theorem stable_drop {P : Pat} (v : Valid P) (s : Stable P) : Stable P.dropLast := stable_prefix v s (List.dropLast_prefix P)

/-- **Every number of calls.** `P` has rank `ε_f`, is stable without its last row, and leads by calls with one result to a flat tape of the class; `L = 6 + wN eC f` is the least number of rows of
the class at this rank. Then `P` has at least `L-1`, or `(L+6)/2`, or `(L+16)/3` rows. -/
theorem calls_floor {f : NONote} (h : Att (.low f)) {P Q : Pat} (v : Valid P) (s : Stable P.dropLast) (r : HasRankRaw P (ε_ f.repr))
    (c : Relation.ReflTransGen Unary P Q) (t : TreeIn Q) (q : FlatTape Q) :
    6+wN eC f.1 ≤ P.length+1 ∨ 6+wN eC f.1+6 ≤ 2*P.length ∨ 6+wN eC f.1+16 ≤ 3*P.length := by
  have l := (tapeS_good h).2.2.2 Q t (calls_rank (eps_not_succ _) c r)
  rcases calls_bound q v s c with k|k|k <;> omega

/-- The same in one line: a third. -/
theorem calls_third {f : NONote} (h : Att (.low f)) (big : 8 ≤ wN eC f.1) {P Q : Pat} (v : Valid P) (s : Stable P.dropLast) (r : HasRankRaw P (ε_ f.repr))
    (c : Relation.ReflTransGen Unary P Q) (t : TreeIn Q) (q : FlatTape Q) : 6+wN eC f.1+16 ≤ 3*P.length := by
  rcases calls_floor h v s r c t q with k|k|k <;> omega

/-- **One call**: at least `L` or `(L+6)/2` rows. -/
theorem call_floor {f : NONote} (h : Att (.low f)) {P Q : Pat} (v : Valid P) (s : Stable P.dropLast) (r : HasRankRaw P (ε_ f.repr))
    (c : Unary P Q) (t : TreeIn Q) (q : FlatTape Q) : 6+wN eC f.1 ≤ P.length ∨ 6+wN eC f.1+6 ≤ 2*P.length := by
  have l := (tapeS_good h).2.2.2 Q t (calls_rank (eps_not_succ _) (.single c) r)
  rcases call_bound q v s c with k|k <;> omega

/-! ## Two calls that save more than one -/

theorem sibs_rel {s a p d : ℕ} (ha : 4 ≤ a) (k : ℕ) : relabel p d (sibs s a k) = sibs (jump p d s) (a+d) k := by
  unfold relabel sibs
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [limRow_jump (by omega)]
  congr 1; omega

theorem cutW_fin (q : ℕ) : cutW (finE q) = sibs 3 4 q := by
  cases q with
  | zero => rfl
  | succ k =>
    have a : layer 1 atomRows (cutW .zero) = [limRow 3 4] := by decide
    rw [finE,cutW,a,cutW,product_place,copies_sibs (by decide) le_rfl]
    simp [relabel]

theorem cutW_one (e r : ONote) : cutW (.oadd e 1 r) = (limRow 3 4::relabel 1 1 (cutW e))++relabel 0 (1+nN e) (cutW r) := by
  have a : RawTransientClosure.copies 4 (layer 1 atomRows (cutW e)) 1 = limRow 3 4::relabel 1 1 (cutW e) := by
    have i : ∀ a, sh a 0 = id := fun a => by funext x; simp [sh]
    have m0 : mapRow id = id := by funext r; simp [mapRow]
    rw [RawTransientClosure.copies,RawTransientClosure.copies,Nat.mul_zero,i,m0,List.map_id,List.nil_append]; rfl
  rw [cutW,product_place,show ((1:ℕ+):ℕ) = 1 from rfl,a]
  congr 2
  rw [List.length_cons,relabel_len,nN_cut]; omega

/-- `ω^(ω^(ω^ω))+q`, `ω^(ω^q)·2` and `ω^(ω^ω)+ω^(ω^q)·2`. -/
def twA (q : ℕ) : ONote := .oadd (towE 4) 1 (finE q)
def twC (q : ℕ) : ONote := .oadd (.oadd (finE q) 1 .zero) 2 .zero
def twB (q : ℕ) : ONote := .oadd (towE 3) 1 (twC q)

theorem cut_twA (q : ℕ) : cutW (twA q) = [limRow 3 4,limRow 4 5,limRow 5 6,limRow 6 7,limRow 7 8]++sibs 3 9 q := by
  have n : nN (towE 4) = 4 := towE_len 3
  rw [twA,cutW_one,cutW_fin,towE_rows 3,n,sibs_rel le_rfl]
  rw [show relabel 1 1 (limRow 3 4::chainRun 4 3) = [limRow 4 5,limRow 5 6,limRow 6 7,limRow 7 8] by decide]
  rfl

theorem cut_twC (q : ℕ) : cutW (twC q) = limRow 3 4::limRow 4 5::sibs 5 6 q++limRow 3 (q+6)::limRow (q+6) (q+7)::sibs (q+7) (q+8) q := by
  have a : cutW (.oadd (finE q) 1 .zero) = limRow 3 4::sibs 4 5 q := by
    rw [cutW_one,cutW_fin,sibs_rel le_rfl]
    simp [relabel,cutW]; rfl
  have b : layer 1 atomRows (cutW (.oadd (finE q) 1 .zero)) = limRow 3 4::limRow 4 5::sibs 5 6 q := by
    rw [a,layer]
    change limRow 3 4::(mapRow (jump 1 1) (limRow 3 4)::relabel 1 1 (sibs 4 5 q)) = _
    rw [sibs_rel (by decide)]; rfl
  rw [twC,cutW,b,cutW,product_place]
  have l : (limRow 3 4::limRow 4 5::sibs 5 6 q).length = q+2 := by simp [sibs_len]
  have i : ∀ a, sh a 0 = id := fun a => by funext x; simp [sh]
  have im : (limRow 3 4::limRow 4 5::sibs 5 6 q).map (mapRow (sh 4 (q+2))) = limRow 3 (q+6)::limRow (q+6) (q+7)::sibs (q+7) (q+8) q := by
    simp only [List.map_cons,limRow_shift le_rfl]
    congr 1
    · simp only [limRow,sh,List.cons.injEq,Prod.mk.injEq,and_true,true_and]
      refine ⟨?_,?_,?_⟩ <;> split_ifs <;> omega
    congr 1
    · simp only [limRow,sh,List.cons.injEq,Prod.mk.injEq,and_true,true_and]
      refine ⟨?_,?_,?_⟩ <;> split_ifs <;> omega
    · unfold sibs
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply,limRow_shift le_rfl]
      simp only [limRow,sh,List.cons.injEq,Prod.mk.injEq,and_true,true_and]
      refine ⟨?_,?_,?_⟩ <;> split_ifs <;> omega
  change RawTransientClosure.copies 4 _ 2++_ = _
  have m0 : mapRow id = id := by funext r; simp [mapRow]
  rw [RawTransientClosure.copies,RawTransientClosure.copies,RawTransientClosure.copies,l]
  simp only [Nat.mul_zero,i,m0,List.map_id,List.nil_append,Nat.mul_one,im,relabel,List.map_nil,List.append_nil]

theorem cut_twB (q : ℕ) : cutW (twB q) = [limRow 3 4,limRow 4 5,limRow 5 6,limRow 6 7]++(limRow 3 8::limRow 8 9::sibs 9 10 q++
    limRow 3 (q+10)::limRow (q+10) (q+11)::sibs (q+11) (q+12) q) := by
  have n : nN (towE 3) = 3 := towE_len 2
  rw [twB,cutW_one,cut_twC,towE_rows 2,n]
  rw [show relabel 1 1 (limRow 3 4::chainRun 4 2) = [limRow 4 5,limRow 5 6,limRow 6 7] by decide]
  have ap : ∀ X Y : Pat, relabel 0 (1+3) (X++Y) = relabel 0 (1+3) X++relabel 0 (1+3) Y := fun X Y => List.map_append
  have co : ∀ (x : Row × ℕ) (Y : Pat), relabel 0 (1+3) (x::Y) = mapRow (jump 0 (1+3)) x::relabel 0 (1+3) Y := fun _ _ => rfl
  have j3 : jump 0 (1+3) 3 = 3 := by decide
  have j4 : ∀ x, 4 ≤ x → jump 0 (1+3) x = x+4 := fun x hx => by rw [raised _ _ hx]
  simp only [ap,co,List.cons_append]
  rw [sibs_rel (by omega),sibs_rel (by omega),limRow_jump (by omega),limRow_jump (by omega),limRow_jump (by omega),limRow_jump (by omega),j3,
    j4 4 (by omega),j4 5 (by omega),j4 (q+6) (by omega),j4 (q+7) (by omega)]

/-- The rows 1 to 13. -/
def twH : Pat := stem++[limRow 3 4,([3,4,5,6],1),limRow 5 6,([3,4,7,8],1),limRow 7 8,limRow 7 9,limRow 9 10,limRow 10 11,limRow 11 12,limRow 12 13]

/-- `f = ω^(ω^(ω^(ω^ω))+q) + ω^(ω^(ω^ω)+ω^(ω^q)·2)`. -/
def twE (q : ℕ) : ONote := .oadd (twA q) 1 (.oadd (twB q) 1 .zero)

theorem finE_nf : ∀ n, (finE n).NF
  | 0 => .zero
  | _+1 => @ONote.NF.oadd_zero _ _ .zero

theorem tow3 : (towE 3).repr = (ω:O)^(ω:O) := by
  change (towF 3).repr = _
  rw [towF_succ,towF_succ,towF_succ,towF_zero,opow_zero,opow_one]

theorem twC_repr (q : ℕ) : (twC q).repr = (ω:O)^((ω:O)^(q:O))*2 := by simp [twC,ONote.repr,finE_repr]

theorem twC_lt (q : ℕ) : (twC q).repr < (ω:O)^((ω:O)^(ω:O)) := by
  have lt : (ω:O)^(q:O) < (ω:O)^(ω:O) := (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 q)
  have two : (2:O) < ω := by exact_mod_cast natCast_lt_omega0 2
  rw [twC_repr]
  calc (ω:O)^((ω:O)^(q:O))*2 < (ω:O)^((ω:O)^(q:O))*ω := mul_lt_mul_of_pos_left two (opow_pos _ omega0_pos)
    _ = (ω:O)^(Order.succ ((ω:O)^(q:O))) := (opow_succ _ _).symm
    _ ≤ _ := opow_le_opow_right omega0_pos (Order.succ_le_of_lt lt)

theorem twE_nf (q : ℕ) : (twE q).NF := by
  have t4 : (towE 4).repr = (ω:O)^((ω:O)^(ω:O)) := by
    change (towF 4).repr = _
    rw [towF_succ,← tow3]; rfl
  haveI a : (twA q).NF := by
    refine ONote.NF.oadd (towE_nf 4) 1 (ONote.NF.below_of_lt' ?_ (finE_nf q))
    rw [finE_repr]
    exact (natCast_lt_omega0 q).trans_le (left_le_opow _ (by rw [t4]; exact opow_pos _ omega0_pos))
  haveI b1 : (ONote.oadd (finE q) 1 .zero).NF := @ONote.NF.oadd_zero _ _ (finE_nf q)
  haveI c : (twC q).NF := @ONote.NF.oadd_zero _ _ b1
  haveI b : (twB q).NF := ONote.NF.oadd (towE_nf 3) 1 (ONote.NF.below_of_lt' (by rw [tow3]; exact twC_lt q) c)
  refine ONote.NF.oadd a 1 (ONote.NF.below_of_lt' ?_ (@ONote.NF.oadd_zero _ _ b))
  have r1 : (twB q).repr < (twA q).repr := by
    have x : (twB q).repr = (ω:O)^((ω:O)^(ω:O))+(twC q).repr := by
      change (ω:O)^(towE 3).repr*((1:ℕ+):ℕ)+(twC q).repr = _
      rw [tow3]; simp
    have y : (ω:O)^((ω:O)^((ω:O)^(ω:O))) ≤ (twA q).repr := by
      change _ ≤ (ω:O)^(towE 4).repr*((1:ℕ+):ℕ)+(finE q).repr
      rw [t4]; simp
    refine lt_of_lt_of_le ?_ y
    have big : (ω:O)^((ω:O)^(ω:O)) < (ω:O)^((ω:O)^((ω:O)^(ω:O))) := by
      refine (opow_lt_opow_iff_right one_lt_omega0).mpr ((opow_lt_opow_iff_right one_lt_omega0).mpr ?_)
      calc (ω:O) = (ω:O)^(1:O) := (opow_one _).symm
        _ < _ := (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0
    rw [x]
    exact isPrincipal_add_omega0_opow _ big ((twC_lt q).trans big)
  have e : (ONote.oadd (twB q) 1 .zero).repr = (ω:O)^(twB q).repr := by simp [ONote.repr]
  rw [e]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr r1

def twF (q : ℕ) : NONote := ⟨twE q,twE_nf q⟩

theorem twF_att (q : ℕ) : Att (.low (twF q)) := by
  refine .inr ?_
  have e : (twF q).repr = (ω:O)^(twA q).repr+(ω:O)^(twB q).repr := by
    change (twE q).repr = _
    simp [twE,ONote.repr]
  rw [e]
  refine isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 ?_)
  change (ω:O)^(towE 3).repr*((1:ℕ+):ℕ)+(twC q).repr ≠ 0
  rw [tow3]
  have : (0:O) < (ω:O)^((ω:O)^(ω:O)) := opow_pos _ omega0_pos
  simp

/-- The rows of the second digit before the part that is copied. -/
def twK (q : ℕ) : Pat := [limRow (14+q) (15+q),limRow (14+q) (16+q),limRow (16+q) (17+q),limRow (17+q) (18+q),limRow (18+q) (19+q)]

/-- The shortest tape of the class at this rank. -/
theorem tw_rows (q : ℕ) : stem++tapeS (.low (twF q)) = twH++sibs 7 14 q++BOGainMultiplication.stub (14+q)::twK q++
    [limRow (14+q) (20+q),limRow (20+q) (21+q)]++sibs (21+q) (22+q) q++limRow (14+q) (22+2*q)::limRow (22+2*q) (23+2*q)::sibs (23+2*q) (24+2*q) q := by
  have hA : twA q ≠ omegaNote.1 := by
    intro e
    injection e with e
    revert e; decide
  have hB : twB q ≠ omegaNote.1 := by
    intro e
    injection e with e
    revert e; decide
  have ex : expoL (twF q).1 = [twA q,twB q] := rfl
  rw [tapeS_rows (twF_att q),ex,rowsDs,rowsDs,rowsDs]
  have s7 : slot (Product.advance atomRows) = 7 := by decide
  have r1 : rowsD (twA q) 7 = [BOGainMultiplication.stub 7,limRow 7 8,limRow 7 9,limRow 9 10,limRow 10 11,limRow 11 12,limRow 12 13]++sibs 7 14 q := by
    rw [rowsD,if_neg hA,Product.placed,cut_twA]
    change epsStep 7++relabel 4 5 _ = _
    rw [show relabel 4 5 ([limRow 3 4,limRow 4 5,limRow 5 6,limRow 6 7,limRow 7 8]++sibs 3 9 q) =
      relabel 4 5 [limRow 3 4,limRow 4 5,limRow 5 6,limRow 6 7,limRow 7 8]++relabel 4 5 (sibs 3 9 q) from List.map_append,sibs_rel (by decide)]
    rfl
  rw [s7,r1]
  have sJ : slot (Product.advance atomRows++([BOGainMultiplication.stub 7,limRow 7 8,limRow 7 9,limRow 9 10,limRow 10 11,limRow 11 12,limRow 12 13]++sibs 7 14 q)) = 14+q := by
    rw [slot_eq]
    simp only [List.length_append,sibs_len,List.length_cons,List.length_nil]
    rw [show (Product.advance atomRows).length = 3 by decide]; omega
  rw [sJ]
  have r2 : rowsD (twB q) (14+q) = BOGainMultiplication.stub (14+q)::twK q++
      ([limRow (14+q) (20+q),limRow (20+q) (21+q)]++sibs (21+q) (22+q) q++limRow (14+q) (22+2*q)::limRow (22+2*q) (23+2*q)::sibs (23+2*q) (24+2*q) q) := by
    rw [rowsD,if_neg hB,Product.placed,cut_twB]
    have ep : epsStep (14+q) = [BOGainMultiplication.stub (14+q),limRow (14+q) (15+q)] := by
      simp [epsStep,BOGainMultiplication.stub,nodeRow,limRow]; omega
    rw [ep]
    change _++relabel (14+q-3) (14+q-4+2) _ = _
    have ap : ∀ X Y : Pat, relabel (14+q-3) (14+q-4+2) (X++Y) = relabel (14+q-3) (14+q-4+2) X++relabel (14+q-3) (14+q-4+2) Y := fun X Y => List.map_append
    have co : ∀ (x : Row × ℕ) (Y : Pat), relabel (14+q-3) (14+q-4+2) (x::Y) = mapRow (jump (14+q-3) (14+q-4+2)) x::relabel (14+q-3) (14+q-4+2) Y := fun _ _ => rfl
    have ni : relabel (14+q-3) (14+q-4+2) [] = [] := rfl
    have j3 : jump (14+q-3) (14+q-4+2) 3 = 14+q := by unfold jump; rw [if_pos rfl]; omega
    have j4 : ∀ x, 4 ≤ x → jump (14+q-3) (14+q-4+2) x = x+(12+q) := fun x hx => by rw [raised _ _ hx]; omega
    simp only [ap,co,ni,List.cons_append,twK]
    rw [sibs_rel (by omega),sibs_rel (by omega)]
    simp only [limRow_jump (show 4 ≤ 4 by omega),limRow_jump (show 4 ≤ 5 by omega),limRow_jump (show 4 ≤ 6 by omega),limRow_jump (show 4 ≤ 7 by omega),
      limRow_jump (show 4 ≤ 8 by omega),limRow_jump (show 4 ≤ 9 by omega),limRow_jump (show 4 ≤ q+10 by omega),limRow_jump (show 4 ≤ q+11 by omega),j3,
      j4 4 (by omega),j4 5 (by omega),j4 6 (by omega),j4 8 (by omega),j4 9 (by omega),j4 (q+10) (by omega),j4 (q+11) (by omega)]
    simp only [List.nil_append]
    have x1 : 4+(12+q) = 16+q := by omega
    have x2 : 5+(12+q) = 17+q := by omega
    have x3 : 6+(12+q) = 18+q := by omega
    have x4 : 8+(12+q) = 20+q := by omega
    have x5 : 9+(12+q) = 21+q := by omega
    have x6 : q+10+(12+q) = 22+2*q := by omega
    have x7 : q+11+(12+q) = 23+2*q := by omega
    have y1 : 4+(14+q-4+2) = 16+q := by omega
    have y2 : 5+(14+q-4+2) = 17+q := by omega
    have y3 : 6+(14+q-4+2) = 18+q := by omega
    have y4 : 7+(14+q-4+2) = 19+q := by omega
    have y5 : 8+(14+q-4+2) = 20+q := by omega
    have y6 : 9+(14+q-4+2) = 21+q := by omega
    have y7 : 10+(14+q-4+2) = 22+q := by omega
    have y8 : q+10+(14+q-4+2) = 22+2*q := by omega
    have y9 : q+11+(14+q-4+2) = 23+2*q := by omega
    have y0 : q+12+(14+q-4+2) = 24+2*q := by omega
    simp only [x1,x2,x3,x4,x5,x6,x7,y1,y2,y3,y4,y5,y6,y7,y8,y9,y0]
  rw [r2]
  have hH : twH = stem++Product.advance atomRows++[BOGainMultiplication.stub 7,limRow 7 8,limRow 7 9,limRow 9 10,limRow 10 11,limRow 11 12,limRow 12 13] := by decide
  rw [hH]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

/-- The short tape: `22+q` rows. -/
def twP (q : ℕ) : Pat := twH++(sibs 7 14 q++[BOGainMultiplication.stub (14+q)])++(twK q++[limRow (14+q) (20+q),limRow (20+q) (21+q)])++
  [([3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q],5)]

/-- The tape after one call: `22+2q` rows. -/
def twM (q : ℕ) : Pat := (twH++sibs 7 14 q++BOGainMultiplication.stub (14+q)::twK q)++
  (limRow (14+q) (20+q)::limRow (20+q) (21+q)::sibs (21+q) (22+q) q)++[nodeCopy (19+q) (20+q) (21+2*q)]

theorem tw_len (q : ℕ) : (twP q).length = 22+q ∧ (twM q).length = 22+2*q := by
  have h : twH.length = 13 := by decide
  constructor
  · simp only [twP,twK,List.length_append,sibs_len,h,List.length_cons,List.length_nil]; omega
  · simp only [twM,twK,List.length_append,sibs_len,h,List.length_cons,List.length_nil]; omega

theorem mem_sibs {s a k : ℕ} {r : Row × ℕ} (m : r ∈ sibs s a k) : ∃ i, i < k ∧ r = limRow s (a+i) := by
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
  exact ⟨i,List.mem_range.mp mi,rfl⟩

/-- The second call. -/
theorem tw_second (q : ℕ) (v : Valid (stem++tapeS (.low (twF q)))) : Valid (twH++sibs 7 14 q++BOGainMultiplication.stub (14+q)::twK q++
      (limRow (14+q) (20+q)::limRow (20+q) (21+q)::sibs (21+q) (22+q) q)) ∧ copied (twM q) = some (stem++tapeS (.low (twF q))) := by
  obtain ⟨H,hH⟩ : ∃ H, H = twH++sibs 7 14 q++BOGainMultiplication.stub (14+q)::twK q := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B, B = limRow (14+q) (20+q)::limRow (20+q) (21+q)::sibs (21+q) (22+q) q := ⟨_,rfl⟩
  have lH : H.length = 19+q := by
    rw [hH]; simp only [twK,List.length_append,sibs_len,List.length_cons,List.length_nil,show twH.length = 13 by decide]; omega
  have lB : B.length = q+2 := by rw [hB]; simp [sibs_len]
  have im : B.map (mapRow (moveAt (19+q) (20+q) (20+q) (q+2))) = limRow (14+q) (22+2*q)::limRow (22+2*q) (23+2*q)::sibs (23+2*q) (24+2*q) q := by
    rw [hB,List.map_cons,List.map_cons]
    congr 1
    · simp only [limRow,mapRow,moveAt,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> split_ifs <;> omega
    congr 1
    · simp only [limRow,mapRow,moveAt,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> split_ifs <;> omega
    · unfold sibs
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply,limRow,mapRow,moveAt,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> split_ifs <;> omega
  have t : stem++tapeS (.low (twF q)) = H++B++B.map (mapRow (moveAt (19+q) (20+q) (20+q) (q+2))) := by
    rw [tw_rows,im,hH,hB]; simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [t] at v
  have w : Valid (H++B) := valid_head v (by simp only [List.length_append]; omega)
  refine ⟨by rw [← hH,← hB]; exact w,?_⟩
  have c := node_copy (H:=H) (B:=B) (s:=19+q) w (by omega) (by omega) (by omega) (by
    intro r m x hx
    rw [hB] at m
    rw [lH]
    rcases List.mem_cons.mp m with rfl|m
    · simp only [limRow,List.mem_cons,List.not_mem_nil,or_false] at hx; omega
    rcases List.mem_cons.mp m with rfl|m
    · simp only [limRow,List.mem_cons,List.not_mem_nil,or_false] at hx; omega
    obtain ⟨i,_,rfl⟩ := mem_sibs m
    simp only [limRow,List.mem_cons,List.not_mem_nil,or_false] at hx; omega)
  rw [lB,show H.length+1 = 20+q by omega,show (H++B).length = 21+2*q by rw [List.length_append]; omega] at c
  rw [t,← c,twM,hH,hB]

/-- The first call. -/
theorem tw_first (q : ℕ) (v : Valid (twM q)) : Valid (twP q) ∧ copied (twP q) = some (twM q) := by
  obtain ⟨B,hB⟩ : ∃ B, B = sibs 7 14 q++[BOGainMultiplication.stub (14+q)] := ⟨_,rfl⟩
  obtain ⟨K,hK⟩ : ∃ K : Pat, K = twK q++[limRow (14+q) (20+q),limRow (20+q) (21+q)] := ⟨_,rfl⟩
  have lH : twH.length = 13 := by decide
  have lB : B.length = q+1 := by rw [hB]; simp [sibs_len]
  have lK : K.length = 7 := by rw [hK]; rfl
  let φ : ℕ → ℕ := fun x => if x < 3 then x else if x = 3 then 19+q else if x = 4 then 20+q else if x < 14 then 21+q else x+(8+q)
  have im : B.map (mapRow φ) = sibs (21+q) (22+q) q++[nodeCopy (19+q) (20+q) (21+2*q)] := by
    rw [hB,List.map_append]
    congr 1
    · unfold sibs
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply,limRow,mapRow,φ,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> split_ifs <;> omega
    · simp only [BOGainMultiplication.stub,nodeCopy,mapRow,φ,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
      refine ⟨?_,?_,?_,?_⟩ <;> split_ifs <;> omega
  have t : twM q = twH++B++K++B.map (mapRow φ) := by
    rw [im,hB,hK,twM]; simp only [List.append_assoc,List.cons_append,List.nil_append]
  have w : Valid (twH++B++K) := valid_head (t ▸ v) (by simp only [List.length_append]; omega)
  have lW : (twH++B++K).length = 21+q := by simp only [List.length_append]; omega
  have at' : RowAt ((twH++B++K).length+1) (([3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q],5) : Row × ℕ) := by
    rw [lW]
    refine ⟨?_,show 3 ≤ 10 by decide,?_,?_,.inr (.inr ⟨show 4 < 10 by decide,show 10 % 2 = 0 by decide,.inl (show 2*5 = 10 by decide)⟩)⟩
    · simp [Increasing,List.pairwise_cons]; omega
    · change 22+q = _; omega
    · change 23+q = _; omega
  have e : twP q = twH++B++K++[([3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q],5)] := by rw [twP,hB,hK]
  refine ⟨by rw [e]; exact RawBLPWellFormed.valid_snoc w at',?_⟩
  rw [e,t]
  refine copy_at (by omega) (by omega) (show 7 ≤ 10 by decide) (by rw [lH]; rfl) (by rw [List.length_append,lH,lB]; change 15+q = _; omega) ?_
  have c1 : fromEnd [3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q] (5+1) = 15+q := rfl
  have c2 : fromEnd [3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q] (5+2) = 14 := rfl
  have c3 : fromEnd [3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q] 2 = 22+q := rfl
  have key : ∀ x, x ≤ 15+q → (x < 5 ∨ x = 7 ∨ 14 ≤ x) → apEntry [3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q] 5 x = some (φ x) := by
    intro x hx o
    unfold apEntry
    rw [c1,c2,c3,if_neg (by omega)]
    simp only [List.headD_cons,φ]
    by_cases h3 : x < 3
    · rw [if_pos h3,if_pos h3]
    rw [if_neg h3,if_neg h3]
    by_cases h13 : x < 14
    · rw [if_pos h13]
      rcases (show x = 3 ∨ x = 4 ∨ x = 7 by omega) with rfl|rfl|rfl
      · rw [if_pos (by simp)]; rfl
      · rw [if_pos (by simp)]; rfl
      · rw [if_pos (by simp)]; rfl
    · rw [if_neg h13,if_neg (by omega),if_neg (by omega),if_neg h13]; congr 1; omega
  intro r m x hx
  rw [hB] at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨i,hi,rfl⟩ := mem_sibs m
    simp only [limRow,List.mem_cons,List.not_mem_nil,or_false] at hx
    exact key x (by omega) (by omega)
  · obtain rfl := List.mem_singleton.mp m
    simp only [BOGainMultiplication.stub,List.mem_cons,List.not_mem_nil,or_false] at hx
    exact key x (by omega) (by omega)

/-- **Two calls that both copy many rows.** At `f = ω^(ω^(ω^(ω^ω))+q) + ω^(ω^(ω^ω)+ω^(ω^q)·2)` the class needs `23+3q` rows; a tape with
`22+q` rows leads by a call to one with `22+2q` rows and by a second call to the shortest tape of the class. -/
theorem two_calls (q : ℕ) : 6+wN eC (twF q).1 = 23+3*q ∧ (twP q).length = 22+q ∧ Unary (twP q) (twM q) ∧ (twM q).length = 22+2*q ∧
    Unary (twM q) (stem++tapeS (.low (twF q))) ∧ OrdZ (twP q) ∧ Stable (twP q) ∧ HasRankRaw (twP q) (ε_ (twF q).repr) ∧ Valid (twP q) ∧
    Stable (twM q) ∧ HasRankRaw (twM q) (ε_ (twF q).repr) ∧ Valid (twM q) := by
  obtain ⟨o,b,l,_⟩ := tapeS_good (twF_att q)
  have L : 6+wN eC (twF q).1 = 23+3*q := by
    rw [← l,tw_rows]
    simp only [twK,List.length_append,sibs_len,List.length_cons,List.length_nil,show twH.length = 13 by decide]; omega
  have r := b.rank
  have st := b.root.stable
  change Stable (stem++tapeS (.low (twF q))) at st
  have vQ : Valid (stem++tapeS (.low (twF q))) := o.toL.valid
  obtain ⟨w2,c2⟩ := tw_second q vQ
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = twH++sibs 7 14 q++BOGainMultiplication.stub (14+q)::twK q++
    (limRow (14+q) (20+q)::limRow (20+q) (21+q)::sibs (21+q) (22+q) q) := ⟨_,rfl⟩
  have lZ : Z.length = 21+2*q := by
    rw [hZ]; simp only [twK,List.length_append,sibs_len,List.length_cons,List.length_nil,show twH.length = 13 by decide]; omega
  have eM : twM q = Z++[nodeCopy (19+q) (20+q) (21+2*q)] := by rw [hZ,twM]
  rw [← hZ] at w2
  have pre : ∃ W, stem++tapeS (.low (twF q)) = Z++W := by
    have p := copied_extends c2
    rw [eM,List.dropLast_concat] at p
    obtain ⟨W,hW⟩ := p; exact ⟨W,hW.symm⟩
  obtain ⟨W,hW⟩ := pre
  rw [hW] at o r st
  have cW := c2
  rw [hW,eM] at cW
  have at2 : RowAt (Z.length+1) (nodeCopy (19+q) (20+q) (21+2*q)) := by
    rw [lZ]
    refine ⟨?_,show 3 ≤ 4 by decide,rfl,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
    simp [nodeCopy,Increasing,List.pairwise_cons]; omega
  obtain ⟨oM,sM,rM,vM⟩ := call_back o st r w2 at2 (show 3 ≤ 19+q by omega) (by simp [suitable,nodeCopy]) cW
  have uM : Unary (twM q) (stem++tapeS (.low (twF q))) := .inr (.inl ⟨by
    rw [eM]; exact high_case w2 (show 3 ≤ 19+q by omega) (by rw [cW]; exact Option.some_ne_none _),stable_M vQ (by rw [hW]; exact st) c2⟩)
  rw [← eM] at oM sM rM vM
  obtain ⟨vP,c1⟩ := tw_first q vM
  obtain ⟨Y,hY⟩ : ∃ Y, Y = twH++(sibs 7 14 q++[BOGainMultiplication.stub (14+q)])++(twK q++[limRow (14+q) (20+q),limRow (20+q) (21+q)]) := ⟨_,rfl⟩
  have eP : twP q = Y++[([3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q],5)] := by rw [hY,twP]
  have pY : Y <+: twM q := by
    have p := copied_extends c1
    rwa [eP,List.dropLast_concat] at p
  have vY : Valid Y := RawBLPWellFormed.Valid.prefix vM (List.prefix_of_prefix_length_le vM.starts pY (by
    rw [hY]; simp only [List.length_append,show twH.length = 13 by decide]; simp [base]; omega)) pY
  have uP : Unary (twP q) (twM q) := .inr (.inl ⟨by
    rw [eP]; exact high_case vY (show 3 ≤ 3 by decide) (by rw [← eP,c1]; exact Option.some_ne_none _),stable_M vM sM c1⟩)
  have sY : Stable Y := stable_prefix vM sM pY
  refine ⟨L,(tw_len q).1,uP,(tw_len q).2,uM,.back oM vP uP,?_,.trans ?_ ?_ rM,vP,sM,rM,vM⟩
  · rw [eP]; exact stable_append_unsuitable sY (by simp [suitable])
  · rw [eP]; exact high_case vY (show 3 ≤ 3 by decide) (by rw [← eP,c1]; exact Option.some_ne_none _)
  · exact stable_M vM sM c1

/-- **Two calls beat one.** The joint class saves `2q+1` rows at this rank. -/
theorem two_save (q : ℕ) : Saves (twF q) (2*q+1) := by
  obtain ⟨L,l,_,_,_,o,s,r,_⟩ := two_calls q
  refine .of (twF_att q) (by omega) o s r ?_
  rw [l,(tapeS_good (twF_att q)).2.2.1,L]; omega

/-- **Really more than one call.** For `q ≥ 16` every tape that is one call away from a flat tape of the class of this rank has more rows than `twP q`, which
is two calls away from the shortest one; and no tape that leads to such a tape by any number of calls has less than `(39+3q)/3` rows. -/
theorem two_beat_one {q : ℕ} {P Q : Pat} (v : Valid P) (s : Stable P.dropLast) (r : HasRankRaw P (ε_ (twF q).repr)) (t : TreeIn Q) (f : FlatTape Q) :
    (16 ≤ q → Unary P Q → (twP q).length < P.length) ∧ (Relation.ReflTransGen Unary P Q → (twP q).length ≤ P.length+9) := by
  have L := (two_calls q).1
  have l := (two_calls q).2.1
  refine ⟨fun hq u => ?_,fun c => ?_⟩
  · rcases call_floor (twF_att q) v s r u t f with k|k <;> omega
  · have := calls_third (twF_att q) (by omega) v s r c t f
    omega

/-- The shortest tape of the class at `ε_f`: in the class, flat, of the least length `6 + wN eC f`. So the bounds above speak of tapes that exist. -/
theorem class_flat {f : NONote} (h : Att (.low f)) : ∃ Q, TreeIn Q ∧ FlatTape Q ∧ HasRankRaw Q (ε_ f.repr) ∧ Q.length = 6+wN eC f.1 ∧
    ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ f.repr) → Q.length ≤ Q'.length := by
  obtain ⟨_,b,e,low⟩ := tapeS_good h
  have d' := tS_desc (D:=.low f) (by simp [Desc.Ok]) h
  exact ⟨_,⟨_,rfl,tS (.low f),rfl,by rw [d']; rfl⟩,tapeS_flat h,b.rank,e,fun Q' t r => e ▸ low Q' t r⟩

/-! ## The earlier statements, with a tape of the class at the same rank -/

/-- **No bound**, both classes occupied: `tower_gap` with the two tapes written out. -/
theorem tower_gap_both (n : ℕ) : ∃ (f : NONote) (P Q : Pat), OrdZ P ∧ Stable P ∧ HasRankRaw P (ε_ f.repr) ∧ ¬ TreeIn P ∧ TreeIn Q ∧ HasRankRaw Q (ε_ f.repr) ∧
    P.length+n ≤ Q.length ∧ ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ f.repr) → Q.length ≤ Q'.length := by
  obtain ⟨f,d,hd,⟨P,o,s,r,no,l⟩,⟨Q,t,rq,lq⟩,low⟩ := tower_gap n
  exact ⟨f,P,Q,o,s,r,no,t,rq,by omega,fun Q' a b => lq ▸ low Q' a b⟩

/-- **Below `ω^ω`**, `low_save` with the two tapes written out. -/
theorem low_save_both {f : NONote} (l : f.repr < (ω:O)^(ω:O)) (h1 : f.repr ≠ ω) (h2 : f.repr ≠ (ω:O)^(2:O)) : ∃ P Q : Pat,
    OrdZ P ∧ Stable P ∧ HasRankRaw P (ε_ f.repr) ∧ TreeIn Q ∧ HasRankRaw Q (ε_ f.repr) ∧ P.length < Q.length ∧
    ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ f.repr) → Q.length ≤ Q'.length := by
  obtain ⟨d,hd,⟨P,o,s,r,_,lp⟩,⟨Q,t,rq,lq⟩,low⟩ := low_save l h1 h2
  exact ⟨P,Q,o,s,r,t,rq,by omega,fun Q' a b => lq ▸ low Q' a b⟩

/-- **The tapes with 8 and 10 rows**: the class has tapes of the same ranks, with 9 and 11 rows and not less. -/
theorem tapes_both : (∃ Q, TreeIn Q ∧ HasRankRaw Q (ε_ ((ω:O)^(ω:O))) ∧ Q.length = 9 ∧ ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ ((ω:O)^(ω:O))) → 9 ≤ Q'.length) ∧
    ∃ Q, TreeIn Q ∧ HasRankRaw Q (ε_ ((ω:O)^((ω:O)^(ω:O)))) ∧ Q.length = 11 ∧ ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ ((ω:O)^((ω:O)^(ω:O)))) → 11 ≤ Q'.length := by
  constructor
  · obtain ⟨Q,t,_,r,l,_⟩ := class_flat (towF_att 1)
    rw [show towF (1+2) = towF 3 from rfl,show (towF 3).repr = (ω:O)^(ω:O) from tow3] at r
    exact ⟨Q,t,r,l.trans (by decide),tape8_joint.2.2.2.2.2.2⟩
  · obtain ⟨Q,t,_,r,l,_⟩ := class_flat (towF_att 2)
    rw [show towF (2+2) = towF 4 from rfl,show (towF 4).repr = (ω:O)^((ω:O)^(ω:O)) by rw [towF_succ]; exact congrArg _ tow3] at r
    exact ⟨Q,t,r,l.trans (by decide),tape10_joint.2.2.2.2.2.2⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

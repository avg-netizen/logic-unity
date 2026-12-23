import LogicUnity.CrossRepo.RoadCrossRootWqoSnd
/-!
# CROSS-ROOT: the largest step, and the amounts of canonical forms

`Co.am_top`: a word has an amount in the step `k` only if no step is above `k`, and a nonempty one only if its largest step is `k`.
So the marker of a closing is forced. `am_piece`: the amount of one piece in all steps comes from the one in its largest step.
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
variable {U V X Y Z T : Pat} {D E : Desc} {i j n m x : ℕ} {c d : Cnf} {u v w : Expr} {k k' a b : SKey} {f h : NONote}
variable {g : Rdr}

theorem maxK_le {c : SKey} (h : SLe a c) (h' : SLe b c) : SLe (maxK a b) c := by
  rcases maxK_or a b with e|e <;> rw [e] <;> assumption

theorem maxK_assoc {c : SKey} (ga : KGoodS a) (gb : KGoodS b) (gc : KGoodS c) : maxK (maxK a b) c = maxK a (maxK b c) := by
  have gab := maxK_good ga gb
  have gbc := maxK_good gb gc
  obtain ⟨p,q⟩ := maxK_ge ga gb
  obtain ⟨p1,q1⟩ := maxK_ge gab gc
  obtain ⟨p2,q2⟩ := maxK_ge gb gc
  obtain ⟨p3,q3⟩ := maxK_ge ga gbc
  exact (maxK_le (maxK_le p3 (p2.trans q3)) (q2.trans q3)).anti (maxK_le (p.trans p1) (maxK_le (q.trans p1) q1))

theorem sp_good {k : SKey} (h : ∃ s : Sp, s.key = some k) : KGoodS k := by
  obtain ⟨s,h⟩ := h; exact (s.jumps h).1

namespace Co

theorem top_good (hg : SndR g) {C : Co} (hj : 4 < j) (h : top (keyG g) C j = some k) : KGoodS k := sp_good (top_step hg C hj h)

/-- The largest step is `m`, not above `k`, and it is `k` if the amount is not empty. -/
def Tp (g : Rdr) (C : Co) (j : ℕ) (k : SKey) (c : Cnf) : Prop :=
  ∃ m, top (keyG g) C j = some m ∧ SLe m k ∧ (c ≠ [] → m = k)

theorem absorb_le {m : SKey} (g : KGoodS k) (g' : KGoodS m) (h : absorbS D k m c = some d) : SLe m k ∧ (d ≠ [] → m = k) := by
  rcases absorbS_lt g g' h with ⟨a,_⟩|⟨a,b⟩
  · exact ⟨.inl a,fun _ => a⟩
  · exact ⟨.inr a,fun h => absurd b h⟩

theorem add_empty (h : cnfAdd c d ≠ []) : c ≠ [] ∨ d ≠ [] := by
  by_contra q
  obtain ⟨rfl,rfl⟩ := not_or.mp q |>.imp not_not.mp not_not.mp
  exact h rfl

theorem Tp.cat (hg : SndR g) {A B : Co} (hj : 4 < j) (h : Tp g A j k c) (h' : Tp g B (j+(A.den j).length) k d) :
    Tp g (.cat A B) j k (cnfAdd c d) := by
  obtain ⟨m,a,l,e⟩ := h
  obtain ⟨m',a',l',e'⟩ := h'
  refine ⟨maxK m m',by rw [top,a,Option.bind_some,a']; rfl,maxK_le l l',fun ne => ?_⟩
  obtain ⟨p,q⟩ := maxK_ge (top_good hg hj a) (top_good hg (by omega) a')
  rcases add_empty ne with r|r
  · rw [e r] at p ⊢; exact ((maxK_le (.inl rfl) l').anti p)
  · rw [e' r] at q ⊢; exact ((maxK_le l (.inl rfl)).anti q)

/-- **The marker is forced:** the amounts of a word in the step `k` and its largest step. -/
theorem am_top (hg : SndR g) (gk : KGoodS k) : ∀ (C : Co) {j : ℕ} {c : Cnf}, 4 < j → am (keyG g) (letG g) D C j k = some c → Tp g C j k c
  | .st T, j, c, hj, h => by
    rw [am] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨m,by rw [top]; exact hm,absorb_le gk (top_good hg hj (C:=.st T) (by rw [top]; exact hm)) h⟩
  | .cat a b, j, c, hj, h => by
    rw [am] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (am_top hg gk a hj hx).cat hg hj (am_top hg gk b (by omega) hy)
  | .ov a X, j, c, hj, h => by
    rw [am] at h
    split at h
    next T hT =>
      obtain rfl := asSt_some hT
      obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
      have t : top (keyG g) (.ov (.st T) X) j = some m := by rw [top,top]; exact hm
      exact ⟨m,t,absorb_le gk (top_good hg hj t) h⟩
    next =>
      obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨m,by rw [top]; exact hm,absorb_le gk (top_good hg hj hm) h⟩
  | .mk a x v, j, c, hj, h => by
    rw [am] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨m,by rw [top]; exact hm,absorb_le gk (top_good hg hj hm) h⟩

theorem bind_absorb {o : Option Cnf} {m : SKey} (gm : KGoodS m) :
    (o.bind fun d => absorbS D k m d) = (o.bind fun d => absorbS D m m d).bind fun d => absorbS D k m d := by
  cases o with
  | none => rfl
  | some d => simp only [Option.bind_some,absorbS_same gm]

/-- The amount of a piece in any step, from the one in its largest step. -/
theorem am_piece (hg : SndR g) {C : Co} (hj : 4 < j) (p : C.isCat = false) (h : top (keyG g) C j = some m') (k : SKey) :
    am (keyG g) (letG g) D C j k = (am (keyG g) (letG g) D C j m').bind fun d => absorbS D k m' d := by
  have gm := top_good hg hj h
  cases C with
  | cat _ _ => cases p
  | st T => rw [top] at h; rw [am,am,h]; exact bind_absorb (o:=some _) gm
  | ov a X =>
    rw [top] at h
    rw [am,am]
    split
    next T hT =>
      obtain rfl := asSt_some hT
      rw [top] at h; rw [h]; exact bind_absorb gm
    next =>
      rw [h,Option.bind_some,Option.bind_some]
      cases am (keyG g) (letG g) D a j m' with
      | none => rfl
      | some c => exact bind_absorb gm
  | mk a x v =>
    rw [top] at h
    rw [am,am,h]; exact bind_absorb gm

theorem am_good (hg : SndR g) (ok : D.Ok) {C : Co} (hj : 4 < j) (sk : ∃ s : Sp, s.key = some k)
    (h : am (keyG g) (letG g) D C j k = some c) : Gen.Good c := by
  obtain ⟨e,E⟩ := am_word hg ok C hj sk h
  obtain ⟨s,sk⟩ := sk
  obtain ⟨g1,j1⟩ := s.jumps sk
  exact (e.spec ok g1 j1 le_rfl D.rank_eps E.inc).good

/-! ## `catN` -/

theorem catN_den (a b : Co) (f : a.Full) (hj : 4 ≤ j) : (catN a b).den j = a.den j ++ b.den (j+(a.den j).length) := by
  induction a generalizing j with
  | cat a1 a2 _ ih => rw [catN,den,ih f.2 (by omega),den,List.append_assoc,List.length_append,Nat.add_assoc]
  | _ => rfl

theorem catN_am (hg : SndR g) (ok : D.Ok) (sk : ∃ s : Sp, s.key = some k) : ∀ {A B : Co} {j : ℕ} {c d : Cnf}, 4 < j →
    am (keyG g) (letG g) D A j k = some c → am (keyG g) (letG g) D B (j+(A.den j).length) k = some d →
      am (keyG g) (letG g) D (catN A B) j k = some (cnfAdd c d)
  | .cat a1 a2, B, j, c, d, hj, h, h' => by
    rw [am] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [den,List.length_append,← Nat.add_assoc] at h'
    rw [catN,am,hx,Option.bind_some,catN_am hg ok sk (by omega) hy h',Option.map_some,
      add_assoc' (am_good hg ok hj sk hx) (am_good hg ok (by omega) sk hy) (am_good hg ok (by omega) sk h')]
  | .st _, B, j, c, d, hj, h, h' => by change am _ _ D (.cat _ B) j k = _; rw [am,h,Option.bind_some,h']; rfl
  | .ov _ _, B, j, c, d, hj, h, h' => by change am _ _ D (.cat _ B) j k = _; rw [am,h,Option.bind_some,h']; rfl
  | .mk _ _ _, B, j, c, d, hj, h, h' => by change am _ _ D (.cat _ B) j k = _; rw [am,h,Option.bind_some,h']; rfl

theorem catN_top (hg : SndR g) : ∀ {A B : Co} {j : ℕ} {a b : SKey}, 4 < j → top (keyG g) A j = some a →
    top (keyG g) B (j+(A.den j).length) = some b → top (keyG g) (catN A B) j = some (maxK a b)
  | .cat a1 a2, B, j, a, b, hj, h, h' => by
    rw [top] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [den,List.length_append,← Nat.add_assoc] at h'
    rw [catN,top,hx,Option.bind_some,catN_top hg (by omega) hy h',Option.map_some,
      maxK_assoc (top_good hg hj hx) (top_good hg (by omega) hy) (top_good hg (by omega) h')]
  | .st _, B, j, a, b, hj, h, h' => by change top _ (.cat _ B) j = _; rw [top,h,Option.bind_some,h']; rfl
  | .ov _ _, B, j, a, b, hj, h, h' => by change top _ (.cat _ B) j = _; rw [top,h,Option.bind_some,h']; rfl
  | .mk _ _ _, B, j, a, b, hj, h, h' => by change top _ (.cat _ B) j = _; rw [top,h,Option.bind_some,h']; rfl

theorem Tp.catN (hg : SndR g) {A B : Co} (hj : 4 < j) (h : Tp g A j k c) (h' : Tp g B (j+(A.den j).length) k d) :
    Tp g (catN A B) j k (cnfAdd c d) := by
  obtain ⟨m,a,l⟩ := h.cat hg hj h'
  obtain ⟨x,hx,_⟩ := h
  obtain ⟨y,hy,_⟩ := h'
  rw [top,hx,Option.bind_some,hy] at a
  obtain rfl := Option.some.inj a
  exact ⟨_,catN_top hg hj hx hy,l⟩

theorem catN_prt (K Λ) : ∀ (A B : Co) (j : ℕ), prt K Λ (catN A B) j = prt K Λ (.cat A B) j
  | .cat a1 a2, B, j => by
    rw [catN,prt,catN_prt K Λ a2 B,prt,prt,prt,List.append_assoc,den,List.length_append,Nat.add_assoc]
  | .st _, _, _ => rfl
  | .ov _ _, _, _ => rfl
  | .mk _ _ _, _, _ => rfl

theorem catN_lastK (K) : ∀ (A B : Co) (j : ℕ), lastK K (catN A B) j = lastK K B (j+(A.den j).length)
  | .cat a1 a2, B, j => by rw [catN,lastK,catN_lastK K a2 B,den,List.length_append,Nat.add_assoc]
  | .st _, _, _ => rfl
  | .ov _ _, _, _ => rfl
  | .mk _ _ _, _, _ => rfl

theorem catN_dpC : ∀ (A B : Co) (o : Bool) (j x : ℕ), A.Full → dpC o (catN A B) j x = dpC o (.cat A B) j x
  | .cat a1 a2, B, o, j, x, f => by
    have p := Full.pos f.2 (j+(a1.den j).length)
    have e : ∀ o, dpC o (catN a2 B) (j+(a1.den j).length) x = dpC o (.cat a2 B) (j+(a1.den j).length) x :=
      fun o => catN_dpC a2 B o _ x f.2
    rw [catN,dpC,e,dpC,dpC,dpC,den,List.length_append]
    simp only [Nat.add_assoc] at p ⊢
    split_ifs <;> first | rfl | omega
  | .st _, _, _, _, _, _ => rfl
  | .ov _ _, _, _, _, _, _ => rfl
  | .mk _ _ _, _, _, _, _, _ => rfl

theorem catN_ds (K Λ) : ∀ (A B : Co) (j x : ℕ), A.Full → (x < j+(A.den j).length) → ds K Λ D (catN A B) j x = ds K Λ D A j x
  | .cat a1 a2, B, j, x, f, l => by
    rw [catN,ds,ds]
  | .st _, _, _, _, _, l => by change ds K Λ D (.cat _ _) _ _ = _; rw [ds,if_pos l]
  | .ov _ _, _, _, _, _, l => by change ds K Λ D (.cat _ _) _ _ = _; rw [ds,if_pos l]
  | .mk _ _ _, _, _, _, _, l => by change ds K Λ D (.cat _ _) _ _ = _; rw [ds,if_pos l]

theorem dpC_lt : ∀ (C : Co) {o : Bool} {j x d : ℕ}, C.Full → dpC o C j x = some d → j < x ∧ x < j+(C.den j).length
  | .cat a b, o, j, x, d, f, h => by
    have p := Full.pos f.1 j
    have p' := Full.pos f.2 (j+(a.den j).length)
    rw [dpC] at h
    rw [den,List.length_append]
    split_ifs at h with q q'
    · have := dpC_lt a f.1 h; omega
    · omega
    · have := dpC_lt b f.2 h; omega
  | .ov a X, o, j, x, d, f, h => by
    rw [dpC] at h
    split at h
    · obtain ⟨t,ht,_⟩ := Option.map_eq_some_iff.mp h
      have := dpC_lt a f ht
      rw [den,List.length_append]; omega
    · cases h
  | .st _, _, _, _, _, _, h => by cases h
  | .mk _ _ _, _, _, _, _, _, h => by cases h

theorem ds_lt (K Λ) : ∀ (C : Co) {j x : ℕ} {t : ℕ × ℕ}, C.Full → ds K Λ D C j x = some t → j < x ∧ x < j+(C.den j).length
  | .cat a b, j, x, t, f, h => by
    rw [ds] at h
    split at h
    · have := ds_lt K Λ a f.1 h
      rw [den,List.length_append]; omega
    · cases h
  | .ov a X, j, x, t, f, h => by
    rw [ds] at h
    rw [den,List.length_append]
    split at h
    · split at h
      next q => have := dpC_lt a f q; omega
      next => have := ds_lt K Λ a f h; omega
    · cases h
  | .mk a y v, j, x, t, f, h => by
    rw [ds] at h
    rw [den,List.length_append]
    split at h
    · obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
      · obtain ⟨t',ht,_⟩ := Option.map_eq_some_iff.mp h
        have := ds_lt K Λ a f ht; omega
    · cases h
  | .st _, _, _, _, _, h => by simp [ds] at h

/-- A cut that is new and has rows already does not occur. -/
theorem ds_dpC (K Λ) : ∀ (C : Co) {j x m : ℕ} {t : ℕ × ℕ}, ds K Λ D C j x = some t → dpC true C j x = some m → t = (m,0)
  | .cat a b, j, x, m, t, h, h' => by
    rw [ds] at h; rw [dpC] at h'
    split at h
    next q => rw [if_pos q] at h'; exact ds_dpC K Λ a h h'
    · cases h
  | .ov a X, j, x, m, t, h, h' => by
    rw [ds] at h; rw [dpC] at h'
    split at h
    next q =>
      rw [if_pos q] at h'
      obtain ⟨d,hd,e⟩ := Option.map_eq_some_iff.mp h'
      rw [if_pos rfl] at e; subst e
      rw [hd] at h
      exact (Option.some.inj h).symm
    · cases h
  | .st _, _, _, _, _, _, h => by cases h
  | .mk _ _ _, _, _, _, _, _, h => by cases h

theorem caps_len {Y : Pat} (h : Y = capsP Y.length) : product Y c34 = capsP (product Y c34).length := by
  conv_lhs => rw [h]
  rw [capsP_mul,prod_len]; rfl

/-- The cuts under one closing row more. -/
theorem ovN_dpC (A : Co) {o : Bool} {t : ℕ} (h : dpC true A j x = some t) :
    dpC o (ovN A c34) j x = some (if o = true then t else t+1) := by
  have one : c34 = capsP c34.length := rfl
  cases A with
  | ov a Y =>
    rw [dpC] at h
    split at h
    next q =>
      obtain ⟨d,hd,e⟩ := Option.map_eq_some_iff.mp h
      rw [if_pos rfl] at e; subst e
      rw [ovN,dpC,if_pos (caps_len q),hd]; rfl
    · cases h
  | cat a b => change dpC o (.ov (.cat a b) c34) j x = _; rw [dpC,if_pos one,h]; rfl
  | st _ => cases h
  | mk _ _ _ => cases h

theorem ovN_ds (K Λ) (A : Co) {t : ℕ × ℕ} (h : ds K Λ D A j x = some t) : ds K Λ D (ovN A c34) j x = some t := by
  have one : c34 = capsP c34.length := rfl
  have gen : ds K Λ D (.ov A c34) j x = some t := by
    rw [ds,if_pos one]
    split
    next q => rw [ds_dpC K Λ A h q]
    next => exact h
  cases A with
  | ov a Y =>
    rw [ds] at h
    split at h
    next q => rw [ovN,ds,if_pos (caps_len q)]; exact h
    · cases h
  | _ => exact gen

theorem ovN_new (K Λ) (A : Co) {t : ℕ} (h : dpC true A j x = some t) : ds K Λ D (ovN A c34) j x = some (t,0) := by
  have one : c34 = capsP c34.length := rfl
  have gen : ds K Λ D (.ov A c34) j x = some (t,0) := by rw [ds,if_pos one,h]
  cases A with
  | ov a Y =>
    rw [dpC] at h
    split at h
    next q =>
      obtain ⟨d,hd,e⟩ := Option.map_eq_some_iff.mp h
      rw [if_pos rfl] at e; subst e
      rw [ovN,ds,if_pos (caps_len q),hd]
    · cases h
  | _ => exact gen

end Co

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

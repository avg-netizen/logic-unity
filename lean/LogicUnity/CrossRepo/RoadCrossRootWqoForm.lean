import LogicUnity.CrossRepo.RoadCrossRootWqoRead

/-!
# CROSS-ROOT: unique reading of trees

`Tr.low s`: the bottom of `s`, a leaf, a source or a `stub`, under all rows. `Tr.wd s`: the words of all rows over it, one after
the other, in the constructors of `Co` (closed and inner rows become closed words).
* **`tree_reading`**: two described trees have the same rows exactly if the bottoms have the same rows and the words are joined by
  the rewritings, or the longer bottom is a leaf or a source whose rows are the other bottom followed by a word, and that word
  before the one is joined to the other.
* **`tape_form`**: all described trees of a tape have this relation to one of them, a tree with the shortest bottom.
* `stub_unique`: a `stub` is only a `stub` over the same rows (or a literal leaf).
* `steps_same`: words with the same rows have the same steps at the same slots, with the same stages and parts with the same rows.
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
variable {D D' : Desc} {k k' : SKey} {c c' : Cnf} {U X : Pat} {j n : ℕ}

namespace Co

/-- The steps with their slots. -/
def steps : Co → ℕ → List (ℕ × Pat)
  | .st T, j => [(j,T)]
  | .cat a b, j => a.steps j ++ b.steps (j+(a.den j).length)
  | .ov a _, j => a.steps j
  | .mk a _ _, j => a.steps j

/-- The rewritings keep the steps and their slots. -/
theorem Rw.steps {a b : Co} (h : Rw a b) : a.Full → ∀ j, 4 ≤ j → a.steps j = b.steps j := by
  induction h with
  | refl a => exact fun _ _ _ => rfl
  | symm h ih => exact fun f j l => (ih (h.rows.1.mpr f) j l).symm
  | trans h _ i k => exact fun f j l => (i f j l).trans (k (h.rows.1.mp f) j l)
  | cat h _ i k =>
    intro f j l
    rw [Co.steps,Co.steps,i f.1 j l,k f.2 _ (by omega),h.rows.2 f.1 j l]
  | ov X _ i => exact fun f j l => i f j l
  | mk x v _ i => exact fun f j l => i f j l
  | assoc a b c => exact fun f j l => by simp only [Co.steps,Co.den,List.length_append,List.append_assoc,Nat.add_assoc]
  | ovov a X Y => exact fun _ _ _ => rfl
  | mkmk a x u v => exact fun _ _ _ => rfl

/-- Every step is a step of the class, with a key. -/
def Real (e : Co) (j : ℕ) : Prop := ∀ t ∈ e.steps j, ∃ s : Sp, s.key.isSome = true ∧ t.2 = s.step t.1

/-- A good word of the class starts with the first row of a step. -/
theorem first_stub : ∀ (e : Co) {j : ℕ}, 4 < j → e.Ok j → e.Real j → (e.den j)[0]? = some (BOGainMultiplication.stub j)
  | .st T, j, hj, _, r => by
    obtain ⟨s,_,e⟩ := r (j,T) List.mem_cons_self
    rw [den,show T = s.step j from e]; exact s.head hj
  | .cat a b, j, hj, h, r => by
    rw [den,List.getElem?_append_left h.1.pos]
    exact a.first_stub hj h.1 fun t m => r t (List.mem_append_left _ m)
  | .ov a X, j, hj, h, r => by rw [den,List.getElem?_append_left h.1.pos]; exact a.first_stub hj h.1 r
  | .mk a x v, j, hj, h, r => by rw [den,List.getElem?_append_left h.1.pos]; exact a.first_stub hj h.1 r

theorem stub_marks {p : ℕ} (hp : 4 < p) (S : St) :
    marks [BOGainMultiplication.stub p,nodeRow p (p+1),nodeRow (p+1) (p+2)] p S =
      ([none,none,none],⟨p::S.st,some (p,false)⟩) := by
  have a : nodeRow p (p+1) ≠ BOGainMultiplication.stub (p+1) := ne_stub (by rw [tgt_node (by omega)]; simp; omega)
  have b : nodeRow (p+1) (p+2) ≠ BOGainMultiplication.stub (p+2) := ne_stub (by rw [tgt_node (by omega)]; simp; omega)
  have i : inStep (some (p,true)) (p+1) (nodeRow p (p+1)) = true := by simp [inStep]
  have i' : inStep (some (p,false)) (p+2) (nodeRow (p+1) (p+2)) = true := by
    simp [inStep,nodeRow]
  have m : (nodeRow p (p+1)).1.contains 3 = false := by
    rw [Bool.eq_false_iff]; intro c
    have := (node_mem (by omega)).mp (List.contains_iff_mem.mp c); omega
  have m' : (nodeRow (p+1) (p+2)).1.contains 3 = false := by
    rw [Bool.eq_false_iff]; intro c
    have := (node_mem (by omega)).mp (List.contains_iff_mem.mp c); omega
  have s1 : scanR S p (BOGainMultiplication.stub p) = (none,⟨p::S.st,some (p,true)⟩) := by unfold scanR; rw [if_pos rfl]
  have s2 : ∀ st, scanR ⟨st,some (p,true)⟩ (p+1) (nodeRow p (p+1)) = (none,⟨st,some (p,false)⟩) := by
    intro st; unfold scanR; rw [if_neg a]; simp only [i,if_true,Option.map_some,m]
  have s3 : ∀ st, scanR ⟨st,some (p,false)⟩ (p+1+1) (nodeRow (p+1) (p+2)) = (none,⟨st,some (p,false)⟩) := by
    intro st; unfold scanR; rw [if_neg b]; simp only [i',if_true,Option.map_some,m']
  simp only [marks,s1,s2,s3]

/-- The three rows of a `stub` are not a step of the class. -/
theorem stub_step {p : ℕ} (hp : 4 < p) (s : Sp) :
    s.step p ≠ [BOGainMultiplication.stub p,nodeRow p (p+1),nodeRow (p+1) (p+2)] := by
  intro e
  have c := congrArg cnt e
  have r : cnt [BOGainMultiplication.stub p,nodeRow p (p+1),nodeRow (p+1) (p+2)] = 1 := by
    change cnt ([BOGainMultiplication.stub p,nodeRow p (p+1)] ++ [nodeRow (p+1) (p+2)]) = 1
    rw [cnt_append,cnt_pair (by simp [BOGainMultiplication.stub]) (by omega) (by omega)]
    have : cnt [nodeRow (p+1) (p+2)] = 0 := cnt_low (j:=p) (by omega) fun r m => by
      rw [List.mem_singleton.mp m]; intro x q
      have := (node_mem (by omega)).mp q; omega
    rw [this]
  cases s with
  | eps => have := congrArg List.length e; rw [Sp.step] at this; simp [epsStep] at this
  | ins i p' q => rw [r,cnt_ins hp] at c; omega

/-- The three rows of a `stub` are not the end of a word. -/
theorem no_stub {e : Co} {A : Pat} (hj : 4 < j) (h : e.Ok j) (r : e.Real j)
    (q : e.den j = A ++ [BOGainMultiplication.stub (j+A.length),nodeRow (j+A.length) (j+A.length+1),
      nodeRow (j+A.length+1) (j+A.length+2)]) : False := by
  have last : ∀ w : Co, w.Piece → w.Ok (j+A.length) → w.Real (j+A.length) → w.den (j+A.length) =
      [BOGainMultiplication.stub (j+A.length),nodeRow (j+A.length) (j+A.length+1),
        nodeRow (j+A.length+1) (j+A.length+2)] → False := by
    intro w wp wo wr wd
    have a := w.marks_eq (by omega) wo ⟨[],none⟩
    rw [wd,stub_marks (by omega)] at a
    have t := (Prod.mk.inj a).1
    have bad : (w.tags (j+A.length)).getLast? = some (some (j+A.length)) → False := by
      rw [← t]; intro q; simp at q
    cases w with
    | cat _ _ => exact wp
    | st T =>
      obtain ⟨s,_,e⟩ := wr (j+A.length,T) List.mem_cons_self
      exact stub_step (by omega) s (e.symm.trans wd)
    | ov w X => exact bad (ov_last wo.2.2)
    | mk w x v => exact bad mk_last
  have a := e.marks_eq hj h ⟨[],none⟩
  rw [q,marks_append,stub_marks (by omega)] at a
  have s := (St.mk.inj (Prod.mk.inj a).2).1
  by_cases ne : A = []
  · subst ne
    have s' : e.sts j = [] := by
      have := congrArg List.length s
      simp only [marks,List.length_cons,List.length_append,List.length_nil] at this
      exact List.length_eq_zero_iff.mp (by omega)
    refine last e ?_ h r q
    cases e with
    | cat a b => rw [sts] at s'; simp at s'
    | st _ => trivial
    | ov _ _ => trivial
    | mk _ _ _ => trivial
  have m : j+A.length ∈ e.sts j := by
    have : j+A.length ∈ e.sts j ++ [j] := by rw [← s]; exact List.mem_cons_self
    rcases List.mem_append.mp this with m|m
    · exact m
    · have := List.mem_singleton.mp m
      have := List.length_pos_iff.mpr ne
      omega
  obtain ⟨u,w,g,l⟩ := cut_at e h _ m
  have d := g.den.trans q
  rw [Co.den] at d
  obtain ⟨d1,d2⟩ := List.append_inj d (by omega)
  have o := g.ok.2
  have wr : w.Real (j+A.length) := by
    intro t m
    refine r t ?_
    rw [g.rw.steps h.full j hj.le,steps,l]
    exact List.mem_append_right _ m
  rw [l] at o d2
  have b := w.marks_eq (by omega) o ⟨[],none⟩
  rw [d2,stub_marks (by omega)] at b
  have s' : w.sts (j+A.length) = [] := by
    have := congrArg List.length (St.mk.inj (Prod.mk.inj b).2).1
    simp only [List.length_cons,List.length_append,List.length_nil] at this
    exact List.length_eq_zero_iff.mp (by omega)
  refine last w ?_ o wr d2
  cases w with
  | cat a b => rw [sts] at s'; simp at s'
  | st _ => trivial
  | ov _ _ => trivial
  | mk _ _ _ => trivial

/-- Two good words with the same rows have the same steps at the same slots. -/
theorem steps_unique {c c' : Co} (hj : 4 < j) (h : c.Ok j) (h' : c'.Ok j) (e : c.den j = c'.den j) :
    c.steps j = c'.steps j := ((Rw_iff hj h h').mp e).steps h.full j hj.le

end Co

/-- All steps of the pieces have keys. -/
def Wd.Ks : Wd → Prop
  | .one s => s.key.isSome = true
  | .put s _ => s.key.isSome = true
  | .sm s _ _ => s.key.isSome = true
  | .cat a b => a.Ks ∧ b.Ks
  | .cap _ a => a.Ks
  | .inn _ a => a.Ks
  | .ptr _ a b => a.Ks ∧ b.Ks
  | .ovr _ a _ _ => a.Ks
  | .nst _ a b c => a.Ks ∧ b.Ks ∧ c.Ks
  | .hi _ w _ => w.Ks
  | .mk _ w _ _ => w.Ks

theorem inc_ks : ∀ (e : Wd) {k : SKey} {c : Cnf}, e.inc D k = some c → e.Ks
  | .one s, k, c, h => by
    rw [Wd.inc] at h; obtain ⟨k',q,_⟩ := Option.bind_eq_some_iff.mp h
    exact Option.isSome_iff_exists.mpr ⟨_,q⟩
  | .put s X, k, c, h => by
    rw [Wd.inc] at h; obtain ⟨k',q,_⟩ := Option.bind_eq_some_iff.mp h
    exact Option.isSome_iff_exists.mpr ⟨_,q⟩
  | .sm s X n, k, c, h => by
    rw [Wd.inc] at h; obtain ⟨k',q,_⟩ := Option.bind_eq_some_iff.mp h
    exact Option.isSome_iff_exists.mpr ⟨_,q⟩
  | .cat a b, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp h
    exact ⟨inc_ks a hx,inc_ks b hy⟩
  | .cap s a, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    exact inc_ks a hx
  | .inn s a, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    exact inc_ks a hx
  | .ptr s a b, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨inc_ks a hx,inc_ks b hy⟩
  | .ovr s a X n, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    exact inc_ks a hx
  | .nst s a b d, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨inc_ks a hx,inc_ks b hy,inc_ks d hz⟩
  | .hi s w N, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    exact inc_ks w hx
  | .mk s w p v, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    exact inc_ks w hx

theorem hiW_ks (s : Sp) : ∀ (m : ℕ) (w : Wd), w.Ks → (hiW s m w).Ks
  | 0, w, h => by cases w <;> exact h
  | m+1, w, h => by
    cases w with
    | cat a b => exact ⟨h.1,hiW_ks s m b h.2⟩
    | _ => exact h

theorem norm_ks : ∀ e : Wd, e.Ks → e.norm.Ks
  | .one _, h => h
  | .put _ _, h => h
  | .sm _ _ _, h => h
  | .cat a b, h => ⟨norm_ks a h.1,norm_ks b h.2⟩
  | .cap _ a, h => norm_ks a h
  | .inn _ a, h => norm_ks a h
  | .ptr _ a b, h => ⟨norm_ks a h.1,norm_ks b h.2⟩
  | .ovr _ a _ _, h => norm_ks a h
  | .nst s a b c, h => hiW_ks s 1 _ ⟨norm_ks a h.1,norm_ks b h.2.1,norm_ks c h.2.2⟩
  | .hi s w N, h => by
    rw [Wd.norm]; split_ifs
    · exact hiW_ks s (N+1) _ (norm_ks w h)
    · exact norm_ks w h
  | .mk _ w p _, h => by
    rw [Wd.norm]; split_ifs <;> exact norm_ks w h

theorem lett_real {s : Sp} (h : s.key.isSome = true) : (lett (s.step j) X).Real j := by
  intro t m
  have : t = (j,s.step j) := by
    unfold lett at m
    split_ifs at m <;> exact List.mem_singleton.mp m
  exact ⟨s,h,by rw [this]⟩

theorem Wd.core_real : ∀ (e : Wd) {j : ℕ}, 4 < j → e.Rd → e.Ks → (e.core j).Real j
  | .one s, _, _, _, k => fun t m => ⟨s,k,by rw [List.mem_singleton.mp m]⟩
  | .put _ _, _, _, _, k => lett_real k
  | .sm _ _ _, _, _, _, k => lett_real k
  | .cat a b, j, hj, h, k => by
    rw [Wd.Rd] at h
    intro t m
    rw [Wd.core,Co.steps,(a.core_ok hj h.1).den] at m
    rcases List.mem_append.mp m with m|m
    · exact a.core_real hj h.1 k.1 t m
    · exact b.core_real (by omega) h.2 k.2 t m
  | .cap _ a, j, hj, h, k => by rw [Wd.Rd] at h; exact a.core_real hj h k
  | .inn _ a, j, hj, h, k => by rw [Wd.Rd] at h; exact a.core_real hj h k
  | .ovr _ a _ _, j, hj, h, k => by rw [Wd.Rd] at h; exact a.core_real hj h.2 k
  | .mk _ w _ _, j, hj, h, k => by rw [Wd.Rd] at h; exact w.core_real hj h.2 k

/-- The same stage, and parts with the same rows. -/
def SameSp (s s' : Sp) : Prop := (s = .eps ∧ s' = .eps) ∨ ∃ i p q p' q', s = .ins i p q ∧ s' = .ins i p' q' ∧
  p.rows = p'.rows ∧ q.rows = q'.rows

theorem Co.steps_ge : ∀ (e : Co) (j : ℕ), ∀ t ∈ e.steps j, j ≤ t.1
  | .st T, j, t, m => by rw [List.mem_singleton.mp m]
  | .cat a b, j, t, m => by
    rcases List.mem_append.mp m with m|m
    · exact a.steps_ge j t m
    · have := b.steps_ge _ t m; omega
  | .ov a _, j, t, m => a.steps_ge j t m
  | .mk a _ _, j, t, m => a.steps_ge j t m

/-- **The steps of a word are read off its rows**: the same slots, the same stages, and parts with the same rows. -/
theorem steps_same {e e' : Wd} (hj : 4 < j) (h : e.inc D k = some c) (h' : e'.inc D' k' = some c') (q : e.den j = e'.den j) :
    (e.nf j).steps j = (e'.nf j).steps j ∧ (e.nf j).Real j ∧ ∀ t ∈ (e.nf j).steps j, ∀ s s' : Sp,
      s.key.isSome = true → s'.key.isSome = true → t.2 = s.step t.1 → t.2 = s'.step t.1 → SameSp s s' := by
  obtain ⟨o,d⟩ := Wd.nf_ok hj h
  obtain ⟨o',d'⟩ := Wd.nf_ok hj h'
  refine ⟨Co.steps_unique hj o o' (d.trans (q.trans d'.symm)),
    e.norm.core_real hj (Wd.rd_of_inc h).1 (norm_ks e (inc_ks e h)),fun t m s s' a a' b b' => ?_⟩
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp a
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp a'
  have := Co.steps_ge _ _ t m
  exact (step_unique (by omega) hx hy).mp (b.symm.trans b')

/-! ## Trees -/

theorem slot4 (U : Pat) : slot U = 4+U.length := by
  unfold slot; rw [List.length_append,show stem.length = 3 from rfl]; omega

/-- The word of a row: closed rows and inner rows are closed words. -/
def opW : Op → Wd → Wd
  | .opn, w => w
  | .cls, w => .cap .eps w
  | .inn, w => .inn .eps w

theorem opW_rows (o : Op) (U : Pat) (w : Wd) : opRows o U (w.den (slot U)) = U ++ (opW o w).den (slot U) := by
  have l : slot (U ++ w.den (slot U)) = slot U+(w.den (slot U)).length := slot_add _ _
  cases o
  · rfl
  · change U ++ w.den (slot U) ++ [nodeRow (slot U) (slot (U ++ w.den (slot U)))] = _
    rw [l,List.append_assoc,opW,Wd.den]; rfl
  · change (U ++ w.den (slot U)) ++ [nodeRow (slot U) (slot (U ++ w.den (slot U)))] ++
      [nodeRow (slot (U ++ w.den (slot U))) (slot ((U ++ w.den (slot U)) ++ [nodeRow (slot U) (slot (U ++ w.den (slot U)))]))] = _
    have l' : slot ((U ++ w.den (slot U)) ++ [nodeRow (slot U) (slot (U ++ w.den (slot U)))]) =
        slot U+(w.den (slot U)).length+1 := by rw [slot_add,l]; rfl
    rw [l',l,List.append_assoc,List.append_assoc,opW,Wd.den]
    unfold innStep capStep
    rw [List.append_assoc]

theorem opW_ok {o : Op} {w : Wd} (hj : 4 < j) (h : w.inc D k = some c) : ((opW o w).nf j).Ok j ∧ ((opW o w).nf j).Real j ∧
    ((opW o w).nf j).den j = (opW o w).den j := by
  obtain ⟨r,d⟩ := Wd.rd_of_inc h
  have ks : (opW o w).norm.Ks := by
    have := norm_ks w (inc_ks w h)
    cases o <;> exact this
  have f : (opW o w).norm.Rd ∧ (opW o w).norm.den j = (opW o w).den j := by
    cases o
    · exact ⟨r,d j⟩
    · refine ⟨by rw [opW,Wd.norm,Wd.Rd]; exact r,?_⟩
      rw [opW,Wd.norm,Wd.den,Wd.den,capStep,capStep,d j]
    · refine ⟨by rw [opW,Wd.norm,Wd.Rd]; exact r,?_⟩
      rw [opW,Wd.norm,Wd.den,Wd.den,innStep,innStep,capStep,capStep,d j]
  have q := (opW o w).norm.core_ok hj f.1
  exact ⟨q.ok,(opW o w).norm.core_real hj f.1 ks,q.den.trans f.2⟩

/-- The bottom of a tree, under all rows. -/
def Tr.low : Tr → Tr
  | .row _ U _ _ => U.low
  | .big _ U _ _ _ => U.low
  | s => s

/-- A word after a word that may be missing. -/
def Co.aft : Option Co → Co → Co
  | none, c => c
  | some a, c => .cat a c

/-- The word of all rows over the bottom. -/
def Tr.wd : Tr → Option Co
  | .row o U _ w => some (Co.aft U.wd ((opW o w).nf (slot U.rows)))
  | .big o U _ _ w => some (Co.aft U.wd ((opW o w).nf (slot U.rows)))
  | _ => none

/-- A leaf or a source: rows that are taken literally. -/
def Tr.lit : Tr → Prop
  | .leaf _ _ => True
  | .src _ => True
  | _ => False

def Tr.isStub (s : Tr) : Prop := ∃ V, s = .stub V

/-- What a described tree gives. -/
structure Lowd (s : Tr) : Prop where
  bot : s.low.lit ∨ s.low.isStub
  desc : s.low.desc.isSome = true
  pos : 0 < s.low.rows.length
  bare : s.wd = none → s.rows = s.low.rows
  word : ∀ c, s.wd = some c → c.Ok (slot s.low.rows) ∧ c.Real (slot s.low.rows) ∧
    s.rows = s.low.rows ++ c.den (slot s.low.rows)

theorem low_row {U : Tr} {o : Op} {w : Wd} (h : Lowd U) (i : w.inc D k = some c) :
    (Co.aft U.wd ((opW o w).nf (slot U.rows))).Ok (slot U.low.rows) ∧
    (Co.aft U.wd ((opW o w).nf (slot U.rows))).Real (slot U.low.rows) ∧
    opRows o U.rows (w.den (slot U.rows)) = U.low.rows ++ (Co.aft U.wd ((opW o w).nf (slot U.rows))).den (slot U.low.rows) := by
  have p := h.pos
  cases q : U.wd with
  | none =>
    have e := h.bare q
    have g : 4 < slot U.low.rows := by rw [slot4]; omega
    rw [Co.aft,e]
    obtain ⟨a,b,d⟩ := opW_ok (o:=o) g i
    exact ⟨a,b,by rw [d]; exact opW_rows o _ w⟩
  | some x =>
    obtain ⟨a,b,e⟩ := h.word x q
    have l : slot U.rows = slot U.low.rows+(x.den (slot U.low.rows)).length := by
      rw [e]; rw [slot_add]
    have g : 4 < slot U.rows := by rw [l]; rw [slot4]; omega
    obtain ⟨a',b',d⟩ := opW_ok (o:=o) g i
    refine ⟨⟨a,l ▸ a'⟩,?_,?_⟩
    · intro t m
      rw [Co.aft,Co.steps,← l] at m
      rcases List.mem_append.mp m with m|m
      · exact b t m
      · exact b' t m
    · rw [Co.aft,Co.den,← l,d,← List.append_assoc,← e]
      exact opW_rows o _ w

theorem Tr.low_ok : ∀ (s : Tr) {D : Desc}, s.desc = some D → Lowd s
  | .leaf U n, D, h => ⟨.inl trivial,Option.isSome_iff_exists.mpr ⟨_,h⟩,(Tr.reads _ h).len,fun _ => rfl,fun _ q => by cases q⟩
  | .src p, D, h => ⟨.inl trivial,Option.isSome_iff_exists.mpr ⟨_,h⟩,(Tr.reads _ h).len,fun _ => rfl,fun _ q => by cases q⟩
  | .stub U, D, h => ⟨.inr ⟨U,rfl⟩,Option.isSome_iff_exists.mpr ⟨_,h⟩,(Tr.reads _ h).len,fun _ => rfl,fun _ q => by cases q⟩
  | .row o U s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp h
    have u := U.low_ok hE
    refine ⟨u.bot,u.desc,u.pos,(fun q => by cases q),fun x q => ?_⟩
    obtain rfl := Option.some.inj q
    obtain ⟨a,b,e⟩ := low_row (o:=o) u hc
    exact ⟨a,b,by rw [Tr.rows]; exact e⟩
  | .big o U X s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp h
    have u := U.low_ok hE
    refine ⟨u.bot,u.desc,u.pos,(fun q => by cases q),fun x q => ?_⟩
    obtain rfl := Option.some.inj q
    obtain ⟨a,b,e⟩ := low_row (o:=o) u hc
    exact ⟨a,b,by rw [Tr.rows]; exact e⟩

/-- Words that may be missing, joined by the rewritings. -/
def ORw : Option Co → Option Co → Prop
  | none, none => True
  | some a, some b => Co.Rw a b
  | _, _ => False

/-- The same bottom rows, and words joined by the rewritings. -/
def Same (s t : Tr) : Prop := s.low.rows = t.low.rows ∧ ORw s.wd t.wd

/-- `t` has a longer literal bottom: the bottom of `s` and a word `u`; the word of `s` is `u` before the word of `t`. -/
def Ext (s t : Tr) : Prop := t.low.lit ∧ ∃ u : Co, u.Ok (slot s.low.rows) ∧
  t.low.rows = s.low.rows ++ u.den (slot s.low.rows) ∧ ∃ c, s.wd = some c ∧
    Co.Rw c (match t.wd with
      | none => u
      | some d => .cat u d)

theorem stub_rows (V : Pat) : innRows V = V ++ [BOGainMultiplication.stub (slot V),nodeRow (slot V) (slot V+1),
    nodeRow (slot V+1) (slot V+2)] := by
  have a : slot (V ++ [BOGainMultiplication.stub (slot V)]) = slot V+1 := slot_add _ _
  have b : slot ((V ++ [BOGainMultiplication.stub (slot V)]) ++ [nodeRow (slot V) (slot V+1)]) = slot V+2 := by
    rw [slot_add,a]; rfl
  unfold innRows closeAt
  rw [b,a,List.append_assoc,List.append_assoc]; rfl

/-- The part of a `stub` is unique. -/
theorem stub_unique {V V' : Tr} : (Tr.stub V).rows = (Tr.stub V').rows ↔ V.rows = V'.rows := by
  rw [Tr.rows,Tr.rows]
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  rw [stub_rows,stub_rows] at e
  exact (List.append_inj' e rfl).1

theorem ext_of_lt {s t : Tr} (hs : Lowd s) (ht : Lowd t) (e : s.rows = t.rows)
    (l : s.low.rows.length < t.low.rows.length) : Ext s t := by
  have ps := hs.pos
  have g : 4 < slot s.low.rows := by rw [slot4]; omega
  cases qs : s.wd with
  | none =>
    exfalso
    have a := congrArg List.length e
    rw [hs.bare qs] at a
    cases qt : t.wd with
    | none => rw [ht.bare qt] at a; omega
    | some d => rw [(ht.word d qt).2.2,List.length_append] at a; omega
  | some c =>
    obtain ⟨o,r,es⟩ := hs.word c qs
    have key : ∃ u : Co, u.Ok (slot s.low.rows) ∧ u.Real (slot s.low.rows) ∧
        t.low.rows = s.low.rows ++ u.den (slot s.low.rows) ∧ Co.Rw c (match t.wd with
          | none => u
          | some d => .cat u d) := by
      cases qt : t.wd with
      | none => exact ⟨c,o,r,by rw [← ht.bare qt,← e,es],.refl c⟩
      | some d =>
        obtain ⟨o',_,et⟩ := ht.word d qt
        rw [es,et] at e
        obtain ⟨A,ne,f1,f2⟩ := Co.longer e l
        have sl : slot t.low.rows = slot s.low.rows+A.length := by
          rw [f1]; rw [slot_add]
        rw [sl] at o' f2
        obtain ⟨u,uo,ud,ur⟩ := Co.suffix_word g o ne o' f2
        refine ⟨u,uo,fun x m => r x ?_,by rw [ud]; exact f1,ur⟩
        rw [ur.steps o.full _ g.le,Co.steps]
        exact List.mem_append_left _ m
    obtain ⟨u,uo,ur,f,rw⟩ := key
    refine ⟨?_,u,uo,f,c,qs,rw⟩
    refine ht.bot.resolve_right fun ⟨V,q⟩ => ?_
    rw [q,Tr.rows,stub_rows] at f
    rw [q,Tr.rows,stub_rows,List.length_append] at l
    simp only [List.length_cons,List.length_nil] at l
    -- the bottom of `s` ends before, inside or at the start of the three rows
    rcases Nat.lt_or_ge V.rows.length s.low.rows.length with lt|ge
    · obtain ⟨B,ne,b1,b2⟩ := Co.longer f lt
      -- then the word starts inside the three rows
      have h0 : (u.den (slot s.low.rows))[0]? = some (BOGainMultiplication.stub (slot s.low.rows)) := by
        exact u.first_stub g uo ur
      have m : BOGainMultiplication.stub (slot s.low.rows) ∈ [nodeRow (slot V.rows) (slot V.rows+1),
          nodeRow (slot V.rows+1) (slot V.rows+2)] := by
        cases B with
        | nil => exact absurd rfl ne
        | cons r B =>
          have b2 := (List.cons.inj b2).2
          rw [b2]
          exact List.mem_append_right _ (List.mem_of_getElem? h0)
      have g' : 3 < slot V.rows := by rw [slot4]; omega
      have t3 := tgt_stub (slot s.low.rows)
      rcases List.mem_cons.mp m with m|m
      · rw [m,tgt_node (by omega)] at t3; have := Option.some.inj t3; omega
      · rw [List.mem_singleton.mp m,tgt_node (by omega)] at t3; have := Option.some.inj t3; omega
    · obtain ⟨B,b1⟩ : ∃ B, V.rows = s.low.rows ++ B := by
        have := List.append_eq_append_iff.mp f
        rcases this with ⟨B,x,_⟩|⟨B,x,_⟩
        · have := congrArg List.length x
          rw [List.length_append] at this
          have : B = [] := List.length_eq_zero_iff.mp (by omega)
          subst this
          exact ⟨[],by rw [x]; simp⟩
        · exact ⟨B,x⟩
      have sl : slot V.rows = slot s.low.rows+B.length := by
        rw [b1]; rw [slot_add]
      rw [sl,b1,List.append_assoc] at f
      exact Co.no_stub g uo ur (List.append_cancel_left f).symm

theorem reading_low {s t : Tr} (hs : Lowd s) (ht : Lowd t) : s.rows = t.rows ↔ Same s t ∨ Ext s t ∨ Ext t s := by
  have back : ∀ {s t : Tr}, Lowd s → Lowd t → Ext s t → s.rows = t.rows := by
    intro s t hs ht ⟨_,u,uo,f,c,qs,r⟩
    have g : 4 < slot s.low.rows := by have := hs.pos; rw [slot4]; omega
    obtain ⟨o,_,es⟩ := hs.word c qs
    have d := r.rows.2 o.full _ g.le
    cases qt : t.wd with
    | none => rw [qt] at d; rw [es,ht.bare qt,f,d]
    | some x =>
      rw [qt] at d
      have sl : slot t.low.rows = slot s.low.rows+(u.den (slot s.low.rows)).length := by
        rw [f]; rw [slot_add]
      rw [es,(ht.word x qt).2.2,d,sl,f,Co.den,List.append_assoc]
  constructor
  · intro e
    rcases lt_trichotomy s.low.rows.length t.low.rows.length with l|l|l
    · exact .inr (.inl (ext_of_lt hs ht e l))
    · refine .inl ?_
      have g : 4 < slot s.low.rows := by have := hs.pos; rw [slot4]; omega
      cases qs : s.wd with
      | none =>
        cases qt : t.wd with
        | none => exact ⟨by rw [← hs.bare qs,← ht.bare qt,e],by rw [qs,qt]; trivial⟩
        | some d =>
          have a := congrArg List.length e
          obtain ⟨o,_,et⟩ := ht.word d qt
          have := o.pos
          rw [hs.bare qs,et,List.length_append] at a; omega
      | some c =>
        obtain ⟨o,_,es⟩ := hs.word c qs
        cases qt : t.wd with
        | none =>
          have a := congrArg List.length e
          have := o.pos
          rw [ht.bare qt,es,List.length_append] at a; omega
        | some d =>
          obtain ⟨o',_,et⟩ := ht.word d qt
          rw [es,et] at e
          obtain ⟨x,y⟩ := List.append_inj e l
          rw [← x] at o' y
          refine ⟨x,?_⟩
          rw [qs,qt]
          exact (Co.Rw_iff g o o').mp y
    · exact .inr (.inr (ext_of_lt ht hs e.symm l))
  · rintro (⟨x,y⟩|h|h)
    · cases qs : s.wd with
      | none =>
        cases qt : t.wd with
        | none => rw [hs.bare qs,ht.bare qt,x]
        | some d => rw [qs,qt] at y; exact y.elim
      | some c =>
        cases qt : t.wd with
        | none => rw [qs,qt] at y; exact y.elim
        | some d =>
          rw [qs,qt] at y
          have g : 4 ≤ slot s.low.rows := by rw [slot4]; omega
          obtain ⟨o,_,es⟩ := hs.word c qs
          rw [es,(ht.word d qt).2.2,← x,Co.Rw.rows y |>.2 o.full _ g]
    · exact back hs ht h
    · exact (back ht hs h).symm

/-- **Unique reading of trees.** -/
theorem tree_reading {s t : Tr} (hs : s.desc = some D) (ht : t.desc = some D') :
    s.rows = t.rows ↔ Same s t ∨ Ext s t ∨ Ext t s := reading_low (s.low_ok hs) (t.low_ok ht)

/-- **One form for all described trees of a tape**: a tree with the shortest bottom. -/
theorem tape_form {U : Pat} (h : ∃ s : Tr, s.desc.isSome = true ∧ s.rows = U) :
    ∃ t : Tr, t.desc.isSome = true ∧ t.rows = U ∧ ∀ s : Tr, s.desc.isSome = true → s.rows = U → Same t s ∨ Ext t s := by
  classical
  have ex : ∃ n, ∃ s : Tr, (s.desc.isSome = true ∧ s.rows = U) ∧ s.low.rows.length = n := by
    obtain ⟨s,h⟩ := h; exact ⟨_,s,h,rfl⟩
  obtain ⟨t,ht,e⟩ := Nat.find_spec ex
  refine ⟨t,ht.1,ht.2,fun s hs hU => ?_⟩
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp ht.1
  obtain ⟨D',hD'⟩ := Option.isSome_iff_exists.mp hs
  rcases (tree_reading hD hD').mp (ht.2.trans hU.symm) with a|a|a
  · exact .inl a
  · exact .inr a
  · exfalso
    obtain ⟨_,u,uo,f,_⟩ := a
    have m := Nat.find_min' ex ⟨s,⟨hs,hU⟩,rfl⟩
    have := uo.pos
    rw [← e,f,List.length_append] at m
    omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

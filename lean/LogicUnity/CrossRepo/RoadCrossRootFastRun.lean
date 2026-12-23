import LogicUnity.CrossRepo.RoadCrossRootFastWord

/-!
# CROSS-ROOT: programs with a memory, their values and their cost

`Run Y m P c`: from every good state the value of `m` satisfies `P`, the state stays good, the frame holds, and the potential grows by at
most `c`. The potential counts the calls made and the calls still to be paid for the places that are missing in the tables.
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
variable {σ α β γ ν : Type}

/-- Good states, a potential and a frame. -/
structure Sys (σ : Type) where
  I : σ → Prop
  φ : σ → ℕ
  F : σ → σ → Prop
  refl : ∀ s, F s s
  tr : ∀ {s t u}, F s t → F t u → F s u

def Run (Y : Sys σ) (m : Prog σ α) (P : α → Prop) (c : ℕ) : Prop :=
  ∀ s, Y.I s → P (m s).1 ∧ Y.I (m s).2 ∧ Y.F s (m s).2 ∧ Y.φ (m s).2 ≤ Y.φ s + c

variable {Y Y' : Sys σ} {P : α → Prop} {P' : β → Prop} {c c' L B : ℕ}

theorem Run.ret {a : α} (h : P a) (c : ℕ) : Run Y (ret a) P c := fun s i => ⟨h,i,Y.refl s,Nat.le_add_right _ _⟩
theorem Run.mono {m : Prog σ α} (h : Run Y m P c) (l : c ≤ c') : Run Y m P c' := fun s i => by
  obtain ⟨a,b,d,e⟩ := h s i
  exact ⟨a,b,d,by omega⟩
theorem Run.imp {m : Prog σ α} {Q : α → Prop} (h : Run Y m P c) (l : ∀ a, P a → Q a) : Run Y m Q c := fun s i => by
  obtain ⟨a,b,d,e⟩ := h s i
  exact ⟨l _ a,b,d,e⟩
theorem Run.eq {m : Prog σ α} {a b : α} (h : Run Y m (· = a) c) (e : a = b) : Run Y m (· = b) c := e ▸ h
theorem Run.next {m : Prog σ α} {f : α → Prog σ β} (h : Run Y m P c) (k : ∀ a, P a → Run Y (f a) P' c') :
    Run Y (m.next f) P' (c+c') := fun s i => by
  obtain ⟨a,b,d,e⟩ := h s i
  obtain ⟨a',b',d',e'⟩ := k _ a _ b
  exact ⟨a',b',Y.tr d d',by show Y.φ (f (m s).1 (m s).2).2 ≤ _; omega⟩
theorem Run.bnd {m : Prog σ (Option α)} {a : Option α} {f : α → Prog σ (Option β)} {g : α → Option β} (h : Run Y m (· = a) c)
    (k : ∀ x, a = some x → Run Y (f x) (· = g x) c') : Run Y (m.bnd f) (· = a.bind g) (c+c') := by
  refine h.next ?_
  intro r hr
  rw [hr]; clear hr
  cases a with
  | none => exact .ret rfl _
  | some x => exact k x rfl
theorem Run.els {m : Prog σ (Option α)} {a : Option α} {f : Unit → Prog σ (Option α)} {g : Unit → Option α} (h : Run Y m (· = a) c)
    (k : a = none → Run Y (f ()) (· = g ()) c') : Run Y (m.els f) (· = a.orElse g) (c+c') := by
  refine h.next ?_
  intro r hr
  rw [hr]; clear hr
  cases a with
  | none => exact k rfl
  | some x => exact .ret rfl _
theorem Run.ite {p : Prop} [Decidable p] {m m' : Prog σ α} {a a' : α} (h : p → Run Y m (· = a) c) (h' : ¬ p → Run Y m' (· = a') c) :
    Run Y (if p then m else m') (· = if p then a else a') c := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem Run.fst1 {f : α → Prog σ (Option β)} {g : α → Option β} : ∀ (l : List α), (∀ x ∈ l, Run Y (f x) (· = g x) c) →
    ∀ {L}, l.length ≤ L → Run Y (fst1 f l) (· = l.findSome? g) (L*c)
  | [], _, _, _ => .ret rfl _
  | x::l, h, L, hl => by
    have e : (x::l).findSome? g = (g x).orElse fun _ => l.findSome? g := by
      rw [List.findSome?_cons]; cases g x <;> rfl
    rw [e]
    obtain ⟨L,rfl⟩ : ∃ k, L = k+1 := ⟨L-1,by rw [List.length_cons] at hl; omega⟩
    refine Run.mono ((h x List.mem_cons_self).els fun _ => Run.fst1 l (fun y m => h y (List.mem_cons_of_mem _ m))
      (Nat.le_of_succ_le_succ hl)) ?_
    rw [Nat.succ_mul,Nat.add_comm]
/-- Joined lists, each with its own answers. -/
theorem Run.allL {κ : Type} [DecidableEq κ] {f : α → Prog σ (List (κ × Cnf))} {g : α → κ → Option Cnf} : ∀ (l : List α),
    (∀ x ∈ l, Run Y (f x) (Holds · (g x)) c) → ∀ {L}, l.length ≤ L →
      Run Y (allL f l) (Holds · fun i => l.findSome? fun x => g x i) (L*c)
  | [], _, _, _ => .ret (fun _ => rfl) _
  | x::l, h, L, hl => by
    obtain ⟨L,rfl⟩ : ∃ k, L = k+1 := ⟨L-1,by rw [List.length_cons] at hl; omega⟩
    refine Run.mono ((h x List.mem_cons_self).next fun a ha => (Run.allL l (fun y m => h y (List.mem_cons_of_mem _ m))
      (Nat.le_of_succ_le_succ hl)).next (c':=0) fun b hb => .ret ?_ _) (by rw [Nat.succ_mul]; omega)
    exact (ha.append hb).cast fun i => by rw [List.findSome?_cons]; cases g x i <;> rfl
theorem Run.allE {f : α → Prog σ (List β)} {g : α → List β} : ∀ (l : List α), (∀ x ∈ l, Run Y (f x) (· = g x) c) →
    ∀ {L}, l.length ≤ L → Run Y (Gen.allL f l) (· = l.flatMap g) (L*c)
  | [], _, _, _ => .ret rfl _
  | x::l, h, L, hl => by
    obtain ⟨L,rfl⟩ : ∃ k, L = k+1 := ⟨L-1,by rw [List.length_cons] at hl; omega⟩
    refine Run.mono ((h x List.mem_cons_self).next fun a ha => (Run.allE l (fun y m => h y (List.mem_cons_of_mem _ m))
      (Nat.le_of_succ_le_succ hl)).next (c':=0) fun b hb => .ret ?_ _) (by rw [Nat.succ_mul]; omega)
    rw [ha,hb,List.flatMap_cons]
theorem Run.sel {κ : Type} [DecidableEq κ] {m : Prog σ (Option α)} {a : Option α} {f : α → Prog σ (List (κ × Cnf))} {g : α → κ → Option Cnf}
    (h : Run Y m (· = a) c) (k : ∀ x, a = some x → Run Y (f x) (Holds · (g x)) c') :
    Run Y (m.sel f) (Holds · fun i => a.bind fun x => g x i) (c+c') := by
  refine h.next ?_
  intro r hr
  rw [hr]; clear hr
  cases a with
  | none => exact .ret (fun _ => rfl) _
  | some x => exact k x rfl
theorem Run.itH {κ : Type} [DecidableEq κ] {p : Prop} [Decidable p] {m m' : Prog σ (List (κ × Cnf))} {g g' : κ → Option Cnf}
    (h : p → Run Y m (Holds · g) c) (h' : ¬ p → Run Y m' (Holds · g') c) :
    Run Y (if p then m else m') (Holds · fun i => if p then g i else g' i) c := by
  by_cases q : p
  · simp only [if_pos q]; exact h q
  · simp only [if_neg q]; exact h' q

/-! ## Tables -/

def tick (s : Mem) : Mem := {s with tk := s.tk+1}

theorem Run.memo {Y Y' : Sys Mem} {P : ν → Prop} {look : Mem → Option ν} {add : ν → Mem → Mem} {m : Unit → PM ν}
    (hit : ∀ s v, Y.I s → look s = some v → P v ∧ Y.I (tick s) ∧ Y.F s (tick s) ∧ Y.φ (tick s) ≤ Y.φ s + 1)
    (hI : ∀ s, Y.I s → Y'.I s) (hφ : Y'.φ = Y.φ) (body : (∃ s, Y.I s ∧ look s = none) → Run Y' (m ()) P c)
    (hadd : ∀ s t v, Y.I s → look s = none → Y'.I t → Y'.F s t → P v → Y.I (add v (tick t)) ∧ Y.F s (add v (tick t)) ∧
      Y.φ (add v (tick t)) + c ≤ Y.φ t + 1) : Run Y (memo look add m) P 1 := by
  intro s i
  unfold Gen.memo
  cases h : look s with
  | some v => exact hit s v i h
  | none =>
    obtain ⟨a,b,d,e⟩ := body ⟨s,i,h⟩ s (hI s i)
    obtain ⟨a',b',d'⟩ := hadd s _ _ i h b d a
    refine ⟨a,a',b',?_⟩
    rw [hφ] at e
    show Y.φ (add (m () s).1 (tick (m () s).2)) ≤ _
    omega

/-- The places of `K` that are missing. -/
def miss {κ ν : Type} [Code κ] [DecidableEq κ] (K : Finset κ) (t : Tab κ ν) : ℕ := (K.filter fun k => (t.look k).isNone = true).card

theorem miss_le {κ ν : Type} [Code κ] [DecidableEq κ] (K : Finset κ) (t : Tab κ ν) : miss K t ≤ K.card := Finset.card_filter_le _ _

theorem miss_add {κ ν : Type} [Code κ] [DecidableEq κ] {K : Finset κ} {t : Tab κ ν} {k : κ} {v : ν} (h : k ∈ K) (n : t.look k = none) :
    miss K (t.add k v) + 1 ≤ miss K t := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨k,?_,?_⟩)
  · intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨a,?_⟩
    rw [Tab.look_add] at b
    split at b
    · cases b
    · exact b
  · exact Finset.mem_filter.mpr ⟨h,by rw [n]; rfl⟩
  · intro hx
    have := (Finset.mem_filter.mp hx).2
    rw [Tab.look_add,if_pos rfl] at this
    cases this

/-- What is missing among the places of rank `r` or more stays missing. -/
def Kept {κ ν : Type} [Code κ] [DecidableEq κ] (ρ : κ → ℕ) (r : ℕ) (t t' : Tab κ ν) : Prop := ∀ k, r ≤ ρ k → t.look k = none → t'.look k = none

section
variable {κ : Type} [Code κ] [DecidableEq κ] {ρ : κ → ℕ} {r r' : ℕ} {t t' t'' : Tab κ ν}
theorem Kept.refl : Kept ρ r t t := fun _ _ h => h
theorem Kept.tr (h : Kept ρ r t t') (h' : Kept ρ r t' t'') : Kept ρ r t t'' := fun k l e => h' k l (h k l e)
theorem Kept.mono (h : Kept ρ r t t') (l : r ≤ r') : Kept ρ r' t t' := fun k l' => h k (l.trans l')
theorem Kept.add (h : Kept ρ r' t t') {k : κ} {v : ν} (l : ρ k < r) (l' : r' ≤ r) : Kept ρ r t (t'.add k v) := fun k' q e => by
  rw [Tab.look_add,if_neg (by rintro rfl; omega)]; exact h k' (l'.trans q) e
end

/-! ## The system of the tapes -/

def RdOK (n : ℕ) (s : Mem) : Prop := ∀ U v, s.rd.look U = some v → v = treeD n U
def SmOK (n : ℕ) (s : Mem) : Prop := ∀ X v, s.sm.look X = some v → v = smallG n X

/-- `fam`: the tapes that can be read; `Q`: the price of one of them; tapes with `R` or more rows are not read. -/
def tapeSys (n : ℕ) (fam : Finset Pat) (Q R : ℕ) : Sys Mem where
  I s := RdOK n s ∧ SmOK n s
  φ s := s.tk + Q*miss fam s.rd
  F s t := Kept List.length R s.rd t.rd ∧ t.wd = s.wd ∧ t.ra = s.ra ∧ t.rt = s.rt
  refl _ := ⟨.refl,rfl,rfl,rfl⟩
  tr h h' := ⟨h.1.tr h'.1,h'.2.1.trans h.2.1,h'.2.2.1.trans h.2.2.1,h'.2.2.2.trans h.2.2.2⟩

variable {n Q R : ℕ} {fam : Finset Pat} {U : Pat}

theorem run_smM (X : Pat) : Run (tapeSys n fam Q R) (smM (smallG n) X) (· = smallG n X) 1 := by
  refine Run.memo (Y':=tapeSys n fam Q R) (c:=0) (fun s v i h => ⟨i.2 _ _ h,i,(tapeSys n fam Q R).refl s,?_⟩) (fun _ h => h) rfl
    (fun _ => .ret rfl _) fun s t v i h i' f e => ⟨⟨i'.1,fun X' v' h' => ?_⟩,f,?_⟩
  · show s.tk+1+Q*miss fam s.rd ≤ s.tk+Q*miss fam s.rd+1; omega
  · rw [show Tab.look _ X' = _ from Tab.look_add _ _ _ _] at h'
    split at h'
    next q => rw [← q,← e]; exact (Option.some.inj h').symm
    next => exact i'.2 _ _ h'
  · show t.tk+1+Q*miss fam t.rd+0 ≤ t.tk+Q*miss fam t.rd+1; omega

theorem run_rdM {m : Unit → PM (Option Desc)} (hU : U ∈ fam) (hR : U.length < R) {c : ℕ} (hc : c ≤ Q)
    (body : Run (tapeSys n fam Q U.length) (m ()) (· = treeD n U) c) :
    Run (tapeSys n fam Q R) (memo (fun s => s.rd.look U) (fun v s => {s with rd := s.rd.add U v}) m) (· = treeD n U) 1 := by
  refine Run.memo (Y':=tapeSys n fam Q U.length) (c:=Q) (fun s v i h => ⟨i.1 _ _ h,i,(tapeSys n fam Q R).refl s,?_⟩) (fun _ h => h) rfl
    (fun _ => body.mono hc) fun s t v i h i' f e => ⟨⟨fun X' v' h' => ?_,i'.2⟩,⟨f.1.add hR hR.le,f.2⟩,?_⟩
  · show s.tk+1+Q*miss fam s.rd ≤ s.tk+Q*miss fam s.rd+1; omega
  · rw [show Tab.look _ X' = _ from Tab.look_add _ _ _ _] at h'
    split at h'
    next q => rw [← q,← e]; exact (Option.some.inj h').symm
    next => exact i'.1 _ _ h'
  · show t.tk+1+Q*miss fam (t.rd.add U v)+Q ≤ t.tk+Q*miss fam t.rd+1
    have := Nat.mul_le_mul_left Q (miss_add (v:=v) hU (f.1 U le_rfl h))
    rw [Nat.mul_add,Nat.mul_one] at this
    omega

/-! ## The system of the words -/

/-- What is fixed while words are read: the budget, the tapes, the current tape `U`, the numbered steps, the value and the rows asked for.
`B` is the price of one word. -/
structure WC where
  n : ℕ
  fam : Finset Pat
  Q : ℕ
  R : ℕ
  B : ℕ
  U : Pat
  cs : List NCand
  D : Desc
  X : Option Pat

namespace WC
variable (w : WC)
def sc : List SCand := w.cs.map Prod.fst
/-- The answer for a word. -/
def V : RecB := wordV w.n (treeD w.n) w.sc w.D
def VA (d : ℕ) (o : Option Bool) (h : Option Pat) (k : SKey) (j : ℕ) (S : Pat) (a : ℕ) : Option Cnf :=
  rdA (w.V false) w.sc w.D (S.length+1) d o h k j S a
def VT (d z : ℕ) (h : Option Pat) (k : SKey) (j : ℕ) (S : Pat) (a : ℕ) : Option Cnf :=
  rdT (w.V false) w.sc w.D (S.length+1) d z h k j S a
def Key (k : NKey) : Prop := ∃ x ∈ w.cs, k = x.key
def hs : Finset (Option Pat) := {none,w.X}
def vs : Finset ℕ := (w.U.map fun r => r.1.getD 3 0).toFinset
def segs : Finset (ℕ × Pat) := (Finset.range (w.U.length+1) ×ˢ Finset.range (w.U.length+1)).image fun x => (x.1+4,(w.U.drop x.1).take x.2)
def Kw : Finset WKey := (Finset.univ : Finset Bool) ×ˢ w.hs ×ˢ Finset.range w.cs.length ×ˢ w.segs
def Kt : Finset TKey := (w.hs ×ˢ Finset.range w.cs.length ×ˢ w.segs ×ˢ w.vs).image fun x => (x.1,x.2.1,x.2.2.1.1,x.2.2.1.2,x.2.2.2)
def Ka : Finset AKey := (Finset.univ : Finset (Option Bool)) ×ˢ w.Kt

def WdOK (s : Mem) : Prop := ∀ b h k j S v, w.Key k → s.wd.look (b,h,k.1,j,S) = some v → v = w.V b h k.2 j S
def RaOK (s : Mem) : Prop := ∀ o h k j S a v, w.Key k → s.ra.look (o,h,k.1,j,S,a) = some v →
  Holds v (fun d => w.VA d o h k.2 j S a) ∧ Single v
def RtOK (s : Mem) : Prop := ∀ h k j S a v, w.Key k → s.rt.look (h,k.1,j,S,a) = some v →
  Holds v (fun i => w.VT i.1 i.2 h k.2 j S a) ∧ Single v

/-- Words of rank `r` or more are not read. -/
def sys (r : ℕ) : Sys Mem where
  I s := (RdOK w.n s ∧ SmOK w.n s) ∧ w.WdOK s ∧ w.RaOK s ∧ w.RtOK s
  φ s := s.tk + w.Q*miss w.fam s.rd + w.B*(miss w.Kw s.wd + miss w.Ka s.ra + miss w.Kt s.rt)
  F s t := Kept List.length w.R s.rd t.rd ∧ Kept (fun k => 2*k.2.2.2.2.length) r s.wd t.wd ∧
    Kept (fun k => 2*k.2.2.2.2.1.length+1) r s.ra t.ra ∧ Kept (fun k => 2*k.2.2.2.1.length+1) r s.rt t.rt
  refl _ := ⟨.refl,.refl,.refl,.refl⟩
  tr h h' := ⟨h.1.tr h'.1,h.2.1.tr h'.2.1,h.2.2.1.tr h'.2.2.1,h.2.2.2.tr h'.2.2.2⟩
end WC

variable {w : WC} {r r' : ℕ}

theorem Run.up {m : PM α} {P : α → Prop} (h : Run (w.sys r) m P c) (l : r ≤ r') : Run (w.sys r') m P c := fun s i => by
  obtain ⟨a,b,d,e⟩ := h s i
  exact ⟨a,b,⟨d.1,d.2.1.mono l,d.2.2.1.mono l,d.2.2.2.mono l⟩,e⟩

/-- A program that keeps the tables of words. -/
theorem Run.lift {m : PM α} {P : α → Prop} (h : Run (tapeSys w.n w.fam w.Q w.R) m P c) : Run (w.sys r) m P c := fun s i => by
  obtain ⟨a,b,⟨d,e1,e2,e3⟩,e⟩ := h s i.1
  refine ⟨a,⟨b,?_⟩,⟨d,?_,?_,?_⟩,?_⟩
  · unfold WC.WdOK WC.RaOK WC.RtOK; rw [e1,e2,e3]; exact i.2
  · rw [e1]; exact .refl
  · rw [e2]; exact .refl
  · rw [e3]; exact .refl
  · show _+_*(miss _ (m s).2.wd+miss _ (m s).2.ra+miss _ (m s).2.rt) ≤ _+_*(miss _ s.wd+miss _ s.ra+miss _ s.rt)+c
    rw [e1,e2,e3]
    change (m s).2.tk+_ ≤ s.tk+_+c at e
    omega

theorem Run.fresh {m : PM α} {P : α → Prop} (h : Run (w.sys r) m P c) :
    Run (tapeSys w.n w.fam w.Q w.R) (fresh m) P (c+w.B*(w.Kw.card+w.Ka.card+w.Kt.card)) := fun s i => by
  have i0 : (w.sys r).I {s with wd := .nil, ra := .nil, rt := .nil} := by
    refine ⟨i,?_,?_,?_⟩
    · intro _ _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ _ _ h; cases h
  obtain ⟨a,b,d,e⟩ := h _ i0
  refine ⟨a,b.1,⟨d.1,rfl,rfl,rfl⟩,?_⟩
  have := Nat.mul_le_mul_left w.B (Nat.add_le_add (Nat.add_le_add (miss_le w.Kw (Tab.nil : Tab WKey (Option Cnf)))
    (miss_le w.Ka (Tab.nil : Tab AKey AVal))) (miss_le w.Kt (Tab.nil : Tab TKey TVal)))
  change _+_*(_+_+_) ≤ s.tk+w.Q*miss w.fam s.rd+w.B*(miss _ Tab.nil+miss _ Tab.nil+miss _ Tab.nil)+c at e
  have e' := (Nat.le_add_right _ _).trans e
  change _+w.Q*miss w.fam _ ≤ s.tk+w.Q*miss w.fam s.rd+_
  refine e'.trans ?_
  omega

theorem run_wdM {m : Unit → PM (Option Cnf)} {b : Bool} {h : Option Pat} {k : NKey} {j : ℕ} {S : Pat} (hk : w.Key k)
    (fn : ∀ k', w.Key k' → k'.1 = k.1 → k' = k) (hK : (b,h,k.1,j,S) ∈ w.Kw) (hr : 2*S.length < r)
    (body : Run (w.sys (2*S.length)) (m ()) (· = w.V b h k.2 j S) w.B) :
    Run (w.sys r) (memo (fun s => s.wd.look (b,h,k.1,j,S)) (fun v s => {s with wd := s.wd.add (b,h,k.1,j,S) v}) m)
      (· = w.V b h k.2 j S) 1 := by
  refine Run.memo (Y':=w.sys (2*S.length)) (c:=w.B) (fun s v i h => ⟨i.2.1 _ _ _ _ _ _ hk h,i,(w.sys r).refl s,?_⟩) (fun _ h => h) rfl
    (fun _ => body) fun s t v i h i' f e => ⟨⟨i'.1,fun b' h' k' j' S' v' hk' q => ?_,i'.2.2⟩,
      ⟨f.1,f.2.1.add hr hr.le,f.2.2.1.mono hr.le,f.2.2.2.mono hr.le⟩,?_⟩
  · show s.tk+1+w.Q*miss w.fam s.rd+w.B*(miss w.Kw s.wd+miss w.Ka s.ra+miss w.Kt s.rt) ≤
      s.tk+w.Q*miss w.fam s.rd+w.B*(miss w.Kw s.wd+miss w.Ka s.ra+miss w.Kt s.rt)+1; omega
  · rw [show Tab.look _ (b',h',k'.1,j',S') = _ from Tab.look_add _ _ _ _] at q
    split at q
    next q' =>
      simp only [Prod.mk.injEq] at q'
      obtain ⟨rfl,rfl,q1,rfl,rfl⟩ := q'
      rw [fn k' hk' q1.symm,← e]; exact (Option.some.inj q).symm
    next => exact i'.2.1 _ _ _ _ _ _ hk' q
  · show t.tk+1+w.Q*miss w.fam t.rd+w.B*(miss w.Kw (t.wd.add _ v)+miss w.Ka t.ra+miss w.Kt t.rt)+w.B ≤
      t.tk+w.Q*miss w.fam t.rd+w.B*(miss w.Kw t.wd+miss w.Ka t.ra+miss w.Kt t.rt)+1
    have := Nat.mul_le_mul_left w.B (Nat.add_le_add_right (Nat.add_le_add_right (miss_add (v:=v) hK (f.2.1 _ le_rfl h)) (miss w.Ka t.ra)) (miss w.Kt t.rt))
    simp only [Nat.mul_add,Nat.mul_one] at this ⊢
    omega

theorem run_raM {m : Unit → PM AVal} {o : Option Bool} {h : Option Pat} {k : NKey} {j a : ℕ} {S : Pat} (hk : w.Key k)
    (fn : ∀ k', w.Key k' → k'.1 = k.1 → k' = k) (hK : (o,h,k.1,j,S,a) ∈ w.Ka) (hr : 2*S.length+1 < r)
    (body : Run (w.sys (2*S.length+1)) (m ()) (fun v => Holds v (fun d => w.VA d o h k.2 j S a) ∧ Single v) w.B) :
    Run (w.sys r) (memo (fun s => s.ra.look (o,h,k.1,j,S,a)) (fun v s => {s with ra := s.ra.add (o,h,k.1,j,S,a) v}) m)
      (fun v => Holds v (fun d => w.VA d o h k.2 j S a) ∧ Single v) 1 := by
  refine Run.memo (Y':=w.sys (2*S.length+1)) (c:=w.B) (fun s v i h => ⟨i.2.2.1 _ _ _ _ _ _ _ hk h,i,(w.sys r).refl s,?_⟩) (fun _ h => h) rfl
    (fun _ => body) fun s t v i h i' f e => ⟨⟨i'.1,i'.2.1,fun o' h' k' j' S' a' v' hk' q => ?_,i'.2.2.2⟩,
      ⟨f.1,f.2.1.mono hr.le,f.2.2.1.add hr hr.le,f.2.2.2.mono hr.le⟩,?_⟩
  · show s.tk+1+w.Q*miss w.fam s.rd+w.B*(miss w.Kw s.wd+miss w.Ka s.ra+miss w.Kt s.rt) ≤
      s.tk+w.Q*miss w.fam s.rd+w.B*(miss w.Kw s.wd+miss w.Ka s.ra+miss w.Kt s.rt)+1; omega
  · rw [show Tab.look _ (o',h',k'.1,j',S',a') = _ from Tab.look_add _ _ _ _] at q
    split at q
    next q' =>
      simp only [Prod.mk.injEq] at q'
      obtain ⟨rfl,rfl,q1,rfl,rfl,rfl⟩ := q'
      rw [fn k' hk' q1.symm,← Option.some.inj q]; exact e
    next => exact i'.2.2.1 _ _ _ _ _ _ _ hk' q
  · show t.tk+1+w.Q*miss w.fam t.rd+w.B*(miss w.Kw t.wd+miss w.Ka (t.ra.add _ v)+miss w.Kt t.rt)+w.B ≤
      t.tk+w.Q*miss w.fam t.rd+w.B*(miss w.Kw t.wd+miss w.Ka t.ra+miss w.Kt t.rt)+1
    have := Nat.mul_le_mul_left w.B (Nat.add_le_add_right (Nat.add_le_add_left (miss_add (v:=v) hK (f.2.2.1 _ le_rfl h)) (miss w.Kw t.wd)) (miss w.Kt t.rt))
    simp only [Nat.mul_add,Nat.mul_one] at this ⊢
    omega

theorem run_rtM {m : Unit → PM TVal} {h : Option Pat} {k : NKey} {j a : ℕ} {S : Pat} (hk : w.Key k)
    (fn : ∀ k', w.Key k' → k'.1 = k.1 → k' = k) (hK : (h,k.1,j,S,a) ∈ w.Kt) (hr : 2*S.length+1 < r)
    (body : Run (w.sys (2*S.length+1)) (m ()) (fun v => Holds v (fun i => w.VT i.1 i.2 h k.2 j S a) ∧ Single v) w.B) :
    Run (w.sys r) (memo (fun s => s.rt.look (h,k.1,j,S,a)) (fun v s => {s with rt := s.rt.add (h,k.1,j,S,a) v}) m)
      (fun v => Holds v (fun i => w.VT i.1 i.2 h k.2 j S a) ∧ Single v) 1 := by
  refine Run.memo (Y':=w.sys (2*S.length+1)) (c:=w.B) (fun s v i h => ⟨i.2.2.2 _ _ _ _ _ _ hk h,i,(w.sys r).refl s,?_⟩) (fun _ h => h) rfl
    (fun _ => body) fun s t v i h i' f e => ⟨⟨i'.1,i'.2.1,i'.2.2.1,fun h' k' j' S' a' v' hk' q => ?_⟩,
      ⟨f.1,f.2.1.mono hr.le,f.2.2.1.mono hr.le,f.2.2.2.add hr hr.le⟩,?_⟩
  · show s.tk+1+w.Q*miss w.fam s.rd+w.B*(miss w.Kw s.wd+miss w.Ka s.ra+miss w.Kt s.rt) ≤
      s.tk+w.Q*miss w.fam s.rd+w.B*(miss w.Kw s.wd+miss w.Ka s.ra+miss w.Kt s.rt)+1; omega
  · rw [show Tab.look _ (h',k'.1,j',S',a') = _ from Tab.look_add _ _ _ _] at q
    split at q
    next q' =>
      simp only [Prod.mk.injEq] at q'
      obtain ⟨rfl,q1,rfl,rfl,rfl⟩ := q'
      rw [fn k' hk' q1.symm,← Option.some.inj q]; exact e
    next => exact i'.2.2.2 _ _ _ _ _ _ hk' q
  · show t.tk+1+w.Q*miss w.fam t.rd+w.B*(miss w.Kw t.wd+miss w.Ka t.ra+miss w.Kt (t.rt.add _ v))+w.B ≤
      t.tk+w.Q*miss w.fam t.rd+w.B*(miss w.Kw t.wd+miss w.Ka t.ra+miss w.Kt t.rt)+1
    have := Nat.mul_le_mul_left w.B (Nat.add_le_add_left (miss_add (v:=v) hK (f.2.2.2 _ le_rfl h)) (miss w.Kw t.wd+miss w.Ka t.ra))
    simp only [Nat.mul_add,Nat.mul_one] at this ⊢
    omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

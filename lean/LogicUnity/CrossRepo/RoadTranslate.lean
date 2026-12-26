import LogicUnity.CrossRepo.RoadNamesInfo
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-!
# Translations between systems

When does a program find for each element of one system an element of another one of the same rank? General and small systems only.

* **`omega_copy`**: a computable well-order X of type ω with strictly increasing programs from X to ℕ and from ℕ to X, but no program for the positions. So upper bounds, even order-preserving ones in both directions, do not give the exact translation.
* **`sum_not_enough`**: strings over X, with ranks exactly the ordinals below ω^ω. Comparison of ranks is computable, the sum is concatenation; no program translates into the usual names for ω^ω.
* **`sum_local`**: below each ω^n there is a translation for this same system. So a translation below each element does not give one for all.
* **`translate_of_call`**: if in two systems the entries at one fixed place agree at limits of the same rank, and limits with the same entry there have the same rank, then a translation exists. No comparison is needed.
-/
namespace LogicUnity.CrossRepo.RoadTranslate
open Ordinal LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.CallsOnly
open LogicUnity.CrossRepo.RoadNamesInfo
open Nat.Partrec (Code)
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## Sums of powers of ω -/

/-- ω^a₁ + … + ω^aₙ, in the given order. -/
noncomputable def std (l : List ℕ) : O := l.foldr (fun (a : ℕ) (o : O) => ω^(a:O)+o) 0
@[simp] theorem std_nil : std [] = 0 := rfl
@[simp] theorem std_cons (a : ℕ) (l : List ℕ) : std (a::l) = ω^(a:O)+std l := rfl
theorem std_append (l m : List ℕ) : std (l++m) = std l+std m := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,add_assoc]
theorem std_lt {l : List ℕ} {n : ℕ} (h : ∀ a ∈ l, a < n) : std l < ω^(n:O) := by
  induction l with
  | nil => exact opow_pos _ omega0_pos
  | cons a l ih =>
    exact isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast h a (by simp))) (ih fun b m => h b (by simp [m]))

/-- Order of sorted strings: at the first difference. -/
def lx : List ℕ → List ℕ → Prop
  | _, [] => False
  | [], _::_ => True
  | a::s, b::t => a < b ∨ a = b ∧ lx s t
theorem lx_tri : ∀ s t, lx s t ∨ s = t ∨ lx t s
  | [], [] => .inr (.inl rfl)
  | [], _::_ => .inl trivial
  | _::_, [] => .inr (.inr trivial)
  | a::s, b::t => by
    rcases lt_trichotomy a b with h | h | h
    · exact .inl (.inl h)
    · subst h
      rcases lx_tri s t with k | k | k
      · exact .inl (.inr ⟨rfl,k⟩)
      · exact .inr (.inl (by rw [k]))
      · exact .inr (.inr (.inr ⟨rfl,k⟩))
    · exact .inr (.inr (.inl h))
theorem lx_map {g : ℕ → ℕ} (hg : StrictMono g) : ∀ s t, lx (s.map g) (t.map g) ↔ lx s t
  | [], [] => Iff.rfl
  | [], _::_ => Iff.rfl
  | _::_, [] => Iff.rfl
  | a::s, b::t => by simp only [List.map_cons,lx,hg.lt_iff_lt,hg.injective.eq_iff,lx_map hg s t]

abbrev Dec (l : List ℕ) : Prop := l.Pairwise (· ≥ ·)
theorem Dec.lt {a : ℕ} {s : List ℕ} (h : Dec (a::s)) : ∀ x ∈ a::s, x < a+1 := by
  intro x m
  rcases List.mem_cons.mp m with rfl | m
  · omega
  · have := (List.pairwise_cons.mp h).1 x m; omega

/-- A value of strings that is ruled by the first difference. -/
theorem ruled {M : Type*} [LinearOrder M] (v : List ℕ → M) (P : List ℕ → Prop) (tail : ∀ a s, P (a::s) → P s)
    (h0 : ∀ a s, P (a::s) → v [] < v (a::s)) (h1 : ∀ a b s t, P (a::s) → P (b::t) → Dec (a::s) → a < b → v (a::s) < v (b::t))
    (h2 : ∀ a s t, v (a::s) < v (a::t) ↔ v s < v t) : ∀ s t, P s → P t → Dec s → Dec t → (v s < v t ↔ lx s t)
  | [], [], _, _, _, _ => by simp [lx]
  | [], b::t, _, pt, _, _ => by simp [lx,h0 b t pt]
  | a::s, [], ps, _, _, _ => by simp [lx,(h0 a s ps).le]
  | a::s, b::t, ps, pt, ds, dt => by
    rcases lt_trichotomy a b with h | h | h
    · simp [lx,h,h1 a b s t ps pt ds h]
    · subst h
      rw [h2,ruled v P tail h0 h1 h2 s t (tail _ _ ps) (tail _ _ pt) (List.pairwise_cons.mp ds).2 (List.pairwise_cons.mp dt).2]
      simp [lx]
    · have := h1 b a t s pt ps dt h
      simp [lx,h.not_gt,h.ne',this.le]

theorem std_lx {s t : List ℕ} (ds : Dec s) (dt : Dec t) : std s < std t ↔ lx s t := by
  refine ruled std (fun _ => True) (fun _ _ _ => trivial) (fun a s _ => ?_) (fun a b s t _ _ d h => ?_) (fun a s t => ?_) s t trivial trivial ds dt
  · exact (opow_pos _ omega0_pos).trans_le le_self_add
  · have := std_lt d.lt
    refine this.trans_le (le_trans ?_ le_self_add)
    exact opow_le_opow_right omega0_pos (by exact_mod_cast h)
  · simp
theorem std_inj {s t : List ℕ} (ds : Dec s) (dt : Dec t) (h : std s = std t) : s = t := by
  rcases lx_tri s t with k | k | k
  · exact absurd h ((std_lx ds dt).mpr k).ne
  · exact k
  · exact absurd h ((std_lx dt ds).mpr k).ne'

/-- The same with a large number in place of ω. -/
def num (B : ℕ) (l : List ℕ) : ℕ := l.foldr (fun a n => B^a+n) 0
theorem num_le {B n : ℕ} (hB : 0 < B) : ∀ l : List ℕ, (∀ a ∈ l, a ≤ n) → num B l ≤ l.length*B^n
  | [], _ => by simp [num]
  | a::l, h => by
    have k := num_le hB l fun b m => h b (by simp [m])
    have j : B^a ≤ B^n := Nat.pow_le_pow_right hB (h a (by simp))
    have e : num B (a::l) = B^a+num B l := rfl
    rw [e,List.length_cons,Nat.succ_mul]; omega
theorem num_lx {B : ℕ} {s t : List ℕ} (ls : s.length < B) (lt : t.length < B) (ds : Dec s) (dt : Dec t) : num B s < num B t ↔ lx s t := by
  have hB : 0 < B := by omega
  refine ruled (num B) (fun l => l.length < B) (fun _ _ h => by simp at h; omega) (fun a s _ => ?_) (fun a b s t h _ d l => ?_) (fun a s t => ?_) s t ls lt ds dt
  · exact Nat.add_pos_left (Nat.pow_pos hB) _
  · have k := num_le (n := a) hB (a::s) fun x m => by have := d.lt x m; omega
    have j : (a::s).length*B^a < B*B^a := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hB)
    have i : B^(a+1) ≤ B^b := Nat.pow_le_pow_right hB l
    have e : num B (b::t) = B^b+num B t := rfl
    rw [pow_succ,mul_comm] at i
    omega
  · simp [num]

/-- Leave out what is swallowed by a larger power behind it. -/
def ins (a : ℕ) (l : List ℕ) : List ℕ := if l.headI ≤ a then a::l else l
def nf (l : List ℕ) : List ℕ := l.foldr ins []
@[simp] theorem nf_cons (a : ℕ) (l : List ℕ) : nf (a::l) = ins a (nf l) := rfl
theorem nf_dec : ∀ l, Dec (nf l)
  | [] => List.Pairwise.nil
  | a::l => by
    have ih := nf_dec l
    rw [nf_cons,ins]; split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun x m => ?_,ih⟩
      revert h m ih
      cases nf l with
      | nil => simp
      | cons b t => intro ih h m; have := ih.lt x m; simp at h; omega
    · exact ih
theorem nf_std : ∀ l, std (nf l) = std l
  | [] => rfl
  | a::l => by
    have ih := nf_std l
    have d := nf_dec l
    rw [nf_cons,ins,std_cons,← ih]; split_ifs with h
    · rfl
    · revert h; cases nf l with
      | nil => simp
      | cons b t =>
        intro h; simp at h
        rw [std_cons,← add_assoc]
        congr 1
        exact (add_of_omega0_opow_le ((opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast h)) le_rfl).symm
theorem nf_length : ∀ l, (nf l).length ≤ l.length
  | [] => le_rfl
  | a::l => by have := nf_length l; rw [nf_cons,ins]; split_ifs <;> simp <;> omega
theorem nf_map {g : ℕ → ℕ} (hg : StrictMono g) : ∀ l, nf (l.map g) = (nf l).map g
  | [] => rfl
  | a::l => by
    rw [List.map_cons,nf_cons,nf_cons,nf_map hg l]
    cases nf l with
    | nil => simp [ins]
    | cons b t => simp only [ins,List.map_cons,List.headI_cons,hg.le_iff_le]; split_ifs <;> simp

/-- **Order-preserving changes of the exponents keep the order of the sums.** -/
theorem std_map {g : ℕ → ℕ} (hg : StrictMono g) (l m : List ℕ) : std (l.map g) < std (m.map g) ↔ std l < std m := by
  rw [← nf_std (l.map g),← nf_std (m.map g),← nf_std l,← nf_std m,std_lx (nf_dec _) (nf_dec _),std_lx (nf_dec _) (nf_dec _),nf_map hg,nf_map hg,lx_map hg]

theorem nf_prim : Primrec nf := by
  have h : Primrec fun q : ℕ × List ℕ => ins q.1 q.2 :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.list_headI.comp .snd) .fst) (Primrec.list_cons.comp .fst .snd) .snd
  exact Primrec.list_foldr Primrec.id (Primrec.const []) (h.comp .snd).to₂
theorem num_prim : Primrec₂ num := by
  have w : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have h : Primrec fun q : (ℕ × List ℕ) × (ℕ × ℕ) => q.1.1^q.2.1+q.2.2 :=
    Primrec.nat_add.comp (w.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const 0) h.to₂
/-- Sums of powers of ω are compared by a program. -/
theorem std_dec : ComputablePred fun p : List ℕ × List ℕ => std p.1 < std p.2 := by
  let B : List ℕ × List ℕ → ℕ := fun p => p.1.length+p.2.length+1
  have hB : Primrec B := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.list_length.comp .fst) (Primrec.list_length.comp .snd)) (Primrec.const 1)
  have h : PrimrecPred fun p : List ℕ × List ℕ => num (B p) (nf p.1) < num (B p) (nf p.2) :=
    Primrec.nat_lt.comp (num_prim.comp hB (nf_prim.comp .fst)) (num_prim.comp hB (nf_prim.comp .snd))
  refine h.computablePred.of_eq fun p => ?_
  have a := nf_length p.1; have b := nf_length p.2
  rw [num_lx (by simp only [B]; omega) (by simp only [B]; omega) (nf_dec _) (nf_dec _),← std_lx (nf_dec _) (nf_dec _),nf_std,nf_std]

/-! ## A copy of ω -/

/-- Program k ends. -/
def H (k : ℕ) : Prop := ∃ m, ended k m = true
open Classical in
/-- How many of the programs before k end. -/
noncomputable def cnt (k : ℕ) : ℕ := Nat.count H k
/-- The elements: (k,0) for each k, and (k,m+1) if program k ends exactly at step m. -/
def ok (x : ℕ × ℕ) : Prop := x.2 = 0 ∨ ended x.1 (x.2-1) = true ∧ (x.2 = 1 ∨ ended x.1 (x.2-2) = false)
/-- The order: first by k. -/
def ltX (x y : ℕ × ℕ) : Prop := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2
/-- The position. -/
noncomputable def pos (x : ℕ × ℕ) : ℕ := x.1+cnt x.1+min x.2 1
/-- The upper bound. -/
def up (x : ℕ × ℕ) : ℕ := 2*x.1+min x.2 1

theorem cnt_succ (k : ℕ) : (H k → cnt (k+1) = cnt k+1) ∧ (¬ H k → cnt (k+1) = cnt k) := by
  classical
  constructor <;> intro h <;> simp [cnt,Nat.count_succ,h]
theorem cnt_mono : Monotone cnt := by classical exact Nat.count_monotone _
theorem cnt_le (k : ℕ) : cnt k ≤ k := by classical exact Nat.count_le _
theorem ok_H {x : ℕ × ℕ} (h : ok x) (k : 0 < x.2) : H x.1 := by
  rcases h with h | h
  · omega
  · exact ⟨_,h.1⟩
theorem ok_unique {k a b : ℕ} (ha : ok (k,a+1)) (hb : ok (k,b+1)) : a = b := by
  have key {a b : ℕ} (ha : ok (k,a+1)) (hb : ok (k,b+1)) : b ≤ a := by
    by_contra l
    rcases hb with hb | ⟨_,hb⟩
    · simp at hb
    rcases ha with ha | ⟨ha,_⟩
    · simp at ha
    rcases hb with hb | hb
    · simp at hb; omega
    · simp only [Nat.add_sub_cancel] at ha
      rw [ended_mono (show a ≤ b+1-2 by omega) ha] at hb; cases hb
  exact le_antisymm (key hb ha) (key ha hb)
theorem H_ok {k : ℕ} (h : H k) : ∃ m, ok (k,m+1) := by
  classical
  refine ⟨Nat.find h,.inr ⟨Nat.find_spec h,?_⟩⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with e | e
  · left; simp [e]
  · right; have := Nat.find_min h (m := Nat.find h-1) (by omega)
    simpa using this

theorem ltX_iff {x y : ℕ × ℕ} (hx : ok x) (hy : ok y) : (ltX x y ↔ pos x < pos y) ∧ (ltX x y ↔ up x < up y) := by
  obtain ⟨k,a⟩ := x; obtain ⟨l,b⟩ := y
  have st {k a l b : ℕ} (hx : ok (k,a)) (h : k < l) : pos (k,a) < pos (l,b) := by
    have m := cnt_mono (show k+1 ≤ l from h)
    have c := cnt_succ k
    simp only [pos]
    by_cases q : H k
    · have := c.1 q; omega
    · have := c.2 q
      have : a = 0 := by by_contra i; exact q (ok_H hx (Nat.pos_of_ne_zero i))
      omega
  rcases lt_trichotomy k l with h | h | h
  · have := st (b := b) hx h
    refine ⟨iff_of_true (.inl h) this,iff_of_true (.inl h) ?_⟩
    simp only [up]; omega
  · subst h
    have e : a < b ↔ min a 1 < min b 1 := by
      cases a with
      | zero => omega
      | succ a => cases b with
        | zero => omega
        | succ b => have := ok_unique hx hy; omega
    simp only [ltX,pos,up,lt_irrefl,false_or,true_and]
    omega
  · have := st (b := a) hy h
    refine ⟨iff_of_false ?_ this.not_gt,iff_of_false ?_ ?_⟩ <;> simp only [ltX,up] <;> omega

theorem pos_onto : ∀ n, ∃ x, ok x ∧ pos x = n := by
  intro n
  induction n with
  | zero => exact ⟨(0,0),.inl rfl,by have := cnt_le 0; simp [pos]; omega⟩
  | succ n ih =>
    obtain ⟨⟨k,a⟩,hx,e⟩ := ih
    have c := cnt_succ k
    simp only [pos] at e
    by_cases q : H k ∧ a = 0
    · obtain ⟨m,hm⟩ := H_ok q.1
      exact ⟨_,hm,by simp only [pos]; omega⟩
    · refine ⟨(k+1,0),.inl rfl,?_⟩
      simp only [pos]
      by_cases i : H k
      · have := c.1 i; have : a ≠ 0 := fun j => q ⟨i,j⟩; omega
      · have := c.2 i
        have : a = 0 := by by_contra j; exact i (ok_H hx (Nat.pos_of_ne_zero j))
        omega
theorem pos_inj {x y : ℕ × ℕ} (hx : ok x) (hy : ok y) (e : pos x = pos y) : x = y := by
  have a := (ltX_iff hx hy).1; have b := (ltX_iff hy hx).1
  rw [e] at a; rw [e] at b
  simp only [ltX,lt_irrefl,iff_false] at a b
  exact Prod.ext (by omega) (by omega)

theorem ended_prim : Primrec fun p : ℕ × ℕ => ended p.1 p.2 := by
  have h : Primrec fun p : ℕ × ℕ => Code.evaln p.2 (Denumerable.ofNat Code p.1) 0 :=
    Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.snd ((Primrec.ofNat Code).comp Primrec.fst)) (Primrec.const 0))
  exact (Primrec.option_isSome.comp h).of_eq fun p => by unfold ended; rfl
theorem ok_dec : PrimrecPred ok := by
  have c (i : ℕ) : Primrec fun x : ℕ × ℕ => ended x.1 (x.2-i) := ended_prim.comp (Primrec.fst.pair (Primrec.nat_sub.comp .snd (.const i)))
  have z (i : ℕ) : PrimrecPred fun x : ℕ × ℕ => x.2 = i := Primrec.eq.comp Primrec.snd (Primrec.const i)
  exact (z 0).or ((Primrec.eq.comp (c 1) (.const true)).and ((z 1).or (Primrec.eq.comp (c 2) (.const false))))
theorem ltX_dec : PrimrecPred fun p : (ℕ × ℕ) × (ℕ × ℕ) => ltX p.1 p.2 :=
  (Primrec.nat_lt.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).or
    ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).and (Primrec.nat_lt.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd)))
theorem up_prim : Primrec up :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .fst) (Primrec.nat_min.comp .snd (.const 1))
theorem pos_le (x : ℕ × ℕ) : pos x ≤ up x := by have := cnt_le x.1; simp only [pos,up]; omega

theorem no_pos : ¬ ∃ f : ℕ × ℕ → ℕ, Computable f ∧ ∀ x, ok x → f x = pos x := by
  rintro ⟨f,cf,h⟩
  have e (k : ℕ) : H k ↔ f (k,0)+1 < f (k+1,0) := by
    rw [h _ (.inl rfl),h _ (.inl rfl)]
    have c := cnt_succ k
    simp only [pos]
    by_cases q : H k
    · have := c.1 q; simp only [q,true_iff]; omega
    · have := c.2 q; simp only [q,false_iff]; omega
  have d : Computable fun k : ℕ => decide (f (k,0)+1 < f (k+1,0)) := by
    have a : Computable fun k : ℕ => f (k,0) := cf.comp (Computable.id.pair (.const 0))
    have b : Computable fun k : ℕ => f (k+1,0) := cf.comp (Computable.succ.pair (.const 0))
    exact (Primrec.nat_lt.decide.to_comp).comp (Primrec.succ.to_comp.comp a) b
  refine ComputablePred.halting_problem 0 ?_
  refine ComputablePred.computable_iff.mpr ⟨fun c : Code => decide (f (Encodable.encode c,0)+1 < f (Encodable.encode c+1,0)),d.comp Computable.encode,?_⟩
  funext c
  rw [decide_eq_true_eq,← e,H,ended_iff,Denumerable.ofNat_encode]

/-- **Order-preserving programs in both directions do not give the exact translation.** -/
theorem omega_copy :
    (ComputablePred ok ∧ ComputablePred fun p : (ℕ × ℕ) × (ℕ × ℕ) => ltX p.1 p.2) ∧
    (∀ x y, ok x → ok y → (ltX x y ↔ pos x < pos y)) ∧ (∀ n, ∃! x, ok x ∧ pos x = n) ∧
    (Computable up ∧ (∀ x y, ok x → ok y → ltX x y → up x < up y) ∧ ∀ x, pos x ≤ up x) ∧
    (∃ d : ℕ → ℕ × ℕ, Computable d ∧ (∀ n, ok (d n) ∧ n ≤ pos (d n)) ∧ ∀ m n, m < n → ltX (d m) (d n)) ∧
    ¬ ∃ f : ℕ × ℕ → ℕ, Computable f ∧ ∀ x, ok x → f x = pos x := by
  refine ⟨⟨ok_dec.computablePred,ltX_dec.computablePred⟩,fun x y hx hy => (ltX_iff hx hy).1,fun n => ?_,⟨up_prim.to_comp,fun x y hx hy h => (ltX_iff hx hy).2.mp h,pos_le⟩,?_,no_pos⟩
  · obtain ⟨x,h,e⟩ := pos_onto n
    exact ⟨x,⟨h,e⟩,fun y hy => pos_inj hy.1 h (hy.2.trans e.symm)⟩
  · exact ⟨fun n => (n,0),Computable.id.pair (.const 0),fun n => ⟨.inl rfl,by simp only [pos]; omega⟩,fun m n h => .inl h⟩

/-! ## Strings over the copy -/

/-- The rank of a string. -/
noncomputable def val (l : List (ℕ × ℕ)) : O := std (l.map pos)
def okL (l : List (ℕ × ℕ)) : Prop := ∀ x ∈ l, ok x

theorem val_append (l m : List (ℕ × ℕ)) : val (l++m) = val l+val m := by simp [val,std_append]
theorem val_lt {l m : List (ℕ × ℕ)} (hl : okL l) (hm : okL m) : val l < val m ↔ std (l.map up) < std (m.map up) := by
  choose c hc using pos_onto
  have mono : StrictMono fun n => up (c n) := fun a b h => (ltX_iff (hc a).1 (hc b).1).2.mp ((ltX_iff (hc a).1 (hc b).1).1.mpr (by rwa [(hc a).2,(hc b).2]))
  have e {l : List (ℕ × ℕ)} (h : okL l) : l.map up = (l.map pos).map fun n => up (c n) := by
    rw [List.map_map]
    refine List.map_congr_left fun x m => ?_
    simp only [Function.comp]
    rw [pos_inj (hc (pos x)).1 (h x m) (hc _).2]
  rw [e hl,e hm,std_map mono]; rfl
theorem okL_dec : PrimrecPred okL := ok_dec.forall_mem_list

theorem val_range (r : O) : (∃ l, okL l ∧ val l = r) ↔ r < ω^(ω:O) := by
  constructor
  · rintro ⟨l,_,rfl⟩
    obtain ⟨n,h⟩ : ∃ n, ∀ a ∈ l.map pos, a < n := ⟨(l.map pos).sum+1,fun a m => Nat.lt_succ_of_le (List.single_le_sum (by simp) a m)⟩
    exact (std_lt h).trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 n))
  · intro h
    have key : ∀ n : ℕ, ∀ r : O, r < ω^(n:O) → ∃ l, okL l ∧ val l = r := by
      intro n
      induction n with
      | zero => intro r h; exact ⟨[],by simp [okL],by simp at h; simp [val,h]⟩
      | succ n ih =>
        intro r h
        have p : ω^(n:O) ≠ 0 := (opow_pos _ omega0_pos).ne'
        obtain ⟨x,hx,ex⟩ := pos_onto n
        have q : r/ω^(n:O) < ω := by
          rw [← lt_mul_iff_div_lt p,← opow_succ]; simpa using h
        obtain ⟨k,hk⟩ := lt_omega0.mp q
        obtain ⟨l,hl,el⟩ := ih (r%ω^(n:O)) (mod_lt _ p)
        refine ⟨List.replicate k x++l,?_,?_⟩
        · intro y m
          rcases List.mem_append.mp m with m | m
          · rw [List.eq_of_mem_replicate m]; exact hx
          · exact hl y m
        · have rep : ∀ k : ℕ, val (List.replicate k x) = ω^(n:O)*k := by
            intro k
            induction k with
            | zero => simp [val]
            | succ k ih => rw [List.replicate_succ',val_append,ih]; simp [val,ex,mul_add]
          rw [val_append,rep,el,← hk]; exact div_add_mod r _
    obtain ⟨c,hc,h⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp h
    obtain ⟨n,rfl⟩ := lt_omega0.mp hc
    exact key n r h

/-- **Order and sum do not suffice at ω^ω.** -/
theorem sum_not_enough :
    (ComputablePred okL ∧ ∃ c : List (ℕ × ℕ) × List (ℕ × ℕ) → Bool, Computable c ∧ ∀ l m, okL l → okL m → (val l < val m ↔ c (l,m) = true)) ∧
    (∀ l m, val (l++m) = val l+val m) ∧ (∀ r, (∃ l, okL l ∧ val l = r) ↔ r < ω^(ω:O)) ∧
    ¬ ∃ f : List (ℕ × ℕ) → List ℕ, Computable f ∧ ∀ l, okL l → std (f l) = val l := by
  have m : Primrec fun l : List (ℕ × ℕ) => l.map up := Primrec.list_map .id (up_prim.comp .snd).to₂
  obtain ⟨c,cc,k⟩ := ComputablePred.computable_iff.mp std_dec
  refine ⟨⟨okL_dec.computablePred,fun p => c (p.1.map up,p.2.map up),cc.comp ((m.comp .fst).pair (m.comp .snd)).to_comp,fun l m hl hm => ?_⟩,val_append,val_range,?_⟩
  · rw [val_lt hl hm]; exact iff_of_eq (congrFun k (l.map up,m.map up))
  · rintro ⟨f,cf,h⟩
    refine no_pos ⟨fun x => (nf (f [x])).headI,(Primrec.list_headI.comp nf_prim).to_comp.comp (cf.comp (Primrec.list_cons.comp .id (.const [])).to_comp),fun x hx => ?_⟩
    have e : nf (f [x]) = [pos x] := std_inj (nf_dec _) (by simp) (by rw [nf_std,h [x] (by simpa [okL] using hx)]; rfl)
    simp [e]

/-- **A translation below each ω^n**, for the same system. -/
theorem sum_local (n : ℕ) : ∃ f : List (ℕ × ℕ) → List ℕ, Computable f ∧ ∀ l, okL l → val l < ω^(n:O) → std (f l) = val l := by
  let T : List ℕ := (List.range n).map cnt
  let g : ℕ × ℕ → ℕ := fun x => x.1+T.getD x.1 0+min x.2 1
  have cg : Primrec g := Primrec.nat_add.comp (Primrec.nat_add.comp .fst ((Primrec.list_getD 0).comp (.const T) .fst)) (Primrec.nat_min.comp .snd (.const 1))
  refine ⟨fun l => l.map g,(Primrec.list_map .id (cg.comp .snd).to₂).to_comp,fun l _ h => ?_⟩
  have small : ∀ l : List ℕ, std l < ω^(n:O) → ∀ a ∈ l, a < n := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h b m
      rcases List.mem_cons.mp m with rfl | m
      · have := (opow_lt_opow_iff_right one_lt_omega0).mp (lt_of_le_of_lt le_self_add h); exact_mod_cast this
      · exact ih (lt_of_le_of_lt le_add_self h) b m
  have e : l.map g = l.map pos := List.map_congr_left fun x m => by
    have := small _ h (pos x) (List.mem_map_of_mem m)
    have k : x.1 < n := by simp only [pos] at this; omega
    simp [g,T,pos,List.getD,k]
  simp only [e]; rfl

/-! ## A common call -/

/-- **One common call suffices.** T has one element for each rank; at limits of equal rank the entries at place p have equal ranks, and this entry determines the rank of the limit. Then a program finds for each element of S the element of T of the same rank. -/
theorem translate_of_call {α β : Type} [Primcodable α] [Primcodable β] {S : Calls α} {T : Calls β} {B : O} (p : ℕ)
    (one : ∀ y z a, T.Rank y a → T.Rank z a → y = z) {o : β} (ho : T.Rank o 0) {s : β → β} (cs : Computable s) (hs : ∀ y a, T.Rank y a → T.Rank (s y) (a+1))
    (all : ∀ x r, S.kind x = .limit → S.Rank x r → r < B → ∃ y, T.kind y = .limit ∧ T.Rank y r)
    (com : ∀ x y r a b, S.kind x = .limit → T.kind y = .limit → S.Rank x r → r < B → T.Rank y r → S.Rank (S.next x p) a → T.Rank (T.next y p) b → a = b)
    (det : ∀ y z a, T.kind y = .limit → T.kind z = .limit → T.Rank (T.next y p) a → T.Rank (T.next z p) a → y = z) :
    ∃ f : α →. β, Partrec f ∧ ∀ x r, S.Rank x r → r < B → ∃ y ∈ f x, T.Rank y r := by
  have c : ComputablePred fun q : β × β => T.kind q.2 = .limit ∧ Encodable.encode (T.next q.2 p) = Encodable.encode q.1 := by
    have a : Computable fun q : β × β => decide (T.kind q.2 = .limit) :=
      (Primrec.eq.comp Primrec.id (Primrec.const Case.limit)).decide.to_comp.comp (T.kind_comp.comp .snd)
    have b : Computable fun q : β × β => decide (Encodable.encode (T.next q.2 p) = Encodable.encode q.1) :=
      Primrec.eq.decide.to_comp.comp (Computable.encode.comp (T.next_comp.comp .snd (.const p))) (Computable.encode.comp .fst)
    exact ComputablePred.computable_iff.mpr ⟨_,Primrec.and.to_comp.comp a b,by funext q; simp⟩
  obtain ⟨g,cg,h⟩ := search c.to_re
  obtain ⟨f,cf,k⟩ := names_of_step (S := S) (K := fun _ => True) (N := T.Rank) (B := B) (fun _ _ _ _ => trivial) (at' := fun _ => p) (.const p) (F := fun q => g q.2) (cg.comp .snd) ho cs hs (by
    intro x r a y _ l hr hB ha hy
    obtain ⟨z,lz,hz⟩ := all x r l hr hB
    have hb : ∃ b, T.Rank (T.next z p) b := by
      cases hz with
      | lim f _ h => exact ⟨_,h p⟩
      | zero c => rw [lz] at c; cases c
      | del c _ => rw [lz] at c; cases c
      | succ c _ => rw [lz] at c; cases c
      | trans c _ => rw [lz] at c; cases c
    obtain ⟨b,hb⟩ := hb
    obtain rfl := com x z r a b l lz hr hB hz ha hb
    have e : T.next z p = y := one _ _ _ hb hy
    obtain ⟨w,m⟩ := Part.dom_iff_mem.mp ((h y).2 ⟨z,lz,by rw [e]⟩)
    obtain ⟨lw,ew⟩ := (h y).1 w m
    have : w = z := det w z a lw lz (by rw [Encodable.encode_injective ew]; exact hy) hb
    exact ⟨w,m,this ▸ hz⟩)
  exact ⟨f,cf,fun x r => k x r trivial⟩

end LogicUnity.CrossRepo.RoadTranslate

#print axioms LogicUnity.CrossRepo.RoadTranslate.omega_copy
#print axioms LogicUnity.CrossRepo.RoadTranslate.sum_not_enough
#print axioms LogicUnity.CrossRepo.RoadTranslate.sum_local
#print axioms LogicUnity.CrossRepo.RoadTranslate.translate_of_call

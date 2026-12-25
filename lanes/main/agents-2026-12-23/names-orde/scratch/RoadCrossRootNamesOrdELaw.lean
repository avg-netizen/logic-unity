import LogicUnity.CrossRepo.RoadCrossRootOutsideFour
/-!
# CROSS-ROOT: closed forms for the closing rows after words of steps

A word of steps has an effect `F` on ranks. Here `F` is a list of simple steps (`OS`): `x^x`, `x·y`, `x^y`, `max x y`, and `jmp k n`: from x to `ε_(ix x + am k n)`, where `ix x` is the least c with `x < ε_c`, and `am k n` is `ω^(ω·k+n)`, but 0 for k = n = 0.

* **`cap_law`**: the closing row after a word, `sup_n F^n(x)`, is again such a list (`capV`). There are three cases:
  no power and no self-power: `max(x,D)·Y^ω`; powers but no self-power: `max(x,D)^(Z^ω)`; a self-power or an earlier jump: `ε_(ix(max(x,D)) + am k n)`.
  `D` is the largest rank used in the word, `Y` the product of the factors, `Z` the product of the exponents, and k, n depend on the shape of the word only.
* **`lap_law`**: the same for the second closing (`lapV`), with `ω^ω` in place of `ω`.

Pure ordinal arithmetic; no names and no hypothesis.
-/
set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.NOrdE
open Ordinal
open LogicUnity.CrossRepo.BOPath.Above.Product (endHeight end_spec bigger diagonal_end epsilon_jump)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OutsideFour (lim Lim sp eps_mono eps_mul_lt eps_opow_lt lt_eps lim_self)
open scoped Ordinal
set_option autoImplicit false
private abbrev O := Ordinal.{0}
variable {x y z a b c d B D W : O} {k n m : ℕ} {F G : O → O}

/-! ## The index -/

/-- The least c with `x < ε_c`. -/
noncomputable def ix (x : O) : O := sInf {c | x < ε_ c}
theorem lt_iff : x < ε_ c ↔ ix x ≤ c := by
  have h : x < ε_ (ix x) := csInf_mem (s:={c | x < ε_ c}) ⟨_,lt_eps x⟩
  exact ⟨fun h => csInf_le' h,fun l => h.trans_le (eps_mono.monotone l)⟩
theorem ix_lt (x : O) : x < ε_ (ix x) := lt_iff.mpr le_rfl
theorem ix_mono (h : x ≤ y) : ix x ≤ ix y := lt_iff.mp (h.trans_lt (ix_lt y))
theorem ix_eps (a : O) : ix (ε_ a) = a+1 := by
  refine le_antisymm (lt_iff.mp (eps_mono (lt_add_one a))) ?_
  exact Order.add_one_le_iff.mpr (eps_mono.lt_iff_lt.mp (ix_lt _))
theorem lim_sp (h : ω ≤ x) : lim sp x = ε_ (ix x) := by
  rw [lim_self h]
  refine le_antisymm ?_ ?_
  · rw [end_spec h]
    refine nfp_le_fp (isNormal_opow one_lt_omega0).monotone (Order.succ_le_iff.mpr (ix_lt x)) (omega0_opow_epsilon _).le
  · have fx : (ω:O)^endHeight x = endHeight x := by rw [end_spec h]; exact nfp_fp (isNormal_opow one_lt_omega0) _
    have l : x < endHeight x := by rw [end_spec h]; exact (Order.lt_succ x).trans_le (le_nfp _ _)
    obtain ⟨e,he⟩ := Compose.eps_index fx
    rw [he] at l ⊢
    exact eps_mono.monotone (lt_iff.mp l)

/-- The amount of a jump. -/
noncomputable def am (k n : ℕ) : O := if k = 0 ∧ n = 0 then 0 else ω^(ω*(k:O)+(n:O))
theorem am_le (k n : ℕ) : am k n ≤ ω^(ω*(k:O)+(n:O)) := by unfold am; split; exacts [zero_le,le_rfl]
theorem le_am (k n : ℕ) : (ω:O)^(ω*(k:O)+(n:O)) ≤ am k n+1 := by
  unfold am
  split
  next h => simp [h.1,h.2]
  next => exact le_self_add
theorem am_succ (k n : ℕ) : am k (n+1) = ω^(ω*(k:O)+(n:O)+1) := by
  rw [am,if_neg (by omega),Nat.cast_succ,add_assoc]
theorem am_next (k : ℕ) : am (k+1) 0 = ω^(ω*(k:O))*ω^(ω:O) := by
  rw [am,if_neg (by omega),Nat.cast_zero,add_zero,Nat.cast_succ,mul_add_one,opow_add]
theorem am_zero : am 0 0 = 0 := by simp [am]

/-! ## Steps -/

/-- A simple step. -/
inductive OS | self | mul (y : O) | pow (y : O) | mx (y : O) | jmp (k n : ℕ)
noncomputable def OS.f : OS → O → O
  | .self, x => x^x
  | .mul y, x => x*y
  | .pow y, x => x^y
  | .mx y, x => max x y
  | .jmp k n, x => ε_ (ix x+am k n)
def OS.Ok : OS → Prop
  | .self => True
  | .mul y => 1 ≤ y
  | .pow y => 1 < y
  | .mx y => 1 ≤ y
  | .jmp _ _ => True
noncomputable def cm : OS → O | .mul y => y | _ => 1
noncomputable def cp : OS → O | .pow y => y | _ => 1
noncomputable def cx : OS → O | .mx y => y | _ => 1
def isE : OS → Bool | .self => true | .jmp _ _ => true | _ => false
def isP : OS → Bool | .pow _ => true | _ => false
def dg : OS → Option (ℕ × ℕ) | .jmp k n => some (k,n) | _ => none
/-- The effect of a list of steps. -/
noncomputable def run (v : List OS) (x : O) : O := v.foldl (fun x s => s.f x) x

noncomputable def big (l : List O) : O := l.foldr max 1
theorem one_big (l : List O) : 1 ≤ big l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact ih.trans (le_max_right _ _)
theorem le_big {l : List O} (h : a ∈ l) : a ≤ big l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)
theorem big_le {l : List O} (o : 1 ≤ B) (h : ∀ a ∈ l, a ≤ B) : big l ≤ B := by
  induction l with
  | nil => exact o
  | cons b l ih => exact max_le (h b List.mem_cons_self) (ih fun a m => h a (List.mem_cons_of_mem _ m))

/-- The higher of two shapes. -/
def lm : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none, b => b
  | some p, none => some p
  | some p, some q => if p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) then some q else some p
def top (l : List (Option (ℕ × ℕ))) : Option (ℕ × ℕ) := l.foldr lm none
noncomputable def ex (p : ℕ × ℕ) : O := ω*(p.1:O)+(p.2:O)
theorem ex_mono {p q : ℕ × ℕ} (h : p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)) : ex p ≤ ex q := by
  unfold ex
  rcases h with h|⟨h,l⟩
  · calc ω*(p.1:O)+(p.2:O) ≤ ω*(p.1:O)+ω := add_le_add_right (natCast_lt_omega0 _).le _
      _ = ω*((p.1+1:ℕ):O) := by rw [Nat.cast_succ,mul_add_one]
      _ ≤ ω*(q.1:O) := mul_le_mul_right (by exact_mod_cast h) _
      _ ≤ _ := le_self_add
  · rw [h]; exact add_le_add_right (by exact_mod_cast l) _
theorem top_none {l : List (Option (ℕ × ℕ))} (h : top l = none) : ∀ o ∈ l, o = none := by
  induction l with
  | nil => exact fun _ h => by cases h
  | cons a l ih =>
    change lm a (top l) = none at h
    cases a with
    | none => exact fun o m => (List.mem_cons.mp m).elim id (ih h o)
    | some p =>
      cases e : top l with
      | none => rw [e] at h; cases h
      | some q =>
        rw [e] at h
        change (if _ then some q else some p) = none at h
        split at h <;> cases h
theorem top_some {l : List (Option (ℕ × ℕ))} {p : ℕ × ℕ} (h : top l = some p) : some p ∈ l ∧ ∀ q, some q ∈ l → ex q ≤ ex p := by
  induction l generalizing p with
  | nil => cases h
  | cons a l ih =>
    change lm a (top l) = some p at h
    cases a with
    | none =>
      obtain ⟨i,j⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ i,fun q m => (List.mem_cons.mp m).elim (fun h => by cases h) (j q)⟩
    | some r =>
      cases e : top l with
      | none =>
        rw [e] at h; cases h
        exact ⟨List.mem_cons_self,fun q m => (List.mem_cons.mp m).elim (fun h => by cases h; exact le_rfl) fun m => by cases top_none e _ m⟩
      | some s =>
        obtain ⟨i,j⟩ := ih e
        rw [e] at h
        change (if r.1 < s.1 ∨ (r.1 = s.1 ∧ r.2 ≤ s.2) then some s else some r) = some p at h
        split at h
        next c =>
          cases h
          exact ⟨List.mem_cons_of_mem _ i,fun q m => (List.mem_cons.mp m).elim (fun h => by cases h; exact ex_mono c) (j q)⟩
        next c =>
          cases h
          refine ⟨List.mem_cons_self,fun q m => (List.mem_cons.mp m).elim (fun h => by cases h; exact le_rfl) fun m => (j q m).trans (ex_mono ?_)⟩
          omega

/-- Summaries of a word. -/
noncomputable def Dm (v : List OS) : O := big (v.map cm)
noncomputable def Dp (v : List OS) : O := big (v.map cp)
noncomputable def Dx (v : List OS) : O := big (v.map cx)
noncomputable def Ym (v : List OS) : O := (v.map cm).prod
noncomputable def Zp (v : List OS) : O := (v.map cp).prod
def deg (v : List OS) : Option (ℕ × ℕ) := top (v.map dg)
def nx : Option (ℕ × ℕ) → ℕ × ℕ | none => (0,0) | some p => (p.1,p.2+1)
def lx : Option (ℕ × ℕ) → ℕ × ℕ | none => (1,0) | some p => (p.1+1,0)

/-- The word after the operation with exponent `w` (ω for one closing, ω^ω for two) and shape `q`. -/
noncomputable def clV (w : O) (q : Option (ℕ × ℕ) → ℕ × ℕ) (v : List OS) : List OS :=
  if v.any isE = true then [.mx (Dx v),.mx (Dm v),.mx (Dp v),.jmp (q (deg v)).1 (q (deg v)).2]
  else if v.any isP = true then [.mx (Dx v),.mx (Dm v),.pow ((Zp v)^w)] else [.mx (Dx v),.mul ((Ym v)^w)]
noncomputable def capV : List OS → List OS := clV ω nx
noncomputable def lapV : List OS → List OS := clV (ω^(ω:O)) lx

def OkL (v : List OS) : Prop := ∀ s ∈ v, s.Ok

/-! ## Growth -/

theorem OS.grow {s : OS} (ok : s.Ok) (h : ω ≤ x) : x ≤ s.f x := by
  have x1 : 1 < x := one_lt_omega0.trans_le h
  cases s with
  | self => exact (bigger x1).le
  | mul y => exact le_mul_left x (zero_lt_one.trans_le ok)
  | pow y => exact left_le_opow x (zero_lt_one.trans ok)
  | mx y => exact le_max_left _ _
  | jmp k n => exact (ix_lt x).le.trans (eps_mono.monotone le_self_add)
theorem OkL.tail {s : OS} {v : List OS} (h : OkL (s::v)) : OkL v := fun t m => h t (List.mem_cons_of_mem _ m)
theorem grow : ∀ {v : List OS} {x : O}, OkL v → ω ≤ x → x ≤ run v x
  | [], _, _, _ => le_rfl
  | s::v, x, ok, h => by
    have g := OS.grow (s:=s) (ok s List.mem_cons_self) h
    exact g.trans (grow (v:=v) ok.tail (h.trans g))
theorem through {v : List OS} (ok : OkL v) {s : OS} (m : s ∈ v) (h : ω ≤ x) (H : ∀ z, x ≤ z → B ≤ s.f z) : B ≤ run v x := by
  induction v generalizing x with
  | nil => cases m
  | cons t v ih =>
    have g := OS.grow (ok t List.mem_cons_self) h
    rcases List.mem_cons.mp m with rfl|m
    · exact (H x le_rfl).trans (grow ok.tail (h.trans g))
    · exact ih ok.tail m (h.trans g) fun z l => H z (g.trans l)

theorem ge_big {v : List OS} (ok : OkL v) (h : ω ≤ x) (co : OS → O) (H : ∀ s z, s.Ok → ω ≤ z → co s ≤ s.f z) : big (v.map co) ≤ run v x := by
  refine big_le ((one_lt_omega0.le.trans h).trans (grow ok h)) fun a m => ?_
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
  exact through ok ms h fun z l => H s z (ok s ms) (h.trans l)
theorem one_le_f {s : OS} (ok : s.Ok) (h : ω ≤ z) : 1 ≤ s.f z := (one_lt_omega0.le.trans h).trans (OS.grow ok h)
theorem ge_Dm {v : List OS} (ok : OkL v) (h : ω ≤ x) : Dm v ≤ run v x := ge_big ok h cm fun s z o l => by
  cases s with
  | mul y => exact le_mul_right y (omega0_pos.trans_le l)
  | _ => exact one_le_f o l
theorem ge_Dp {v : List OS} (ok : OkL v) (h : ω ≤ x) : Dp v ≤ run v x := ge_big ok h cp fun s z o l => by
  cases s with
  | pow y => exact right_le_opow y (one_lt_omega0.trans_le l)
  | _ => exact one_le_f o l
theorem ge_Dx {v : List OS} (ok : OkL v) (h : ω ≤ x) : Dx v ≤ run v x := ge_big ok h cx fun s z o l => by
  cases s with
  | mx y => exact le_max_right _ _
  | _ => exact one_le_f o l

/-! ## Iterates -/

theorem le_iter (n : ℕ) : F^[n] x ≤ lim F x := Ordinal.le_iSup (fun n : ℕ => F^[n] x) n
theorem lim_shift (F : O → O) (x : O) : lim F (F x) ≤ lim F x := Ordinal.iSup_le fun n => by
  rw [← Function.iterate_succ_apply]; exact le_iter (n+1)
theorem iter_in {I : O → Prop} (h : ∀ z, I z → I (F z)) (i : I x) : ∀ n, I (F^[n] x)
  | 0 => i
  | n+1 => by rw [Function.iterate_succ_apply']; exact h _ (iter_in h i n)
theorem lim_le {I : O → Prop} (h : ∀ z, I z → I (F z)) (i : I x) (u : ∀ z, I z → z ≤ B) : lim F x ≤ B := Ordinal.iSup_le fun n => u _ (iter_in h i n)
theorem run_in {I : O → Prop} : ∀ {v : List OS}, (∀ s ∈ v, ∀ z, I z → I (s.f z)) → ∀ z, I z → I (run v z)
  | [], _, _, i => i
  | s::v, h, z, i => run_in (v:=v) (fun t m => h t (List.mem_cons_of_mem _ m)) _ (h s List.mem_cons_self z i)
theorem lim_congr (e : ∀ z, ω ≤ z → F z = G z) (g : ∀ z, ω ≤ z → ω ≤ G z) (h : ω ≤ x) : lim F x = lim G x := by
  refine iSup_congr fun n => ?_
  have : F^[n] x = G^[n] x ∧ ω ≤ G^[n] x := by
    induction n with
    | zero => exact ⟨rfl,h⟩
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih.1]; exact ⟨e _ ih.2,g _ ih.2⟩
  exact this.1

/-- A normal function at a limit. -/
theorem normal_le {N : O → O} (h : Order.IsNormal N) (l : Order.IsSuccLimit c) (H : ∀ a < c, ∃ b, a ≤ b ∧ N b ≤ B) : N c ≤ B :=
  (h.le_iff_forall_le l).mpr fun a la => let ⟨_,l,k⟩ := H a la; (h.strictMono.monotone l).trans k
theorem lt_pow_omega (h : a < c^(ω:O)) (c0 : c ≠ 0) : ∃ n : ℕ, a < c^(n:O) := by
  obtain ⟨b,l,h⟩ := (lt_opow_of_isSuccLimit c0 isSuccLimit_omega0).mp h
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  exact ⟨n,h⟩

/-! ## Case 1: products -/

theorem prod_one {l : List O} (h : ∀ a ∈ l, 1 ≤ a) : 1 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact one_le_mul (h a List.mem_cons_self) (ih fun b m => h b (List.mem_cons_of_mem _ m))
theorem le_prod {l : List O} (h : ∀ a ∈ l, 1 ≤ a) (m : a ∈ l) : a ≤ l.prod := by
  induction l with
  | nil => cases m
  | cons b l ih =>
    rw [List.prod_cons]
    have hl : ∀ a ∈ l, (1:O) ≤ a := fun b m => h b (List.mem_cons_of_mem _ m)
    rcases List.mem_cons.mp m with rfl|m
    · exact le_mul_left a (zero_lt_one.trans_le (prod_one hl))
    · exact (ih hl m).trans (le_mul_right _ (zero_lt_one.trans_le (h b List.mem_cons_self)))
theorem cm_one {v : List OS} (ok : OkL v) : ∀ a ∈ v.map cm, 1 ≤ a := fun a m => by
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
  have := ok s ms
  cases s <;> first | exact this | exact le_rfl
theorem cp_one {v : List OS} (ok : OkL v) : ∀ a ∈ v.map cp, 1 ≤ a := fun a m => by
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
  have := ok s ms
  cases s with
  | pow y => exact le_of_lt (show (1:O) < y from this)
  | _ => exact le_rfl
theorem mul_low : ∀ {v : List OS} {x : O}, OkL v → ω ≤ x → x*Ym v ≤ run v x
  | [], x, _, _ => by simp [Ym,run]
  | s::v, x, ok, h => by
    have g := OS.grow (s:=s) (ok s List.mem_cons_self) h
    refine le_trans ?_ (mul_low (v:=v) ok.tail (h.trans g))
    rw [show Ym (s::v) = cm s*Ym v from List.prod_cons,← mul_assoc]
    refine mul_le_mul_left ?_ _
    cases s with
    | mul y => exact le_rfl
    | _ => exact (mul_one x).le.trans g

theorem omega_run {v : List OS} (ok : OkL v) (h : ω ≤ x) : ω ≤ run v x := h.trans (grow ok h)
theorem iter_mul {v : List OS} (ok : OkL v) (h : ω ≤ x) (n : ℕ) : ω ≤ (run v)^[n] x ∧ x*(Ym v)^(n:O) ≤ (run v)^[n] x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨omega_run ok ih.1,le_trans ?_ (mul_low ok ih.1)⟩
    rw [Nat.cast_succ,opow_add,opow_one,← mul_assoc]
    exact mul_le_mul_left ih.2 _

theorem cap_mul {v : List OS} (ok : OkL v) (e : v.any isE = false) (p : v.any isP = false) (h : ω ≤ x) :
    lim (run v) x = max x (Dx v)*(Ym v)^(ω:O) := by
  have Y1 : 1 ≤ Ym v := prod_one (cm_one ok)
  have Y0 : Ym v ≠ 0 := (zero_lt_one.trans_le Y1).ne'
  refine le_antisymm (lim_le (I:=fun z => ∃ n : ℕ, z ≤ max x (Dx v)*(Ym v)^(n:O)) (run_in ?_) ⟨0,by simp⟩ ?_) ?_
  · rintro s m z ⟨n,l⟩
    cases s with
    | self => simp only [List.any_eq_false] at e; exact absurd rfl (e _ m)
    | jmp _ _ => simp only [List.any_eq_false] at e; exact absurd rfl (e _ m)
    | pow y => simp only [List.any_eq_false] at p; exact absurd rfl (p _ m)
    | mul y =>
      refine ⟨n+1,?_⟩
      rw [Nat.cast_succ,opow_add,opow_one,← mul_assoc]
      exact mul_le_mul' l (le_prod (cm_one ok) (List.mem_map.mpr ⟨_,m,rfl⟩))
    | mx y =>
      refine ⟨n,max_le l ?_⟩
      refine le_trans ?_ (le_mul_left _ (opow_pos _ (zero_lt_one.trans_le Y1)))
      exact (le_big (List.mem_map.mpr ⟨_,m,rfl⟩)).trans (le_max_right _ _)
  · rintro z ⟨n,l⟩
    exact l.trans (mul_le_mul_right (opow_le_opow_right (zero_lt_one.trans_le Y1) (natCast_lt_omega0 n).le) _)
  · have o := omega_run ok h
    refine le_trans ?_ (lim_shift _ _)
    refine (mul_le_mul_left (max_le (grow ok h) (ge_Dx ok h)) _).trans ?_
    have pos : 0 < run v x := omega0_pos.trans_le o
    rcases Y1.eq_or_lt with q|q
    · rw [← q,one_opow,mul_one]; exact le_iter 0
    · refine normal_le (N:=fun t => run v x*(Ym v)^t) ((isNormal_mul_right pos).comp (isNormal_opow q)) isSuccLimit_omega0 fun a la => ?_
      obtain ⟨n,rfl⟩ := lt_omega0.mp la
      exact ⟨_,le_rfl,(iter_mul ok o n).2.trans (le_iter n)⟩

/-! ## Case 2: powers -/

theorem pow_low : ∀ {v : List OS} {x : O}, OkL v → ω ≤ x → x^Zp v ≤ run v x
  | [], x, _, _ => by simp [Zp,run]
  | s::v, x, ok, h => by
    have g := OS.grow (s:=s) (ok s List.mem_cons_self) h
    refine le_trans ?_ (pow_low (v:=v) ok.tail (h.trans g))
    rw [show Zp (s::v) = cp s*Zp v from List.prod_cons,opow_mul]
    refine opow_le_opow_left _ ?_
    cases s with
    | pow y => exact le_rfl
    | _ => exact (opow_one x).le.trans g
theorem iter_pow {v : List OS} (ok : OkL v) (h : ω ≤ x) (n : ℕ) : ω ≤ (run v)^[n] x ∧ x^((Zp v)^(n:O)) ≤ (run v)^[n] x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨omega_run ok ih.1,le_trans ?_ (pow_low ok ih.1)⟩
    rw [Nat.cast_succ,opow_add,opow_one,opow_mul]
    exact opow_le_opow_left _ ih.2
theorem zp_large {v : List OS} (ok : OkL v) (p : v.any isP = true) : 1 < Zp v := by
  obtain ⟨s,m,e⟩ := List.any_eq_true.mp p
  cases s with
  | pow y => exact (show 1 < y from ok _ m).trans_le (le_prod (cp_one ok) (List.mem_map.mpr ⟨_,m,rfl⟩))
  | _ => cases e
theorem cap_pow {v : List OS} (ok : OkL v) (e : v.any isE = false) (p : v.any isP = true) (h : ω ≤ x) :
    lim (run v) x = (max (max x (Dx v)) (Dm v))^((Zp v)^(ω:O)) := by
  have Z1 := zp_large ok p
  have Z0 : Zp v ≠ 0 := (zero_lt_one.trans Z1).ne'
  set M := max (max x (Dx v)) (Dm v) with hM
  have M0 : ω ≤ M := h.trans ((le_max_left _ _).trans (le_max_left _ _))
  have Mp : 0 < M := omega0_pos.trans_le M0
  have li : Order.IsSuccLimit ((Zp v)^(ω:O)) := isSuccLimit_opow Z1 isSuccLimit_omega0
  refine le_antisymm (lim_le (I:=fun z => ∃ q < (Zp v)^(ω:O), z ≤ M^q) (run_in ?_) ⟨1,?_,?_⟩ ?_) ?_
  · rintro s m z ⟨q,lq,l⟩
    cases s with
    | self => simp only [List.any_eq_false] at e; exact absurd rfl (e _ m)
    | jmp _ _ => simp only [List.any_eq_false] at e; exact absurd rfl (e _ m)
    | mul y =>
      refine ⟨q+1,li.add_one_lt lq,?_⟩
      rw [opow_add,opow_one]
      exact mul_le_mul' l ((le_big (List.mem_map.mpr ⟨_,m,rfl⟩)).trans (le_max_right _ _))
    | mx y =>
      refine ⟨max q 1,max_lt lq (one_lt_opow.mpr ⟨Z1,omega0_pos.ne'⟩),max_le (l.trans (opow_le_opow_right Mp (le_max_left _ _))) ?_⟩
      refine le_trans ?_ ((opow_one M).ge.trans (opow_le_opow_right Mp (le_max_right q 1)))
      exact (le_big (List.mem_map.mpr ⟨_,m,rfl⟩)).trans ((le_max_right _ _).trans (le_max_left _ _))
    | pow y =>
      obtain ⟨n,ln⟩ := lt_pow_omega lq Z0
      refine ⟨q*y,?_,?_⟩
      · calc q*y ≤ (Zp v)^(n:O)*Zp v := mul_le_mul' ln.le (le_prod (cp_one ok) (List.mem_map.mpr ⟨_,m,rfl⟩))
          _ = (Zp v)^((n+1:ℕ):O) := by rw [Nat.cast_succ,opow_add,opow_one]
          _ < _ := (opow_lt_opow_iff_right Z1).mpr (natCast_lt_omega0 _)
      · rw [opow_mul]; exact opow_le_opow_left _ l
  · exact one_lt_opow.mpr ⟨Z1,omega0_pos.ne'⟩
  · rw [opow_one]; exact (le_max_left _ _).trans (le_max_left _ _)
  · rintro z ⟨q,lq,l⟩
    exact l.trans (opow_le_opow_right Mp lq.le)
  · have o := omega_run ok h
    refine le_trans ?_ (lim_shift _ _)
    refine (opow_le_opow_left _ (max_le (max_le (grow ok h) (ge_Dx ok h)) (ge_Dm ok h))).trans ?_
    refine normal_le (N:=fun t => (run v x)^((Zp v)^t)) ((isNormal_opow (one_lt_omega0.trans_le o)).comp (isNormal_opow Z1)) isSuccLimit_omega0 fun a la => ?_
    obtain ⟨n,rfl⟩ := lt_omega0.mp la
    exact ⟨_,le_rfl,(iter_pow ok o n).2.trans (le_iter n)⟩

/-! ## Case 3: with a self-power or a jump -/

theorem sp_run {v : List OS} (ok : OkL v) (e : v.any isE = true) (h : ω ≤ x) : sp x ≤ run v x := by
  obtain ⟨s,m,e⟩ := List.any_eq_true.mp e
  have mono : ∀ z, x ≤ z → x^x ≤ z^z := fun z l => (opow_le_opow_left _ l).trans (opow_le_opow_right (omega0_pos.trans_le (h.trans l)) l)
  refine through ok m h fun z l => ?_
  cases s with
  | self => exact mono z l
  | jmp k n => exact (mono z l).trans ((eps_opow_lt (ix_lt z) (ix_lt z)).le.trans (eps_mono.monotone le_self_add))
  | _ => cases e
theorem lim_ix {v : List OS} (ok : OkL v) (e : v.any isE = true) (h : ω ≤ x) : ε_ (ix x) ≤ lim (run v) x := by
  rw [← lim_sp h]
  refine Ordinal.iSup_le fun n => le_trans ?_ (le_iter n)
  have : ω ≤ (run v)^[n] x ∧ sp^[n] x ≤ (run v)^[n] x ∧ 0 < sp^[n] x := by
    induction n with
    | zero => exact ⟨h,le_rfl,omega0_pos.trans_le h⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      refine ⟨omega_run ok ih.1,le_trans ?_ (sp_run ok e ih.1),opow_pos _ ih.2.2⟩
      exact (opow_le_opow_left _ ih.2.1).trans (opow_le_opow_right (omega0_pos.trans_le ih.1) ih.2.1)
  exact this.2.1

/-- The largest rank used. -/
noncomputable def Da (v : List OS) (x : O) : O := max (max (max x (Dx v)) (Dm v)) (Dp v)
theorem da_run {v : List OS} (ok : OkL v) (h : ω ≤ x) : Da v x ≤ run v x := max_le (max_le (max_le (grow ok h) (ge_Dx ok h)) (ge_Dm ok h)) (ge_Dp ok h)

theorem cap_eps {v : List OS} (ok : OkL v) (e : v.any isE = true) (h : ω ≤ x) : lim (run v) x = ε_ (ix (Da v x)+am (nx (deg v)).1 (nx (deg v)).2) := by
  have o := omega_run ok h
  have low := (eps_mono.monotone (ix_mono (da_run ok h))).trans ((lim_ix ok e o).trans (lim_shift _ _))
  have hx : x ≤ Da v x := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have small : ∀ s ∈ v, ∀ z T, ix (Da v x) ≤ T → z < ε_ T → dg s = none → s.f z < ε_ T := fun s m z T t l d => by
    have dT : Da v x < ε_ T := lt_iff.mpr t
    cases s with
    | self => exact eps_opow_lt l l
    | mul y => exact eps_mul_lt l (((le_big (List.mem_map.mpr ⟨_,m,rfl⟩)).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt dT)
    | pow y => exact eps_opow_lt l (((le_big (List.mem_map.mpr ⟨_,m,rfl⟩)).trans (le_max_right _ _)).trans_lt dT)
    | mx y => exact max_lt l (((le_big (List.mem_map.mpr ⟨_,m,rfl⟩)).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans_lt dT)
    | jmp k n => cases d
  cases q : deg v with
  | none =>
    rw [show nx none = (0,0) from rfl,am_zero,add_zero]
    refine le_antisymm (lim_le (I:=fun z => z < ε_ (ix (Da v x))) (run_in fun s m z l => ?_) (hx.trans_lt (ix_lt _)) fun _ l => l.le) low
    exact small s m z _ le_rfl l (top_none q _ (List.mem_map.mpr ⟨s,m,rfl⟩))
  | some p =>
    obtain ⟨mp,up⟩ := top_some q
    obtain ⟨s,ms,es⟩ := List.mem_map.mp mp
    obtain rfl : s = .jmp p.1 p.2 := by cases s <;> first | (cases es; rfl) | cases es
    rw [show nx (some p) = (p.1,p.2+1) from rfl]
    dsimp only
    rw [am_succ,← ex]
    set T := ix (Da v x)+(ω:O)^(ex p+1) with hT
    have wl : Order.IsSuccLimit ((ω:O)^(ex p+1)) := isSuccLimit_opow_left isSuccLimit_omega0 (ne_of_gt (zero_le.trans_lt (lt_add_one (ex p))))
    have Tl : Order.IsSuccLimit T := isSuccLimit_add _ wl
    refine le_antisymm (lim_le (I:=fun z => z < ε_ T) (run_in fun s m z l => ?_) (lt_iff.mpr ((ix_mono hx).trans le_self_add)) fun _ l => l.le) ?_
    · cases d : dg s with
      | none => exact small s m z T le_self_add l d
      | some r =>
        obtain rfl : s = .jmp r.1 r.2 := by cases s <;> first | (cases d; rfl) | cases d
        refine eps_mono ?_
        obtain ⟨c,lc,hc⟩ := (epsilon_jump.normal.lt_iff_exists_lt Tl).mp l
        have ci : ix z < T := (lt_iff.mp hc).trans_lt lc
        obtain ⟨w,lw,hw⟩ : ∃ w < (ω:O)^(ex p+1), ix z ≤ ix (Da v x)+w := by
          rcases le_total (ix z) (ix (Da v x)) with g|g
          · exact ⟨0,wl.bot_lt,by simpa using g⟩
          · refine ⟨ix z-ix (Da v x),?_,(Ordinal.add_sub_cancel_of_le g).ge⟩
            exact Ordinal.sub_lt_of_lt_add ci wl.bot_lt
        refine (add_le_add_left hw _).trans_lt ?_
        rw [add_assoc]
        refine (add_lt_add_iff_left _).mpr (isPrincipal_add_omega0_opow _ lw ((am_le _ _).trans_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr ?_)))
        exact (up r (List.mem_map.mpr ⟨_,m,d⟩)).trans_lt (lt_add_one _)
    · have st : ∀ z, ω ≤ z → ix z+(ω:O)^(ex p) ≤ ix (run v z) := fun z hz => by
        have g : ε_ (ix z+am p.1 p.2) ≤ run v z := through ok ms hz fun w l => eps_mono.monotone (add_le_add_left (ix_mono l) _)
        refine le_trans ?_ (ix_mono g)
        rw [ix_eps,add_assoc]
        exact add_le_add_right (le_am _ _) _
      have it : ∀ n : ℕ, ω ≤ (run v)^[n] (run v x) ∧ ix (Da v x)+(ω:O)^(ex p)*(n:O) ≤ ix ((run v)^[n] (run v x)) := fun n => by
        induction n with
        | zero => exact ⟨o,by simpa using ix_mono (da_run ok h)⟩
        | succ n ih =>
          rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one,← add_assoc]
          exact ⟨omega_run ok ih.1,(add_le_add_left ih.2 _).trans (st _ ih.1)⟩
      have shift : ∀ n : ℕ, lim (run v) ((run v)^[n] x) ≤ lim (run v) x := fun n => by
        induction n with
        | zero => exact le_rfl
        | succ n ih => rw [Function.iterate_succ_apply']; exact (lim_shift _ _).trans ih
      have e2 : T = ix (Da v x)+(ω:O)^(ex p)*ω := by rw [hT,opow_add,opow_one]
      rw [e2]
      refine normal_le (N:=fun t => ε_ (ix (Da v x)+(ω:O)^(ex p)*t))
        (epsilon_jump.normal.comp ((isNormal_add_right _).comp (isNormal_mul_right (opow_pos _ omega0_pos)))) isSuccLimit_omega0 fun a la => ?_
      obtain ⟨n,rfl⟩ := lt_omega0.mp la
      refine ⟨_,le_rfl,(eps_mono.monotone (it n).2).trans ((lim_ix ok e (it n).1).trans ?_)⟩
      rw [← Function.iterate_succ_apply]
      exact shift (n+1)

/-! ## The laws -/

/-- **One closing row after a word.** -/
theorem cap_law {v : List OS} (ok : OkL v) (h : ω ≤ x) : lim (run v) x = run (capV v) x := by
  unfold capV clV
  split
  next e => exact cap_eps ok e h
  next e =>
    have e := Bool.eq_false_iff.mpr e
    split
    next p => exact cap_pow ok e p h
    next p => exact cap_mul ok e (Bool.eq_false_iff.mpr p) h
theorem ok_cl {v : List OS} (ok : OkL v) (hc : c ≠ 0) (q : Option (ℕ × ℕ) → ℕ × ℕ) : OkL (clV c q v) := by
  unfold clV
  split
  · intro s m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [one_big _,one_big _,one_big _,trivial]
  split
  next p =>
    intro s m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    exacts [one_big _,one_big _,one_lt_opow.mpr ⟨zp_large ok p,hc⟩]
  · intro s m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    exacts [one_big _,Order.one_le_iff_pos.mpr (opow_pos _ (zero_lt_one.trans_le (prod_one (cm_one ok))))]

theorem lim_formM (hD : 1 ≤ D) (hW : 1 ≤ W) (e : ∀ z, ω ≤ z → F z = max z D*W) (h : ω ≤ x) : lim F x = max x D*W^(ω:O) := by
  have ok : OkL [.mx D,.mul W] := by
    intro s m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl|rfl; exacts [hD,hW]
  rw [lim_congr (G:=run [.mx D,.mul W]) e (fun z l => omega_run ok l) h,cap_mul ok rfl rfl h]
  simp [Dx,big,cx,Ym,cm,hD]
theorem lim_formP (hD : 1 ≤ D) (hW : 1 < W) (e : ∀ z, ω ≤ z → F z = (max z D)^W) (h : ω ≤ x) : lim F x = (max x D)^(W^(ω:O)) := by
  have ok : OkL [.mx D,.pow W] := by
    intro s m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl|rfl; exacts [hD,hW]
  rw [lim_congr (G:=run [.mx D,.pow W]) e (fun z l => omega_run ok l) h,cap_pow ok rfl rfl h]
  have := one_lt_omega0.le.trans h
  simp [Dx,Dm,big,cx,cm,Zp,cp,hD,this]
theorem lim_formE (hD : 1 ≤ D) (e : ∀ z, ω ≤ z → F z = ε_ (ix (max z D)+am k n)) (h : ω ≤ x) : lim F x = ε_ (ix (max x D)+am k (n+1)) := by
  have ok : OkL [.mx D,.jmp k n] := by
    intro s m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl|rfl; exacts [hD,trivial]
  rw [lim_congr (G:=run [.mx D,.jmp k n]) e (fun z l => omega_run ok l) h,cap_eps ok rfl h]
  have := one_lt_omega0.le.trans h
  have q : Da [.mx D,.jmp k n] x = max x D := by simp [Da,Dx,Dm,Dp,big,cx,cm,cp,hD,this]
  rw [q]; rfl

/-- A bound at `ω^ω`. -/
theorem at_tower {N : O → O} (h : Order.IsNormal N) (H : ∀ n : ℕ, N (ω^((n+1:ℕ):O)) ≤ B) : N (ω^(ω:O)) ≤ B := by
  refine normal_le h (isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0) fun a la => ?_
  obtain ⟨n,l⟩ := lt_pow_omega la omega0_ne_zero
  exact ⟨_,l.le.trans (opow_le_opow_right omega0_pos (by exact_mod_cast Nat.le_succ n)),H n⟩
theorem le_Lim (n : ℕ) : (lim^[n] F) x ≤ Lim F x := Ordinal.le_iSup (fun n : ℕ => (lim^[n] F) x) n

/-- **Two closing rows after a word**, the second over the first. -/
theorem lap_law {v : List OS} (ok : OkL v) (h : ω ≤ x) : Lim (run v) x = run (lapV v) x := by
  have start : run v x ≤ lim (run v) x := le_iter 1
  unfold lapV clV
  split
  next e =>
    have D1 : 1 ≤ max (max (Dx v) (Dm v)) (Dp v) := (one_big _).trans (le_max_right _ _)
    have q : ∀ z, Da v z = max z (max (max (Dx v) (Dm v)) (Dp v)) := fun z => by unfold Da; simp only [max_assoc]
    obtain ⟨k,n,hk,hl⟩ : ∃ k n, nx (deg v) = (k,n) ∧ lx (deg v) = (k+1,0) := by
      cases deg v with
      | none => exact ⟨0,0,rfl,rfl⟩
      | some p => exact ⟨p.1,p.2+1,rfl,rfl⟩
    have it : ∀ j : ℕ, ∀ z, ω ≤ z → (lim^[j+1] (run v)) z = ε_ (ix (Da v z)+am k (n+j)) := by
      intro j
      induction j with
      | zero => intro z l; have := cap_eps ok e l; rw [hk] at this; exact this
      | succ j ih =>
        intro z l
        rw [Function.iterate_succ_apply',lim_formE D1 (fun z l => by rw [ih z l,q]) l,q]; rfl
    change _ = ε_ (ix (Da v x)+am (lx (deg v)).1 (lx (deg v)).2)
    rw [hl]
    dsimp only
    refine le_antisymm (Ordinal.iSup_le fun j => ?_) ?_
    · have g : ∀ j : ℕ, (lim^[j+1] (run v)) x ≤ ε_ (ix (Da v x)+am (k+1) 0) := fun j => by
        rw [it j x h]
        refine eps_mono.monotone (add_le_add_right ((am_le _ _).trans ?_) _)
        rw [am_next,opow_add]
        exact mul_le_mul_right (opow_le_opow_right omega0_pos (natCast_lt_omega0 _).le) _
      cases j with
      | zero => exact start.trans (g 0)
      | succ j => exact g j
    · rw [am_next]
      refine at_tower (N:=fun t => ε_ (ix (Da v x)+(ω:O)^(ω*(k:O))*t))
        (epsilon_jump.normal.comp ((isNormal_add_right _).comp (isNormal_mul_right (opow_pos _ omega0_pos)))) fun j => ?_
      refine le_trans ?_ (le_Lim (j+1+1))
      rw [it (j+1) x h]
      refine eps_mono.monotone (add_le_add_right ?_ _)
      rw [am,if_neg (by omega),opow_add]
      exact mul_le_mul_right (opow_le_opow_right omega0_pos (by exact_mod_cast (by omega : j+1 ≤ n+(j+1)))) _
  next e =>
    have e := Bool.eq_false_iff.mpr e
    split
    next p =>
      have Z1 := zp_large ok p
      have D1 : 1 ≤ max (Dx v) (Dm v) := (one_big _).trans (le_max_right _ _)
      have it : ∀ j : ℕ, ∀ z, ω ≤ z → (lim^[j+1] (run v)) z = (max z (max (Dx v) (Dm v)))^((Zp v)^((ω:O)^((j+1:ℕ):O))) := by
        intro j
        induction j with
        | zero => intro z l; have := cap_pow ok e p l; simpa [max_assoc] using this
        | succ j ih =>
          intro z l
          rw [Function.iterate_succ_apply',lim_formP D1 (one_lt_opow.mpr ⟨Z1,(opow_pos _ omega0_pos).ne'⟩) ih l,← opow_mul,Nat.cast_succ (j+1),opow_add _ _ 1,opow_one]
      change _ = (max (max x (Dx v)) (Dm v))^((Zp v)^((ω:O)^(ω:O)))
      rw [max_assoc]
      have M1 : 1 < max x (max (Dx v) (Dm v)) := (one_lt_omega0.trans_le h).trans_le (le_max_left _ _)
      refine le_antisymm (Ordinal.iSup_le fun j => ?_) ?_
      · have g : ∀ j : ℕ, (lim^[j+1] (run v)) x ≤ (max x (max (Dx v) (Dm v)))^((Zp v)^((ω:O)^(ω:O))) := fun j => by
          rw [it j x h]
          exact opow_le_opow_right (zero_lt_one.trans M1) (opow_le_opow_right (zero_lt_one.trans Z1) (opow_le_opow_right omega0_pos (natCast_lt_omega0 _).le))
        cases j with
        | zero => exact start.trans (g 0)
        | succ j => exact g j
      · refine at_tower (N:=fun t => (max x (max (Dx v) (Dm v)))^((Zp v)^t)) ((isNormal_opow M1).comp (isNormal_opow Z1)) fun j => ?_
        exact (it j x h).ge.trans (le_Lim _)
    next p =>
      have p := Bool.eq_false_iff.mpr p
      have Y1 : 1 ≤ Ym v := prod_one (cm_one ok)
      have Y0 := zero_lt_one.trans_le Y1
      have it : ∀ j : ℕ, ∀ z, ω ≤ z → (lim^[j+1] (run v)) z = max z (Dx v)*(Ym v)^((ω:O)^((j+1:ℕ):O)) := by
        intro j
        induction j with
        | zero => intro z l; have := cap_mul ok e p l; simpa using this
        | succ j ih =>
          intro z l
          rw [Function.iterate_succ_apply',lim_formM (D:=Dx v) (one_big _) (Order.one_le_iff_pos.mpr (opow_pos _ Y0)) ih l,← opow_mul,Nat.cast_succ (j+1),opow_add _ _ 1,opow_one]
      change _ = max x (Dx v)*(Ym v)^((ω:O)^(ω:O))
      have M0 : 0 < max x (Dx v) := (omega0_pos.trans_le h).trans_le (le_max_left _ _)
      refine le_antisymm (Ordinal.iSup_le fun j => ?_) ?_
      · have g : ∀ j : ℕ, (lim^[j+1] (run v)) x ≤ max x (Dx v)*(Ym v)^((ω:O)^(ω:O)) := fun j => by
          rw [it j x h]
          exact mul_le_mul_right (opow_le_opow_right Y0 (opow_le_opow_right omega0_pos (natCast_lt_omega0 _).le)) _
        cases j with
        | zero => exact start.trans (g 0)
        | succ j => exact g j
      · rcases Y1.eq_or_lt with q|q
        · have := (it 0 x h).ge.trans (le_Lim 1)
          rw [← q] at this ⊢
          simpa using this
        · refine at_tower (N:=fun t => max x (Dx v)*(Ym v)^t) ((isNormal_mul_right M0).comp (isNormal_opow q)) fun j => ?_
          exact (it j x h).ge.trans (le_Lim _)
end LogicUnity.CrossRepo.RoadCrossRoot.NOrdE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.NOrdE.cap_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.NOrdE.lap_law

import LogicUnity.CrossRepo.DotCrossRootJunkStateRun
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootJunkState
open Ordinal Function
open scoped Ordinal

noncomputable def effect (h : ℕ) (w : List ℕ) (s : St h) : St h :=
  dropS h w.length (run h w w.length s)

noncomputable def value (h : ℕ) (w : List ℕ) (s : St h) : O := base h (effect h w s)

theorem effect_good {h : ℕ} (w : List ℕ) {s : St h} (H : Good h s) : Good h (effect h w s) :=
  drop_good h w.length (run_good h w w.length H)

theorem effect_append (h : ℕ) (u v : List ℕ) (s : St h) :
    effect h (u++v) s=dropS h u.length (effect (h+u.length) v (run h u u.length s)) := by
  calc
    _ = dropS h (u.length+v.length) (run h (u++v) (u.length+v.length) s) :=
      congrArg (fun n=>dropS h n (run h (u++v) n s)) (List.length_append ..)
    _ = _ := dropS_add_heq h u.length v.length (run_join h u v v.length s)

theorem value_append (h : ℕ) (u v : List ℕ) (s : St h) :
    value h (u++v) s=value (h+u.length) v (run h u u.length s) := by
  rw [value,effect_append,drop_base]
  rfl

theorem value_snoc (h : ℕ) (w : List ℕ) (p : ℕ) (s : St h) :
    value h (w++[p]) s=base (h+w.length) (advance (h+w.length) p (run h w w.length s)) := by
  rw [value_append]
  rfl

theorem effect_shift (h d : ℕ) (w : List ℕ) (t : St (h+d))
    (A : ∀ i<w.length,readAt w i<h+i+3) :
    effect h w (dropS h d t)=dropS h d (effect (h+d) (w.map (shift (h+3) d)) t) := by
  have R := run_irel h d w.length w (dropS h d t) t rfl A
  calc
    _ = dropS h d (dropS (h+d) w.length (run (h+d) (w.map (shift (h+3) d)) w.length t)) := irel_drop h d w.length R
    _ = _ := congrArg (fun n=>dropS h d (dropS (h+d) n (run (h+d) (w.map (shift (h+3) d)) n t))) (by simp)

theorem effect_concat (h : ℕ) (u w : List ℕ) (s : St h)
    (A : ∀ i<w.length,readAt w i<h+i+3) :
    effect h (u++w.map (shift (h+3) u.length)) s=effect h w (effect h u s) := by
  rw [effect_append,←effect_shift h u.length w _ A]
  rfl

def blocks (a : ℕ) (B : List ℕ) : ℕ→List ℕ
  | 0=>[]
  | k+1=>blocks a B k++B.map (shift a (B.length*k))

theorem blocks_len (a : ℕ) (B : List ℕ) (k : ℕ) : (blocks a B k).length=B.length*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blocks,ih,Nat.mul_succ]

/-- Repetition of an arbitrary crossed pointer block: a literal
dyadic copy is a replay of its one compiled context transformer. -/
theorem effect_blocks (h : ℕ) (w : List ℕ) (k : ℕ) (s : St h)
    (A : ∀ i<w.length,readAt w i<h+i+3) :
    effect h (blocks (h+3) w k) s=(effect h w)^[k] s := by
  induction k with
  | zero => rfl
  | succ k IH =>
    rw [blocks,←blocks_len (h+3) w k,effect_concat h _ w s A,IH,Function.iterate_succ_apply']

theorem good_iteration {h : ℕ} {g : St h→St h} (G : ∀t,Good h t→Good h (g t)) (n : ℕ)
    {s : St h} (S : Good h s) : Good h (g^[n] s) := by
  induction n with
  | zero => exact S
  | succ n IH => rw [Function.iterate_succ_apply'];exact G _ IH

theorem iterate_on_good {h : ℕ} {f g : St h→St h} (E : ∀t,Good h t→f t=g t)
    (G : ∀t,Good h t→Good h (g t)) (n : ℕ) {s : St h} (S : Good h s) :
    f^[n] s=g^[n] s := by
  induction n with
  | zero => rfl
  | succ n IH => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',IH,E _ (good_iteration G n S)]

/-- A pointer at the start of a nonempty block takes the supremum
of its dyadic repeated context transformations. -/
theorem value_loop (h : ℕ) (w : List ℕ) (s : St h) (S : Good h s) (P : 0<w.length) :
    value h (w++[h+3]) s=⨆ m,base h ((effect h w)^[kpow m] s) := by
  obtain ⟨k,K⟩ : ∃ k,w.length=k+1 := ⟨w.length-1,by omega⟩
  rw [value_snoc]
  rw [show base (h+w.length) (advance (h+w.length) (h+3) (run h w w.length s))=
    base (h+(k+1)) (advance (h+(k+1)) (h+3) (run h w (k+1) s)) from congrArg (fun n=>base (h+n) (advance (h+n) (h+3) (run h w n s))) K]
  let x:=run h w (k+1) s
  change base (h+(k+1)) (advance (h+(k+1)) (h+3) x)=_
  rw [←drop_base h (k+1) (advance (h+(k+1)) (h+3) x)]
  have LL : dropS h (k+1) (advance (h+(k+1)) (h+3) x)=supS h (fun m=>(firstFrame h k x)^[kpow m-1] (dropS h (k+1) x)) := drop_internal_loop h k x
  rw [LL,base_sup]
  have E (t : St h) (T : Good h t) : firstFrame h k x t=effect h w t := by
    exact (replay h w k s t S T).symm.trans (congrArg (fun n=>dropS h n (run h w n t)) K.symm)
  have X : dropS h (k+1) x=effect h w s := congrArg (fun n=>dropS h n (run h w n s)) K.symm
  rw [X]
  congr 1;funext m
  rw [iterate_on_good E (fun t H=>effect_good w H) (kpow m-1) (effect_good w S),
    ←Function.iterate_succ_apply,Nat.succ_eq_add_one,kpow_pred]

theorem value_root (h : ℕ) (w : List ℕ) (s : St h) :
    value h (w++[0]) s=value h w s+1 := by
  rw [value_snoc,base_root,value, effect,drop_base]

theorem value_junk (h : ℕ) (w : List ℕ) (s : St h) :
    value h (w++[1]) s=value h w s := by
  rw [value_snoc,base_junk,value,effect,drop_base]

def openAt (w : List ℕ) (p m : ℕ) : List ℕ :=
  w.take (p-3)++blocks p (w.drop (p-3)) (kpow m)

/-- The exact ordinal rank law for every legal backward pointer,
with arbitrary crossings and zero-cost deletion markers. No
reference to the raw rank relation is used in the construction. -/
theorem value_limit (w : List ℕ) (p : ℕ) (P : 3≤p) (Q : p<w.length+3)
    (A : ∀ i < w.length, readAt w i < i+3) (s : St 0) :
    value 0 (w++[p]) s=⨆ m,value 0 (openAt w p m) s := by
  let U := w.take (p-3)
  let B := w.drop (p-3)
  let h := 0+U.length
  let t := run 0 U U.length s
  have E : U++B=w := List.take_append_drop ..
  have L : h+3=p := by simp [h,U,List.length_take,Nat.min_eq_left (by omega : p-3≤w.length)];omega
  have Bpos : 0<B.length := by simp [B];omega
  have S : Good h t := run_good _ _ _ (by trivial)
  have C (i : ℕ) (I : i<B.length) : readAt B i<h+i+3 := by
    have M : U.length+i<w.length := by rw [←E,List.length_append];omega
    have F := A (U.length+i) M
    rw [←E,readAt_append_right] at F
    simpa [h] using F
  calc
    _ = value 0 (U++(B++[p])) s := by rw [←List.append_assoc,E]
    _ = value h (B++[p]) t := value_append _ _ _ _
    _ = ⨆ m,base h ((effect h B)^[kpow m] t) := by rw [←L,value_loop h B t S Bpos]
    _ = _ := by
      congr 1;funext m
      change base h ((effect h B)^[kpow m] t)=value 0 (U++blocks p B (kpow m)) s
      rw [←L,value_append]
      change base h ((effect h B)^[kpow m] t)=base h (effect h (blocks (h+3) B (kpow m)) t)
      rw [effect_blocks h B _ t C]

#print axioms effect_concat
#print axioms effect_blocks
#print axioms value_loop
#print axioms value_limit
end LogicUnity.CrossRepo.DotCrossRootJunkState


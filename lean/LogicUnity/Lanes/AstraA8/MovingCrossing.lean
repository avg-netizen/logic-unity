import LogicUnity.Lanes.AstraA8.MovingBirth

/-! Locate a raw call which creates a long row after the retained
repeat. Internal transport of the third-last entry is excluded. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

variable {d : ℕ}

def ShortTail (n p d : ℕ) (q : R) (P : Pat) :=
  ∀ r∈P.drop n, ¬LongRow p d q r

def Crossing (n p : ℕ) (q s r : R) (W : Pat) :=
  (src s<p ∧ Lower (p-1) r s) ∨
    (n<src s ∧ ∃ t∈W.drop (src s-1), t.1.length=6 ∧ ¬Lower (p-1) t q ∧
      fromEnd t.1 3<src s ∧
      (r=mapRow (act s) t ∨ ∃ b, r=mapRow (sh (src s) b) t))

theorem ShortTail.pre (h : ShortTail n p d q P) (sub : Q<+:P) :
    ShortTail n p d q Q := fun r m=>h r ((sub.drop n).subset m)

theorem ShortTail.cross {f : ℕ→ℕ} {S : ℕ→Prop} {s : R}
    (v : Valid W) (h : ShortTail n p d q W) (pos : 3≤p)
    (high : n<src s) (le : p≤n) (m : t∈W.drop (src s-1))
    (g : Ren (src s-1) j S f) (sup : ∀ a∈t.1, S a)
    (low : ∀ a, S a → f a<p → f a=a)
    (l : LongRow p d q (mapRow f t)) (kind : f=act s ∨ ∃ b,f=sh (src s) b) :
    Crossing n p q s (mapRow f t) W := by
  have sub : W.drop (src s-1)<:+W.drop n := by
    rw [show src s-1=n+(src s-1-n) by omega,←List.drop_drop];exact List.drop_suffix ..
  have u := (row_mem v (List.mem_of_mem_drop m)).choose_spec
  refine .inr ⟨high,t,m,by simpa [mapRow] using l.1,?_,?_,?_⟩
  · intro a
    apply l.2.1
    apply a.sub
    intro b mb e
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mb
    rwa [low _ (sup _ mx) (by omega)]
  · by_contra! big
    exact h t (sub.subset m) (l.pull g sup low pos (by omega) (by omega) u)
  rcases kind with rfl|⟨b,rfl⟩
  · exact .inl rfl
  exact .inr ⟨b,rfl⟩

theorem ShortTail.expand {s : R} (h : ShortTail n p d q W) (v : Valid W)
    (pos : 3≤p) (le : p≤n) (size : n≤W.length)
    (lo : 3 ≤ i) (fit : i ≤ W.length) (se : src s=i) (gap : i<p ∨ n< i)
    (m : r∈(W.take (i-1)++RawTransientClosure.copies i (W.drop (i-1)) (k+1)).drop n)
    (l : LongRow p d q r) (u : RowAt (W.length+1) s) :
    Crossing n p q s r W := by
  induction k with
  | zero =>
    rw [RawTransientClosure.copies_one,List.take_append_drop] at m
    exact (h _ m l).elim
  | succ k ih =>
    have b : n≤(W.take (i-1)++
        RawTransientClosure.copies i (W.drop (i-1)) (k+1)).length := by
      rw [List.length_append,List.length_take,RawTransientClosure.copies_len,
        List.length_drop,Nat.mul_succ];omega
    rw [RawTransientClosure.copies,←List.append_assoc,List.drop_append_of_le_length b] at m
    rcases List.mem_append.mp m with a|a
    · exact ih a
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp a
    rcases gap with small|high
    · left
      have low (a) (ma : a∈(mapRow (sh i ((W.drop (i-1)).length*(k+1))) t).1)
          (e : a≤p-1) : a< i := by
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp ma
        rw [sh,List.length_drop,Nat.mul_succ] at e ⊢
        split_ifs at e ⊢ <;> omega
      exact ⟨by omega,src s,src_mem u,by omega,fun ma=>by have := low _ ma (by omega);omega,
        fun a ma b e=>by have := low _ ma e;omega⟩
    have g := shift_ren lo ((W.drop (i-1)).length*(k+1))
    exact h.cross v pos (by omega) le (by rwa [se] : t∈W.drop (src s-1))
      (by rw [se];exact g : Ren (src s-1) _ (fun _=>True) _) (by intros;trivial)
      (by intro a _ z;unfold sh at z ⊢;split_ifs at z ⊢ <;> omega) l
      (.inr ⟨_,by rw [se]⟩)

theorem ShortTail.copy {s : R} (h : ShortTail n p d q W) (v : Valid W)
    (pos : 3≤p) (le : p≤n) (size : n≤W.length)
    (u : RowAt (W.length+1) s) (hi : 3≤hd s) (fit : Fits s (spanRows W s))
    (gap : src s<p ∨ n<src s) (m : t∈spanRows W s)
    (l : LongRow p d q (mapRow (act s) t)) :
    Crossing n p q s (mapRow (act s) t) W := by
  have se : src s=cutLo s := if_neg (by omega)
  rcases gap with small|high
  · have he : hd s≤cutLo s := head_le_cut u.increasing u.step_fits
    have prop (b) (mb : b∈(mapRow (act s) t).1) (a : hd s≤b) (e : b≤p-1) :
        hd s<b ∧ b∈s.1 := by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mb
      apply act_old u _ a (by omega)
      by_contra! z
      rw [act,if_neg (by omega),u.own] at e
      omega
    exact .inl ⟨small,hd s,head_mem u,by omega,fun m=>(prop _ m le_rfl (by omega)).1.false,
      fun b mb d e=>(prop b mb d.le e).2⟩
  exact h.cross v pos high le (by rw [se];exact List.mem_of_mem_take m : t∈W.drop (src s-1))
    (by rw [se];exact act_ren u hi : Ren (src s-1) W.length (Dom s) (act s)) (fit.dom t m)
    (fun a da z=>(external u (by omega : p<cutLo s) da z.le).1) l (.inl rfl)

#print axioms ShortTail.pre
#print axioms ShortTail.cross
#print axioms ShortTail.expand
#print axioms ShortTail.copy
end LogicUnity.Lanes.AstraA8.Transform

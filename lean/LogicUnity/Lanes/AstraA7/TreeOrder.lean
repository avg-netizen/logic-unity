import LogicUnity.Lanes.AstraA7.NextLevel

/-! Snoc trees. A local argument can intervene between two children.
The control for a local argument includes padding for its private slots. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
variable {h b i j k p q n m d : ℕ} {w v : Word} {l : L} {U Z D E : Pat}

inductive Tree
  | leaf (w : Word)
  | add (parent child : Tree)
  | localArg (parent : Tree) (control : Word)

open Tree
variable {t u x y : Tree}

def repeatChild (t u : Tree) : ℕ → Tree
  | 0 => t
  | n+1 => add (repeatChild t u n) u

inductive Less : Tree → Tree → Prop
  | letter {v w : Word} : Short v w → Less (leaf v) (leaf w)
  | redirect {v w : Word} : Short v w → Less (add (leaf v) (leaf v)) (leaf w)
  | resume {t : Tree} {v w : Word} : Short v w → Less (localArg t v) (localArg t w)
  | done {t : Tree} {w : Word} : Less t (localArg t w)
  | release {t : Tree} {w : Word} : Acc Short w → Less (localArg t w) (add t (leaf []))
  | siblings {t y x : Tree} (n : ℕ) : Less y x → Less (repeatChild t y n) (add t x)

theorem resume_acc (a : Acc Less t) (s : Acc Short w) : Acc Less (localArg t w) := by
  induction s with
  | intro w _ ih =>
    refine .intro _ ?_
    intro u r
    cases r with
    | done => exact a
    | resume d => exact ih _ d

theorem cons_acc (a : Acc Less t) (s : Acc Less x) : Acc Less (add t x) := by
  induction s generalizing t with
  | intro x _ ih =>
    refine .intro _ ?_
    intro u r
    cases r with
    | release g => exact resume_acc a g
    | siblings n d =>
      induction n with
      | zero => exact a
      | succ n rec => exact ih _ d rec

theorem leaf_acc (s : Acc Short w) : Acc Less (leaf w) := by
  induction s with
  | intro w _ ih =>
    refine .intro _ ?_
    intro t r
    cases r with
    | letter d => exact ih _ d
    | redirect d => exact cons_acc (ih _ d) (ih _ d)

theorem local_acc (s : Local d w) (hd : 3≤d) : Acc Short (word d w) := by
  have good : RawPairWords.Good (pad++word d w) := by
    apply RawPairWords.good_append.mpr
    refine ⟨by simp [RawPairWords.Good,pad,RawPairWords.GoodL],RawPairWords.good_append.mpr
      ⟨?_,(s.legal hd).good⟩⟩
    intro l hl
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
    trivial
  suffices ∀ u, Acc RawPairWords.StepR u → ∀ v, pad++v <+: u → Acc Short v from
    this _ (RawPairWords.good_accessible _ good) _ (by simp)
  intro u a
  induction a with
  | intro u _ ih =>
    rintro v ⟨z,rfl⟩
    rcases RawPairWords.nil_or_snoc z with rfl|⟨z,l,rfl⟩
    · rw [List.append_nil] at ih
      exact .intro _ fun _ ⟨_,e,p⟩=>ih _ e _ p
    obtain ⟨T,e⟩ := RawPairWords.step_extends (pad++v++z) l
    exact ih _ ⟨0,by rw [←List.append_assoc];exact e⟩ v ⟨z++T,by simp⟩

inductive Has : Tree → ℕ → ℕ → Pat → Prop
  | base {w : Word} {h b : ℕ} : Legal w → Has (leaf w) h b (chunk h b w)
  | child {t u : Tree} {h b : ℕ} {D E : Pat} : Has t h b D → Has u b (b+D.length) E → Has (add t u) h b (D++E)
  | arg {t : Tree} {h b : ℕ} {D : Pat} {w : Word} : Has t h b D → Local D.length w → w≠[] →
      Has (localArg t (word D.length w)) h b (block b D w)

theorem Has.wide (a : Has t h b D) : 3≤D.length := by
  induction a with
  | base => simp
  | child _ _ ih _ => rw [List.length_append];omega
  | arg _ _ _ ih => rw [block_length];omega

theorem Has.acc (a : Has t h b D) : Acc Less t := by
  induction a with
  | base s => exact leaf_acc (Saved.accessible s)
  | child _ _ ih j => exact cons_acc ih j
  | arg r s _ ih => exact resume_acc ih (local_acc s r.wide)

theorem read (a : Level k h b D) : ∃ t, Has t h b D := by
  induction a with
  | leaf s => exact ⟨_,.base s⟩
  | child _ _ ih j => exact ⟨_,.child ih.choose_spec j.choose_spec⟩
  | @resume k h b D w _ s ih =>
    by_cases e : w=[]
    · simpa [e,block,arg] using ih
    exact ⟨_,.arg ih.choose_spec s e⟩

theorem Has.level (a : Has t h b D) : ∃ n,∀ k,n≤k → Level k h b D := by
  induction a with
  | base s => exact ⟨0,fun _ _=>.leaf s⟩
  | child _ _ ih j =>
    obtain ⟨i,f⟩ := ih
    obtain ⟨l,g⟩ := j
    refine ⟨i+l+1,?_⟩
    rintro (_|k) hk
    · omega
    exact .child (f _ (by omega)) (g _ (by omega))
  | arg _ s _ ih =>
    obtain ⟨i,f⟩ := ih
    refine ⟨i+1,?_⟩
    rintro (_|k) hk
    · omega
    exact .resume (f _ (by omega)) s

theorem Has.map (a : Has t h b D) {f : ℕ→ℕ}
    (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,b≤x → f x=x+d) :
    Has t (f h) (b+d) (D.map (mapRow f)) := by
  induction a with
  | base s =>
    rw [whole s fix rfl up]
    exact .base s
  | child _ _ ih j =>
    rw [List.map_append]
    apply Has.child (ih up)
    rw [List.length_map,Nat.add_right_comm,←up _ le_rfl]
    exact j (fun _ a=>up _ (by omega))
  | @arg t h b D w r s ne ih =>
    have a : (Saved.arg 3 b (b+D.length) w).map (mapRow f)=
        Saved.arg 3 (b+d) (b+D.length+d) (w.map (ren id)) := by
      apply map_arg fix (fun _ a=>up _ (by omega)) _ (s.legal r.wide)
      intro x _
      simp only [id,addr]
      split
      · exact fix _ le_rfl
      rw [up _ (by omega)];omega
    have rid : ren id=id := funext fun l=>RawPairWords.ren_id_of (fun _=>rfl) l
    rw [block,List.map_append,a,rid,List.map_id,show b+D.length+d=b+d+D.length by omega]
    simpa only [block,List.length_map] using Has.arg (ih up) (w:=w)
      (by simpa only [List.length_map] using s) ne

theorem Has.shift (a : Has t h b D) (hh : 3<h) (hb : h<b) (d : ℕ) :
    Has t h (b+d) (D.map (mapRow (sh b d))) := by
  have g := a.map (f:=sh b d) (d:=d) (by intros;unfold sh;split <;> omega)
    (fun _ hx=>if_neg (not_lt.mpr hx))
  rwa [show sh b d h=h from if_pos hb] at g

theorem Has.copies (a : Has t h b D) (c : Has u b (b+D.length) E) (hb : 3<b) (n : ℕ) :
    Has (repeatChild t u n) h b (D++RawTransientClosure.copies (b+D.length) E n) := by
  induction n with
  | zero => simpa [repeatChild,RawTransientClosure.copies] using a
  | succ n ih =>
    rw [repeatChild,RawTransientClosure.copies,←List.append_assoc]
    apply Has.child ih
    rw [List.length_append,copies_len,←Nat.add_assoc]
    exact c.shift hb (by have := a.wide;omega) _

#print axioms resume_acc
#print axioms cons_acc
#print axioms leaf_acc
#print axioms local_acc
#print axioms Has.wide
#print axioms Has.acc
#print axioms read
#print axioms Has.level
#print axioms Has.map
#print axioms Has.shift
#print axioms Has.copies
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest

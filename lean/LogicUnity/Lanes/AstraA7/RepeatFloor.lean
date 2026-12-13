import LogicUnity.Lanes.AstraA7.RepeatSeat
import LogicUnity.Lanes.AstraA9.Closed
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

/-- No old low six below F has any rows to replay after the pointer. -/
theorem no_long_read {x y : ℕ} (u : Under Floor.F (U++[t])) (v : Valid U)
    (a : ReadAt (U.length+1) t x y) : x=2 := by
  rcases a with ⟨_,rfl,_⟩|⟨_,_,_,rfl⟩
  · rfl
  have g := AstraA9.under_floor _ u
  generalize e : U++[_]=Q at g
  cases g with
  | cap => have bad := (List.append_singleton_inj.mp e).2; simp [AstraA9.w7] at bad
  | plain q =>
    rw [←e] at q
    have d := (q.unsnoc v.base_len).2
    cases d with
    | node _ l _ _ =>
      rcases l.levelInfo (q.unsnoc v.base_len).1 with ⟨_,_,z⟩|⟨H,_,_,_,_,b,a⟩
      · exact z
      have := a.edgeOrd b
      omega

theorem no_replays (u : Under Floor.F P) : Replays P V h b := by
  intro U t x y k a lt
  exact (lt.ne (no_long_read (sub u k.2.1) k.1 a).symm).elim

def RootAt (P : Pat) (h : ℕ) (U : Pat) :=
  AtRead P (P++[rt h]) h (h+1) U (rt (U.length+1))

def stackAt (P : Pat) (h : ℕ) (U : Pat) (k : ℕ) :=
  seat P h++copies (h+2) (body h (h+1) (h+2) U) k

theorem floor_roots :
    Ranked Named.bo ↔ ∀ n,Ranked (Floor.bare (n+1)) →
      ∀ U,RootAt (Floor.bare (n+1)) (5+2*n) U →
        ∀ k,Ranked (stackAt (Floor.bare (n+1)) (5+2*n) U k) := by
  rw [floor_repeat]
  exact forall_congr' fun n=>forall_congr' fun _=>and_iff_left (no_replays (bare_under (n+1)).1)

theorem RootAt.under (a : RootAt P h U) (hh : 3<h) (ad : P.length+1=h)
    (z : Under Floor.F (home P h)) (k) : Under Floor.F (stackAt P h U k) := by
  have q := sub z a.2.2.2.1
  obtain ⟨w,s⟩ := post (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) q
  have b : ReadAt (U.length+1) (rt (U.length+1)) 2 2 := .inl ⟨rfl,rfl,rfl⟩
  have br := no_replay hh (show h<h+1 by omega) (by simp;omega) a.1 b w s
  have e := sub q (under_call (br.call 0))
  have g := (br.post w s 0).1
  have eq : rename h (h+1) (h+1+1) 2=h+2 := by simp [rename]
  rw [eq] at e g
  have v := sub e (spread_under (by omega : 3≤h+2) g k)
  have sz : h+2-1=(seat P h).length := by simp [seat];omega
  change Under Floor.F (spreadAt (seat P h++body h (h+1) (h+2) U) (h+2) k) at v
  rw [spreadAt,sz,List.take_left,List.drop_left] at v
  exact v

theorem RootAt.old (a : RootAt P h U) (v : Valid P) (s : Stable P) (r : Ranked P) :
    Stable U ∧ Ranked U ∧ LongTail U := by
  have u := Under.pre a.2.1 (List.prefix_append ..) a.1.starts
  obtain ⟨_,l,t⟩ := under_rank v s r u
  exact ⟨l,t,(a.2.2.1.snoc a.1).1⟩

theorem RootAt.acts (a : RootAt P h U) (hh : 3<h) (ad : P.length+1=h)
    (z : Under Floor.F (home P h)) (r : Ranked P) (x : ActsOn U) (k) :
    Ranked (stackAt P h U k) := by
  obtain ⟨w,s⟩ := post (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
    (a.under hh ad z k)
  unfold stackAt seat at w s ⊢
  rw [List.append_assoc,List.append_assoc] at w s ⊢
  exact ((strong_root hh).child ((x h (h+1) (h+2)).iterate (pointer _ _) rfl hh
    (by omega) k) hh rfl).apply ad w s r

#print axioms no_long_read
#print axioms no_replays
#print axioms floor_roots
#print axioms RootAt.under
#print axioms RootAt.old
#print axioms RootAt.acts
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

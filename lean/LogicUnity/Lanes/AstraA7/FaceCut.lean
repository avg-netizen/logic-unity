import LogicUnity.Lanes.AstraA7.TreeReturn
import LogicUnity.CrossRepo.RawLimitCofinal
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
variable {h b i j k p q n m d : ℕ} {w v : Word} {l : L} {U Z D E : Pat}

variable {P Q : Pat} {X Y : Frames.State}

theorem moves_path (e : moves n P=some Q) : Calls Q P := by
  induction n generalizing P with
  | zero => obtain rfl := Option.some.inj e;exact .refl
  | succ n ih =>
    rw [moves] at e
    split at e
    · rename_i c
      obtain ⟨T,u,r⟩ := Option.bind_eq_some_iff.mp e
      exact .tail (ih r) ⟨0,by simp [rawStep,c,u]⟩
    contradiction

theorem down_path (a : FitsState X) (d : Frames.Down Y X) :
    Calls (Frames.tape Y) (Frames.tape X) := by
  cases d with
  | jump =>
    obtain ⟨c,u,_⟩ := jump a
    exact .single ⟨0,by erw [rawStep,c];exact u⟩
  | close => exact moves_path (close a).1
  | pop m =>
    obtain ⟨c,u⟩ := land a
    exact .tail (.single ⟨m,(pop a m).1⟩) ⟨0,by erw [rawStep,c];exact u⟩
  | @point U h b w p m =>
    have ph : 3≤p := by
      rcases a.plain _ (List.mem_append_right _ (List.mem_singleton_self _)) with e|⟨_,u,e⟩
      · contradiction
      cases e;exact u
    obtain ⟨c,u⟩ := land a
    exact .tail (.single ⟨m,(point a ph m).1⟩) ⟨0,by erw [rawStep,c];exact u⟩

theorem first_path (d : Frames.Down X start) : Calls (Frames.tape X) (Stages.startTape 2) := by
  generalize e : start=Y at d
  cases d with
  | jump => simp [start] at e
  | close => simp [start] at e
  | @pop U h b w m =>
    have q := congrArg (fun z : Frames.State=>z.w.getLast?) e
    simp [start] at q
  | @point U h b w p m =>
    have q := congrArg (fun z : Frames.State=>z.w.getLast?) e
    simp [start] at q
    subst p
    have ew : w=[.root,.ptr 3] := List.append_cancel_right
      (show w++[.ptr 4]=[L.root,.ptr 3]++[.ptr 4] from (congrArg Frames.State.w e).symm)
    subst w
    simp [start] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact .head ⟨m,(point (w:=[.root,.ptr 3]) (p:=4) Frames.initial.1 (by decide) m).1⟩
      (moves_path Floor.controls.1)

theorem from_start (e : Seen X) : X=start ∨ Calls (Frames.tape X) (Stages.startTape 2) := by
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl rfl
  | head d r ih =>
    right
    rcases ih with rfl|ih
    · exact first_path d
    exact (down_path (Seen.ready r) d).trans ih

def Two := ∃ U h b,Seen ⟨U,h,b,[.root,.root],0⟩

def Small (w : Word) := w=[] ∨ w=[.root]

theorem crossing (e : Seen X) (s : Small X.w) : Two := by
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl => simp [Small,start] at s
  | head d p ih =>
    cases d with
    | jump => exact ih s
    | close => exact ih (.inl rfl)
    | pop =>
      rcases s with e|e <;> simp only at e <;> subst_vars
      · exact ih (.inr rfl)
      exact ⟨_,_,_,p⟩
    | point m =>
      have z := turn_two (Seen.ready p) m
      rcases s with e|e <;> simp only at e <;> simp [e] at z

theorem two : Two := by
  obtain ⟨_,_,_,e⟩ := inhabited_boundary
  exact crossing e (.inl rfl)

def Cut (U : Pat) (h b : ℕ) := Seen ⟨U,h,b,[.root],2⟩
def CutTest := ∀ U h b,Cut U h b → Ranked (run U h b [.root] 2)

theorem cut_path (e : Cut U h b) : Calls (run U h b [.root] 2) (Stages.startTape 2) :=
  (from_start e).resolve_left (by simp [start])

theorem descend (e : Seen ⟨U,h,b,[.root],n+2⟩) :
    ∃ V g c,Cut V g c ∧ Calls (run V g c [.root] 2) (run U h b [.root] (n+2)) ∧
      (Ranked (run U h b [.root] (n+2)) ↔ Ranked (run V g c [.root] 2)) := by
  induction n generalizing U h b with
  | zero => exact ⟨_,_,_,e,.refl,Iff.rfl⟩
  | succ n ih =>
    let d : Frames.Down (jumpTo U h b [] .root (n+2)) ⟨U,h,b,[.root],n+2+1⟩ :=
      .jump (w:=[]) (l:=.root)
    obtain ⟨V,g,c,t,p,r⟩ := ih (.head d e)
    obtain ⟨ca,ma,_⟩ := jump (w:=[]) (l:=.root) (Seen.ready e)
    exact ⟨V,g,c,t,p.trans (down_path (Seen.ready e) d),
      Iff.trans (exists_congr fun _=>AstraA6.moves_rank_iff (k:=1)
        (by erw [moves,if_pos ca,ma];rfl)) r⟩

theorem inhabited_cut : ∃ U h b,Cut U h b := by
  obtain ⟨U,h,b,e⟩ := two
  have t : Seen ⟨U,h,b,[.root],1+2⟩ :=
    .head (.pop (w:=[.root]) 1) e
  obtain ⟨V,g,c,r,_⟩ := descend t
  exact ⟨_,_,_,r⟩

theorem pop_all (t : CutTest) (e : Seen ⟨U,h,b,[.root,.root],0⟩) (m) :
    Ranked (run U h b [.root] (count m)) := by
  have f : Frames.Ready U h b ([.root]++[.root]) 0 := e.ready
  have l : 2≤count (m+1) := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤m+1+1 by omega)
    have := count_eq (m+1)
    omega
  obtain ⟨n,eq⟩ : ∃ n,count (m+1)=n+2 := ⟨_,(Nat.sub_add_cancel l).symm⟩
  have p : Seen ⟨U,h,b,[.root],count (m+1)⟩ := .head (.pop (w:=[.root]) (m+1)) e
  have r : Ranked (run U h b [.root] (count (m+1))) := by
    rw [eq] at p ⊢
    obtain ⟨_,_,_,a,_,u⟩ := descend p
    exact u.mpr (t _ _ _ a)
  obtain ⟨v,s,ca⟩ := tip_basic f
  exact RawLimitCofinal.child_mono v s ca (Nat.le_succ m) (pop f m).1 (pop f (m+1)).1 r

theorem small_rank (t : CutTest) (e : Seen X) (s : Small X.w) : Ranked (Frames.tape X) := by
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl => simp [Small,start] at s
  | head d p ih =>
    have a := Frames.forward (Seen.ready p) d
    cases d with
    | jump => exact a (ih s)
    | close => exact a (ih (.inl rfl))
    | pop m =>
      rcases s with e|e <;> simp only at e <;> subst_vars
      · exact a (ih (.inr rfl))
      exact pop_all t p m
    | point m =>
      have z := turn_two (Seen.ready p) m
      rcases s with e|e <;> simp only at e <;> simp [e] at z

theorem cut_iff : Ranked (Stages.startTape 2) ↔ CutTest := by
  refine ⟨fun r _ _ _ e=>RawLiteralReach.Reaches.ranked (cut_path e) r,fun t=>?_⟩
  apply Frames.residual.mpr
  intro U h b e
  exact (Frames.finish (Seen.ready e)).mp (small_rank t e (.inl rfl))

#print axioms moves_path
#print axioms down_path
#print axioms first_path
#print axioms from_start
#print axioms crossing
#print axioms two
#print axioms cut_path
#print axioms descend
#print axioms inhabited_cut
#print axioms pop_all
#print axioms small_rank
#print axioms cut_iff
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest

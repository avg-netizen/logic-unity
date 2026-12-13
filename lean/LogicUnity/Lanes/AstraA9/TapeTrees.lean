import LogicUnity.Lanes.AstraA9.TapeClosed
import LogicUnity.Lanes.AstraA7.OrbitPanel

/-! A marked face followed by an arbitrary finite tree of translated nodes.
The two-pair calculation needs the chain of two, before its first limit. -/
namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves
open LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform (tr tr_add tr_len)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
variable {h b c i j k : ℕ} {S D T : Pat} {w : World}

/-- Nonempty tree in preorder. The first node is aimed at i. Each
new subtree is aimed at the address of its parent. -/
inductive Tree (h b c : ℕ) : ℕ → ℕ → Pat → Prop
  | tip (i j : ℕ) : Tree h b c i j [w6 h b c i j]
  | attach {i j : ℕ} {D E : Pat} : Tree h b c i j D → Tree h b c j (j+D.length) E →
      Tree h b c i j (D++E)

theorem Tree.map (t : Tree h b c i j D) {f : ℕ → ℕ} (a : Tail j f) :
    Tree (f h) (f b) (f c) (f i) (f j) (tr f D) := by
  induction t with
  | tip i j =>
    rw [show tr f [w6 h b c i j]=[w6 (f h) (f b) (f c) (f i) (f j)] by
      simp [tr,w6,mapRow,a.add]]
    exact .tip ..
  | attach _ _ l r =>
    rw [tr_add]
    apply Tree.attach (l a)
    rw [tr_len,←a.add]
    exact r (a.after (by omega))

theorem push_per (w : World) : Persistent w.push := by
  rintro x U V ⟨Y,E,z,a,b,d,p⟩ l
  exact ⟨Y,E,z,a,b,d,p.trans l⟩

theorem Tree.block (per : Persistent w) (l : Level w) (t : Tree l.h l.b l.c i j D) :
    Block w.push l i j D := by
  induction t with
  | tip => exact node per l _ _
  | attach _ _ p q => exact child (push_per _) p q rfl

def branch (h b c : ℕ) (T : Pat) := [w5 h b c (c+1)]++T

theorem tree_panel (per : Persistent w) (l : Level w)
    (t : Tree l.h l.b l.c (l.c+1) (l.c+2) T) :
    Panel w l (l.c+1) (branch l.h l.b l.c T) :=
  (panel_root per l (l.c+1)).child (t.block per l) rfl

theorem face_tree (x : Mark) (t : Tree h b c (c+1) (c+2) T) :
    Stem marked x h b c ([faceRow x.site x.aim h b c]++branch h b c T) := by
  refine ⟨by simp,fun y f a D eq d=>?_⟩
  let l : Level marked := ⟨y,f h,f b,f c,a.pos,a.lt,a.bc⟩
  have mt := t.map (a.toTail.after (by omega))
  rw [a.add,a.add] at mt
  have r := (mark_face x h b c).map a
  have q := (tree_panel marked_per l mt).get r (by rw [tr_len];rfl)
  have e : tr f (branch h b c T)=branch (f h) (f b) (f c) (tr f T) := by
    rw [branch,tr_add,branch]
    simp [tr,w5,mapRow,a.add,(a.toTail.after (show c≤c+1 by omega)).add]
  rw [tr_add,e]
  exact (q.get d eq).get a.pos a.lt

theorem tree_layer (t : Tree 5 7 8 9 10 T) :
    Layer .start [] 3 ([w5 0 1 2 3,w4 2 3 4,w6 0 1 2 3 5,seven 0 1 2 3 5 6,
      w6 0 1 2 5 7,face 0 1 2 3 5 7 8,w5 5 7 8 9]++T) := by
  let x : Mark := ⟨.start,3,by decide⟩
  have q := (face_tree x t).get ((mark_view x).block (site_node x.site 5 7)) rfl
  have y := mark_child (read_cap x.site 1 x.aim 5 []) q rfl
  exact y.join (pair .start 0 [] 3) rfl

theorem tree_ranked (t : Tree 5 7 8 9 10 T) (v : Valid (eight++[w5 5 7 8 9]++T))
    (s : AstraA2.Stable (eight++[w5 5 7 8 9]++T)) :
    Ranked (eight++[w5 5 7 8 9]++T) := by
  have q := ((tree_layer t).more (S:=[Stages.pair 0 1 2]) rfl ⟨rfl,seed .start⟩).rich
  exact q.get.ready v s

theorem Tree.positive (t : Tree h b c i j D) : 0<D.length := by
  induction t with
  | tip => simp
  | attach _ _ a _ => rw [List.length_append];omega

theorem Tree.append (t : Tree 5 7 8 i j D) (hi : 8< i) (ij : i<j)
    (ad : S.length+1=j) (v : Valid S) (s : AstraA2.Stable S) :
    Valid (S++D) ∧ AstraA2.Stable (S++D) := by
  induction t generalizing S with
  | tip i j =>
    constructor
    · apply valid_snoc v
      rw [ad]
      exact ⟨by simp [Increasing,w6];omega,by simp [w6],rfl,rfl,by simp [w6,StepAllowed]⟩
    intro tail r m su
    rcases List.mem_append.mp m with m|m
    · rw [List.append_assoc]
      exact s _ _ m su
    obtain rfl := List.mem_singleton.mp m
    simp [w6,suitable] at su
  | attach t _ l r =>
    obtain ⟨v',s'⟩ := l hi ij ad v s
    rw [←List.append_assoc]
    exact r (by omega) (by have := t.positive;omega) (by rw [List.length_append];omega) v' s'

theorem all_trees (t : Tree 5 7 8 9 10 T) : Ranked (eight++[w5 5 7 8 9]++T) := by
  obtain ⟨v,s⟩ := t.append (S:=eight++[w5 5 7 8 9]) (by decide) (by decide) rfl
    (valid_iff_syntax.mpr (by decide)) (AstraA2.stable_of_local (by decide))
  exact tree_ranked t v s

def chainTwo := eight++[w5 5 7 8 9]++[w6 5 7 8 9 10,w6 5 7 8 10 11]

theorem post_ranked : Ranked post := by
  have steps : AstraA2.moves 4 post=some chainTwo := by decide
  exact (exists_congr fun _=>AstraA6.moves_rank_iff steps).mpr
    (all_trees ((Tree.tip 9 10).attach (.tip 10 11)))

#print axioms all_trees
#print axioms post_ranked
end LogicUnity.Lanes.AstraA9.Tape

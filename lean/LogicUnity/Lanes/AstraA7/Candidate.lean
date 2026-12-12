import LogicUnity.Lanes.AstraA7.Cut
import LogicUnity.Lanes.AstraA7.Reattach
import LogicUnity.Lanes.AstraA8.Blocks

/-! A test supplies a ranked continuation and an environment. The latter
can include old addresses and a choice of replica. A transformation
passes if it sends every such test to an accessible raw call tree. -/
namespace LogicUnity.Lanes.AstraA7.Resumption
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure

structure Tests (ι : Type) where
  useAt : ι → Prop
  input : ι → Pat

def Red {ι : Type} (D : Tests ι) (T : ι → Pat) :=
  ∀ i, D.useAt i → Ranked (D.input i) → Ranked (T i)

variable {ι : Type} {D : Tests ι} {T U : ι → Pat}

theorem red_move (h : ∀ i, D.useAt i → case (T i)=.M ∧ M (T i)=some (U i)) :
    Red D T ↔ Red D U := by
  have atI (i) (d : D.useAt i) : Ranked (T i) ↔ Ranked (U i) := by
    obtain ⟨a,b⟩ := h i d
    exact exists_congr (fun _=>AstraA6.moves_rank_iff (k:=1) (by rw [moves,if_pos a,b];rfl))
  exact ⟨fun r i d v=>(atI i d).mp (r i d v),fun r i d v=>(atI i d).mpr (r i d v)⟩

def packet (Z : Pat) (t : R) (B : Pat) :=
  Z ++ Packets.attach (Packets.plan Z t) Z.length B

theorem red_packet {Z B : ι → Pat} {t : ι → R}
    (h : ∀ i, D.useAt i → Valid (Z i++[t i]) ∧ Stable (Z i) ∧
      case (Z i++[t i])=.M ∧ copied (Z i++[t i])=some (Z i++B i)) :
    Red D (fun i=>Z i++[t i]) ↔ Red D (fun i=>packet (Z i) (t i) (B i)) := by
  apply red_move
  intro i d
  obtain ⟨v,s,m,c⟩ := h i d
  exact ⟨m,Packets.M_attach v s c⟩

theorem red_face {Z : ι → Pat} {t w : ι → R}
    (h : ∀ i, D.useAt i → Valid (Z i++[t i]) ∧ Stable (Z i) ∧
      case (Z i++[t i])=.M ∧ copied (Z i++[t i])=some (Z i++[w i]) ∧
      suitable (w i).1=false) :
    Red D (fun i=>Z i++[t i]) ↔ Red D (fun i=>Z i++[w i]) := by
  apply red_move
  intro i d
  obtain ⟨v,s,m,c,off⟩ := h i d
  exact ⟨m,by simpa [Packets.attach,Packets.faces,off] using Packets.M_attach v s c⟩

theorem red_pair {H : ι → Pat} {u v b c : ι → ℕ}
    (h : ∀ i, D.useAt i →
      let P := H i++Stages.packet (u i) (v i) [] (b i) (c i)++Stages.pairs (b i) (c i) (c i+1) 1;
      (H i).length+1=c i ∧ u i<b i ∧ v i<b i ∧ b i<c i ∧ 3≤c i ∧ Valid P ∧ Stable P) :
    Red D (fun i=>H i++Stages.packet (u i) (v i) [] (b i) (c i)++
      Stages.pairs (b i) (c i) (c i+1) 1) ↔
    Red D (fun i=>H i++Stages.packet (u i) (v i) [] (b i) (c i)++
      Stages.packet (u i) (v i) [b i] (c i) (c i+1)) := by
  apply red_move
  intro i d
  obtain ⟨eq,ub,vb,bc,lo,vp,sp⟩ := h i d
  have r := Stages.reattach (u:=u i) (v:=v i) (T:=[]) (q:=0) eq
    (by simp [ub,vb]) bc lo vp sp
  exact ⟨r.1,by simpa [Stages.pairs] using r.2.1⟩

def branches (D : Tests ι) : Tests (ι × ℕ) :=
  ⟨fun x=>D.useAt x.1, fun x=>D.input x.1⟩

theorem red_limit {B : ι × ℕ → Pat}
    (h : ∀ i, D.useAt i → case (T i)=.limit ∧ ∀ m, E (T i) (m+1)=some (B (i,m))) :
    Red D T ↔ Red (branches D) B := by
  constructor
  · rintro r ⟨i,m⟩ d a
    obtain ⟨α,b⟩ := r i d a
    obtain ⟨β,_,e⟩ := below_E m (h i d).1 ((h i d).2 m) b
    exact ⟨β,e⟩
  · intro r i d a
    have allB : ∀ m, ∃ β, HasRankRaw (B (i,m)) β := fun m=>r (i,m) d a
    choose f hf using allB
    exact ⟨_,.lim f _ (h i d).1 (h i d).2 hf⟩

/-- Unbounded iteration of a closed clean tail over a clean context.
The exit proof for AstraA8.attach uses just the base. -/
theorem clean_iter {H W : Pat} (v : Valid (H++W)) (c : Clean (H++W))
    (a : Ranked (H++W)) (b : base<+:H)
    (localSrc : ∀ t∈W, src t≤H.length → src t≤2) (k : ℕ) :
    Ranked (H++copies (H.length+1) W k) := by
  have go : ∀ n, Valid (H++copies (H.length+1) W n) ∧ Ranked (H++copies (H.length+1) W n) := by
    intro n
    induction n with
    | zero =>
      have vh := v.prefix b (List.prefix_append ..)
      simpa [RawTransientClosure.copies] using And.intro vh ((ranked_iff_acc vh).mpr
        (acc_pre v c ((ranked_iff_acc v).mp a) b (List.prefix_append ..)))
    | succ n ih =>
      have lo : 3≤H.length+1 := Nat.succ_le_succ b.length_le
      have w := valid_concat ih.1 v
      rw [copies_len] at w
      have cy := clean_blocks c v lo rfl (n+1)
      rw [RawTransientClosure.copies,←List.append_assoc] at cy ⊢
      have F : Ren H.length (H++copies (H.length+1) W n).length (fun _=>True)
          (sh (H.length+1) (W.length*n)) := by
        rw [List.length_append,copies_len]
        exact shift_ren lo _
      exact ⟨w,closed_attach F b ih.1.starts ih.2 v c a (fun _ _ _ _=>trivial) localSrc w cy⟩
  exact (go k).2

#print axioms red_move
#print axioms red_packet
#print axioms red_pair
#print axioms red_face
#print axioms red_limit
#print axioms clean_iter
end LogicUnity.Lanes.AstraA7.Resumption

import LogicUnity.CrossRepo.WidePacketWord

/-! The complete original sibling archive is a word of
literal warm packets, not only a last-tail classification. -/
namespace LogicUnity.CrossRepo.WideArchiveWord

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideRenewedWarm WideWarmRibbon WideLimitPair WideSiblingDrain
open LogicUnity.CrossRepo.WideWarmBottomSource WideArchiveTailKind WidePacketWord

def siblingWord : (n : ℕ) → Choices n → List ℕ
  | 0,_ => []
  | n+1,x => List.replicate (2^(x.1+1)-1) n++siblingWord n x.2

theorem siblingWord_ordered :
    ∀ (n : ℕ) (x : Choices n), (siblingWord n x).Pairwise (·≥·) ∧
      (∀ d∈siblingWord n x,d<n)
  | 0,_ => by simp [siblingWord]
  | n+1,x => by
    obtain ⟨mono,bd⟩ := siblingWord_ordered n x.2
    have rep (j : ℕ) : (List.replicate j n).Pairwise (·≥·) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [List.replicate_succ,List.pairwise_cons]
        exact ⟨fun z hz=>by rw [(List.mem_replicate.mp hz).2],ih⟩
    rw [siblingWord,List.pairwise_append]
    refine ⟨⟨rep _,mono,?_⟩,?_⟩
    · intro a ha b hb
      rw [(List.mem_replicate.mp ha).2]
      exact (bd b hb).le
    · intro d hd
      rcases List.mem_append.mp hd with h|h
      · rw [(List.mem_replicate.mp h).2]
        omega
      · have := bd d h
        omega

theorem layout_in_packets {j : ℕ} (F : Frame (j+1)) (u v k : ℕ)
    (uv : u<v) (va : v+3<F.owner) (win : F.window=warm u v F.owner k) :
    ∀ n,F.layout.blocks F.owner n=
      rows u v (v+3) k F.owner (List.replicate n j) := by
  have w : F.layout.width=width k j := by rw [F.layout_width,win,warm_length,width]
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks_last_shape F u v k n uv va win,ih,List.replicate_add,rows_append,span_replicate,w]
    simp [rows,packet,warm_special,List.append_assoc]

theorem drained_word :
    ∀ (n : ℕ) (F : Frame n) (x : Choices n) (u v k : ℕ),
      u<v → v+3<F.owner → F.window=warm u v F.owner k →
      (drain n F x).older=F.older++rows u v (v+3) k F.owner (siblingWord n x) ∧
      (drain n F x).owner=F.owner+span k (siblingWord n x)
  | 0,_,_,_,_,_,_,_,_ => by simp [drain,siblingWord,rows,span]
  | n+1,F,x,u,v,k,uv,va,W => by
    let G := F.next (x.1+1)
    let q := 2^(x.1+1)-1
    let L := List.replicate q n
    have len : F.layout.width=width k n := by rw [F.layout_width,W,warm_length,width]
    have a : G.owner=F.owner+span k L := by rw [step_owner,len,span_replicate]
    have old : G.older=F.older++rows u v (v+3) k F.owner L := by
      change F.older++F.layout.blocks F.owner q=_
      rw [layout_in_packets F u v k uv va W]
    have ga : v+3<G.owner := by rw [a]; omega
    have GW : G.window=warm u v G.owner k := by
      change F.window.map (mapRow (sh F.owner (F.offset (x.1+1))))=_
      rw [W,warm_shift _ _ _ _ _ uv va]
      rfl
    obtain ⟨archive,owner⟩ := drained_word n G x.2 u v k uv ga GW
    change (drain n G x.2).older=F.older++rows u v (v+3) k F.owner (L++siblingWord n x.2) ∧
      (drain n G x.2).owner=F.owner+span k (L++siblingWord n x.2)
    constructor
    · rw [archive,old,a,rows_append,List.append_assoc]
    · rw [owner,a]
      simp [span,List.sum_append,Nat.add_assoc]

theorem siblingWord_finishes (n : ℕ) (x : Choices (n+1)) :
    ∃ w,siblingWord (n+1) x=w++[0] := by
  induction n with
  | zero =>
    have positive : 0<2^(x.1+1)-1 := by
      rw [pow_succ]
      have := Nat.two_pow_pos x.1
      omega
    obtain ⟨m,e⟩ : ∃ m,2^(x.1+1)-1=m+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    refine ⟨List.replicate m 0,?_⟩
    rw [siblingWord,siblingWord,List.append_nil,e,List.replicate_add]
    rfl
  | succ n ih =>
    obtain ⟨w,e⟩ := ih x.2
    exact ⟨List.replicate (2^(x.1+1)-1) (n+1)++w,by
      rw [siblingWord,e,List.append_assoc]⟩

/-- Any presentation of the same last main warm block
has the same prior rows, with a computable count word. -/
theorem drained_prefix_word (n : ℕ) (F : Frame (n+1)) (x : Choices (n+1))
    (u v k a : ℕ) (D : Pat) (uv : u<v) (vf : v+3<F.owner)
    (win : F.window=warm u v F.owner k)
    (form : (drain (n+1) F x).older=F.older++D++warm u v a k)
    (lastAt : a+(3*k+6)=(drain (n+1) F x).owner) :
    ∃ w,siblingWord (n+1) x=w++[0] ∧
      a=F.owner+span k w ∧ D=rows u v (v+3) k F.owner w := by
  obtain ⟨w,word⟩ := siblingWord_finishes n x
  obtain ⟨eq,owner⟩ := drained_word (n+1) F x u v k uv vf win
  have ad : a=F.owner+span k w := by
    rw [word] at owner
    unfold span at owner ⊢
    simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_cons,List.sum_nil,
      add_zero,width] at owner
    omega
  rw [word,rows_append] at eq
  have shape : rows u v (v+3) k (F.owner+span k w) [0]=warm u v a k := by
    rw [←ad]
    simp [rows,packet,children,←warm_special]
  rw [shape] at eq
  have eq' : D++warm u v a k=rows u v (v+3) k F.owner w++warm u v a k :=
    List.append_right_injective F.older (by
      simpa only [List.append_assoc] using form.symm.trans eq)
  exact ⟨w,word,ad,List.append_left_injective _ eq'⟩

end LogicUnity.CrossRepo.WideArchiveWord

#print axioms LogicUnity.CrossRepo.WideArchiveWord.drained_word
#print axioms LogicUnity.CrossRepo.WideArchiveWord.drained_prefix_word

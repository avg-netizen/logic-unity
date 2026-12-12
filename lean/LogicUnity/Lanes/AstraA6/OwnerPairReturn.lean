import LogicUnity.Lanes.AstraA6.OwnerEscapeLinkReturn
import LogicUnity.Lanes.AstraA6.BlockAmplification

/-! The final anchor roll in every positive BO anchor choice leaves
a two-row link/anchor block before its link stem. A further choice
and normalization removes one stem, independently of how many
whole copies of the block were made. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def pairLinkRows (d h v r : ℕ) : Pat :=
  [escapeLink d h v,escapeAnchor h v (v+1)]++
    fixedStemRows [d,d+1,d+2,v] 3 (v+2) r

theorem pairLinkRows_length (d h v r : ℕ) : (pairLinkRows d h v r).length=2+r := by
  simp [pairLinkRows,fixedStemRows_length] <;> omega

private theorem pairLink_stem_bound {d v : ℕ} (hd : d+2<v) (r : ℕ) :
    ∀ z∈fixedStemRows [d,d+1,d+2,v] 3 (v+2) r, ∀ x∈z.1, x≤v+2+r := by
  induction r with
  | zero => simp [fixedStemRows]
  | succ r ih =>
    intro z hz x hx
    rw [fixedStemRows] at hz
    rcases List.mem_append.mp hz with hz|hz
    · have := ih z hz x hx; omega
    · obtain rfl := List.mem_singleton.mp hz
      simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem pairLink_bound {d h v : ℕ} (hd : d+2<h) (hv : h<v) (r : ℕ) :
    ∀ z∈pairLinkRows d h v r, ∀ x∈z.1, x≤v+(pairLinkRows d h v r).length := by
  rw [pairLinkRows_length]
  intro z hz x hx
  unfold pairLinkRows at hz
  rcases List.mem_append.mp hz with hz|hz
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · simp only [escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · simp only [escapeAnchor,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
  · simpa only [Nat.add_assoc] using pairLink_stem_bound (by omega) r z hz x hx

private theorem pairLink_shift {d h v a : ℕ} (hd : d+2<h) (ha : h<a) (av : a≤v) (b r : ℕ) :
    (pairLinkRows d h v r).map (mapRow (sh a b))=pairLinkRows d h (v+b) r := by
  have sd : sh a b d=d := if_pos (by omega)
  have sd1 : sh a b (d+1)=d+1 := if_pos (by omega)
  have sd2 : sh a b (d+2)=d+2 := if_pos (by omega)
  have hh : sh a b h=h := if_pos ha
  have B (k : ℕ) : sh a b (v+k)=v+b+k := by
    simp [sh,show ¬(v+k<a) by omega]
    omega
  have B0 : sh a b v=v+b := by simpa only [Nat.add_zero] using B 0
  have st : (fixedStemRows [d,d+1,d+2,v] 3 (v+2) r).map (mapRow (sh a b))=
      fixedStemRows [d,d+1,d+2,v+b] 3 (v+b+2) r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [fixedStemRows,List.map_append,List.map_cons,List.map_nil,ih,mapRow,
        List.cons_append,List.nil_append,sd,sd1,sd2,B0,Nat.add_assoc,B]
  simp only [pairLinkRows,List.map_append,List.map_cons,List.map_nil,mapRow,escapeLink,escapeAnchor,
    sd,sd1,sd2,hh,B0,Nat.add_assoc,B,st]

private theorem pairLink_stem_even (d v r : ℕ) :
    ∀ z∈fixedStemRows [d,d+1,d+2,v] 3 (v+2) r, suitable z.1=false := by
  induction r with
  | zero => simp [fixedStemRows]
  | succ r ih =>
    intro z hz
    rw [fixedStemRows] at hz
    rcases List.mem_append.mp hz with hz|hz
    · exact ih z hz
    · obtain rfl := List.mem_singleton.mp hz
      simp [suitable]

private theorem pairLink_no_completion (d h v r : ℕ) {z : Row × ℕ}
    (hz : z∈pairLinkRows d h v r) : suitable z.1=false := by
  unfold pairLinkRows at hz
  rcases List.mem_append.mp hz with hz|hz
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> simp [escapeLink,escapeAnchor,suitable]
  · exact pairLink_stem_even d v r z hz

private def pairLinkLayout (d h r : ℕ) (hd : d+2<h) : Layout where
  floor := h+1
  width := 2+r
  pos := by omega
  atRow v := pairLinkRows d h v r
  len _ _ := pairLinkRows_length _ _ _ _
  bound v hv z hz x hx := by
    simpa only [pairLinkRows_length] using pairLink_bound hd (by omega : h<v) r z hz x hx
  move _ _ b ha av := pairLink_shift hd (by omega) av b r

def EscapeSite.pairLinkCut {d n : ℕ} (s : EscapeSite d n) (r : ℕ) : Pat :=
  s.pre++pairLinkRows d s.h s.v r++[nodeRow s.v (s.v+2+r)]

private theorem pairBlocks_even (d h r v k : ℕ) (hd : d+2<h) {z : Row × ℕ}
    (hz : z∈(pairLinkLayout d h r hd).blocks v k) : suitable z.1=false := by
  induction k with
  | zero => simp [Layout.blocks] at hz
  | succ k ih =>
    rw [Layout.blocks] at hz
    rcases List.mem_append.mp hz with hz|hz
    · exact ih hz
    · exact pairLink_no_completion _ _ _ _ hz

private theorem stable_even_tail {P B : Pat} (S : Stable P)
    (E : ∀ z∈B,suitable z.1=false) : Stable (P++B) := by
  intro Q z hz su
  rcases List.mem_append.mp hz with hz|hz
  · simpa only [List.append_assoc] using S (B++Q) z hz su
  · rw [E z hz] at su
    contradiction

def EscapeSite.pairLinkAdvance {d n : ℕ} (s : EscapeSite d n) (r k : ℕ) : EscapeSite d n where
  pre := s.pre++(pairLinkLayout d s.h r s.dh).blocks s.v k
  h := s.h
  v := s.v+(2+r)*k
  dh := s.dh
  hv := s.hv.trans_le (Nat.le_add_right _ _)
  size := by
    have S := s.size
    have L : ((pairLinkLayout d s.h r s.dh).blocks s.v k).length=(2+r)*k :=
      (pairLinkLayout d s.h r s.dh).blocks_len (a:=s.v) s.hv k
    rw [List.length_append,L]; omega
  stable := stable_even_tail s.stable fun _ hz=>pairBlocks_even _ _ _ _ _ _ hz
  chain := s.chain.append _
  starts := by
    obtain ⟨Q,hQ⟩ := s.starts
    exact ⟨Q++(pairLinkLayout d s.h r s.dh).blocks s.v k,by
      rw [hQ]; rfl⟩

/-- Appending any number of whole link/anchor blocks preserves the
entry ceiling for the recomposed prefix. This does not assume a rank. -/
theorem EscapeSite.pairLinkAdvance_entry_ceiling {d n : ℕ} (s : EscapeSite d n) (r k : ℕ)
    (B : ∀ z∈s.pre, ∀ x∈z.1, x≤s.pre.length+1) :
    ∀ z∈(s.pairLinkAdvance r k).pre, ∀ x∈z.1, x≤(s.pairLinkAdvance r k).pre.length+1 := by
  let L := pairLinkLayout d s.h r s.dh
  have cap (k : ℕ) : ∀ z∈L.blocks s.v k, ∀ x∈z.1, x≤s.v+(2+r)*k := by
    induction k with
    | zero=>simp [Layout.blocks]
    | succ k ih=>
      intro z hz x hx
      rw [Layout.blocks] at hz
      rcases List.mem_append.mp hz with old|new
      · exact (ih z old x hx).trans (by rw [Nat.mul_succ]; omega)
      · have W := L.bound _ (by have a := s.hv; change s.h+1≤s.v+L.width*k; omega) z new x hx
        change x≤s.v+(2+r)*k+(2+r) at W
        simpa only [Nat.mul_succ,Nat.add_assoc] using W
  intro z hz x hx
  have eq := (s.pairLinkAdvance r k).size
  change (s.pairLinkAdvance r k).pre.length+1=s.v+(2+r)*k at eq
  rw [eq]
  change z∈s.pre++L.blocks s.v k at hz
  rcases List.mem_append.mp hz with pre|new
  · exact (B z pre x hx).trans (by rw [s.size]; omega)
  · exact cap k z new x hx

theorem EscapeSite.E_pairLinkCut {d n : ℕ} (s : EscapeSite d n) (r m : ℕ) :
    E (s.pairLinkCut r) m=some
      (s.pre++(pairLinkLayout d s.h r s.dh).blocks s.v (2^m)) :=
  (pairLinkLayout d s.h r s.dh).E_leaf s.size s.hv (by have := s.dh; have := s.hv; omega)
    (s.v+2+r) m

theorem EscapeSite.pairLinkCut_case {d n : ℕ} (s : EscapeSite d n) (r : ℕ) :
    Raw.case (s.pairLinkCut r)=.limit := by
  obtain ⟨Q,hQ⟩ := s.starts
  have nz : 0<(Q++pairLinkRows d s.h s.v r).length := by rw [List.length_append,pairLinkRows_length]; omega
  have v2 : s.v-2+2=s.v := by have := s.dh; have := s.hv; omega
  have N := shifted_successor_output_case (c:=s.v-2) (j:=s.v+2+r) nz
  change Raw.case (([([0,1,2],1)] : Pat)++(Q++pairLinkRows d s.h s.v r)++
    [([0,1,2,s.v-2+2,s.v+2+r,s.v+2+r+1],3)])=.limit at N
  have vz : s.v≠0 := by have := s.hv; omega
  simpa only [EscapeSite.pairLinkCut,hQ,List.cons_append,List.singleton_append,List.nil_append,
    List.append_assoc,nodeRow,if_neg vz,v2] using N

theorem EscapeSite.pairLinkReduce {d n : ℕ} (s : EscapeSite d n) (r m : ℕ) :
    (E (s.pairLinkCut (r+1)) m).bind (moves n) =
      some ((s.pairLinkAdvance (r+1) (2^m-1)).pairLinkCut r) := by
  let J := 2^m-1
  have eq : 2^m=J+1 := by
    have P : 0<(2:ℕ)^m := by positivity
    dsimp [J]
    omega
  let t := s.pairLinkAdvance (r+1) J
  let P := t.pre++pairLinkRows d t.h t.v r
  let j := t.v+2+r
  rw [s.E_pairLinkCut,eq,Option.bind_some,Nat.add_sub_cancel]
  have Cut : s.pre++(pairLinkLayout d s.h (r+1) s.dh).blocks s.v (J+1) =
      P++[([d,d+1,d+2,t.v,j,j+1],3)] := by
    simp only [Layout.blocks,pairLinkLayout,P,t,EscapeSite.pairLinkAdvance,pairLinkRows,
      fixedStemRows,List.append_assoc,j]
    rfl
  rw [Cut]
  change moves n (P++[([d,d+1,d+2,t.v,j,j+1],3)])=some (t.pairLinkCut r)
  have S : Stable P :=
    stable_even_tail t.stable fun _ hz=>pairLink_no_completion _ _ _ _ hz
  have ch : TerminalOwnerChain P d n := t.chain.append _
  have V : t.v≠0 := by have := t.hv; omega
  simpa only [EscapeSite.pairLinkCut,nodeRow,if_neg V,P,j] using
    ch.normalize (a:=t.v) (j:=j) S


theorem EscapeSite.pairLinkBaseStep {d n : ℕ} (s : EscapeSite d n) (m : ℕ) :
    (E (s.pairLinkCut 0) m).bind (moves (n+1))=
      some (s.pairLinkAdvance 0 (2^m-1)).anchorTerminal := by
  let J := 2^m-1
  have eq : 2^m=J+1 := by
    have P : 0<(2:ℕ)^m := by positivity
    dsimp [J]; omega
  let t := s.pairLinkAdvance 0 J
  rw [s.E_pairLinkCut,eq,Option.bind_some,Nat.add_sub_cancel]
  have C : s.pre++(pairLinkLayout d s.h 0 s.dh).blocks s.v (J+1)=t.anchorInput 0 := by
    rw [t.anchorInput_split 0]
    simp only [Layout.blocks,pairLinkLayout,t,EscapeSite.pairLinkAdvance,EscapeSite.anchorPrefix,
      pairLinkRows,templateBlocks,fixedStemRows,List.append_nil,List.append_assoc,Nat.add_zero]
    rfl
  rw [C]
  simpa only [Nat.zero_add,EscapeSite.afterAnchor] using t.moves_anchor_normalized 0

/-- After the finite stem counter is exhausted, the remaining
terminal returns point to the same older external parent, with
a prefix that may contain arbitrarily many replicated blocks. -/
def EscapeSite.pairLinkReturns {d n : ℕ} (s : EscapeSite d n) : ℕ→Set Pat
  | 0=>{p| ∃ m j : ℕ, p=(s.pairLinkAdvance 0 (2^(m+1)-1)).linkReturn (j+1)}
  | r+1=>{p| ∃ m : ℕ, p∈(s.pairLinkAdvance (r+1) (2^(m+1)-1)).pairLinkReturns r}

theorem EscapeSite.pairLinkReturns_parent {d n : ℕ} (s : EscapeSite d n) (r : ℕ)
    {p : Pat} (hp : p∈s.pairLinkReturns r) :
    ∃ j, p.getLast?=some (nodeRow s.h j) := by
  induction r generalizing s with
  | zero =>
    obtain ⟨m,j,rfl⟩ := hp
    let t := s.pairLinkAdvance 0 (2^(m+1)-1)
    use t.v+(2^(j+1)-1)
    simp only [EscapeSite.linkReturn,List.getLast?_append,List.getLast?_singleton,Option.some_or,
      EscapeSite.pairLinkAdvance]
    rfl
  | succ r ih =>
    obtain ⟨m,hm⟩ := hp
    exact ih (s.pairLinkAdvance (r+1) (2^(m+1)-1)) hm

private theorem pairLinkCut_rank {d n : ℕ} (s : EscapeSite d n) (r : ℕ)
    (F : ℕ→Pat) (G : ℕ→ℕ)
    (W : ∀ m, (E (s.pairLinkCut r) (m+1)).bind (moves (G m))=some (F m)) :
    (∃ a, HasRankRaw (s.pairLinkCut r) a) ↔ ∀ m, ∃ a, HasRankRaw (F m) a := by
  classical
  have H := s.pairLinkCut_case r
  have MV (m : ℕ) :
      moves (G m) (s.pre++(pairLinkLayout d s.h r s.dh).blocks s.v (2^(m+1)))=some (F m) := by
    simpa only [s.E_pairLinkCut,Option.bind_some] using W m
  constructor
  · rintro ⟨a,ha⟩ m
    cases ha with
    | zero no | del no _ | succ no _ | trans no _ _ => rw [H] at no; contradiction
    | lim f q _ e rnk =>
      exact ⟨f m,(moves_rank_iff (MV m)).mp
        (Option.some.inj ((e m).symm.trans (s.E_pairLinkCut r (m+1))) ▸ rnk m)⟩
  · intro h
    choose f hf using h
    exact ⟨_,HasRankRaw.lim f _ H (fun m=>s.E_pairLinkCut r (m+1))
      (fun m=>(moves_rank_iff (MV m)).mpr (hf m))⟩

theorem EscapeSite.pairLink_rank_iff_older_returns {d n : ℕ} (s : EscapeSite d n) (r : ℕ) :
    (∃ a, HasRankRaw (s.pairLinkCut r) a) ↔
      ∀ p∈s.pairLinkReturns r, ∃ a, HasRankRaw p a := by
  classical
  induction r generalizing s with
  | zero =>
    rw [pairLinkCut_rank s 0 (fun m=>(s.pairLinkAdvance 0 (2^(m+1)-1)).anchorTerminal) (fun _=>n+1)
      (fun m=>s.pairLinkBaseStep (m+1))]
    constructor
    · rintro h p ⟨m,j,rfl⟩
      obtain ⟨a,ranked⟩ := h m
      obtain ⟨f,fr,_⟩ := (s.pairLinkAdvance 0 (2^(m+1)-1)).linkReturn_rank.mp ranked
      exact ⟨f j,fr j⟩
    · intro h m
      have H (j : ℕ) := h _ ⟨m,j,rfl⟩
      choose f hf using H
      exact ⟨_,(s.pairLinkAdvance 0 (2^(m+1)-1)).linkReturn_rank.mpr ⟨f,hf,rfl⟩⟩
  | succ r ih =>
    rw [pairLinkCut_rank s (r+1) (fun m=>(s.pairLinkAdvance (r+1) (2^(m+1)-1)).pairLinkCut r)
      (fun _=>n) (fun m=>s.pairLinkReduce r (m+1))]
    constructor
    · rintro h p ⟨m,H⟩
      exact (ih _).mp (h m) p H
    · intro h m
      exact (ih _).mpr (fun p hp=>h p ⟨m,hp⟩)

theorem EscapeSite.positive_afterAnchor_factor {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    ∃ t : EscapeSite d n, s.afterAnchor (k+1)=t.advanceAnchor 1 := by
  induction k generalizing s with
  | zero => exact ⟨s,rfl⟩
  | succ k ih => simpa only [EscapeSite.afterAnchor] using ih (s.advanceAnchor (k+1+1))

theorem EscapeSite.advanceAnchor_one_linkReturn {d n : ℕ} (s : EscapeSite d n) (j : ℕ) :
    (s.advanceAnchor 1).linkReturn j=s.pairLinkCut (2^j-1) := by
  simp only [EscapeSite.linkReturn,EscapeSite.linkPrefix,EscapeSite.advanceAnchor,EscapeSite.anchorPrefix,
    EscapeSite.pairLinkCut,pairLinkRows,templateBlocks,templateBlock,templateRows,List.append_nil,
    List.length_nil,Nat.zero_add,Nat.mul_zero,Nat.one_mul,Nat.add_zero,List.cons_append,List.nil_append,
    List.append_assoc]
  rfl

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.pairLink_rank_iff_older_returns
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.advanceAnchor_one_linkReturn

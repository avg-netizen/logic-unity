import LogicUnity.CrossRepo.DotRankWidthFiveReplaySeamEnd
import LogicUnity.CrossRepo.RawValidCompletion

namespace LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.DotRankWidthFiveSeam

private theorem opt_none {α β:Type} {R:α→β→Prop} {x:Option α} {y:Option β}
    (h:OptRel R x y):x=none↔y=none:=by cases h <;> simp

private theorem opt_from_right {α β:Type} {R:α→β→Prop} {x:Option α} {y:β}
    (h:OptRel R x (some y)):∃ a,x=some a ∧ R a y:=by
  cases h with
  | some e => exact ⟨_,rfl,e⟩

private theorem root_case {H A:Pat} (h:base<+:H) (n:ℕ) :
    Raw.case ((H++A)++[rt n])=.successor:=by
  obtain ⟨K,rfl⟩:=h
  simpa [rt,nodeRow,List.append_assoc] using case_node (K++A) 0 n

private theorem node_case {H A:Pat} (h:base<+:H) {z n:ℕ} (z0:0<z) :
    Raw.case ((H++A)++[nd z n])=.limit:=by
  obtain ⟨K,rfl⟩:=h
  simpa only [nd,nodeRow,if_neg z0.ne',List.append_assoc] using case_node (K++A) z n

private theorem pair_kind {H A:Pat} (hH:2≤H.length) (x y n:ℕ) :
    kind ((H++A)++[pr x y n])=.M:=by
  rw [pr,kind_concat (by simp;omega)]
  simp

theorem native_case_same {p h b c d n:ℕ} {H A B:Pat} {s:R}
    (nat:Native p n s) (baseH:base<+:H) (pin:p=H.length+1)
    (p3:3≤p) (hh:h<p) (hb:b<p) (hc:c<p) (hd:d<p)
    (rel:List.Forall₂ (PairRel p h b c d) A B) (at':(H++A).length+1=n):
    Raw.case ((H++A)++[s])=Raw.case ((H++B)++[s]) := by
  cases nat with
  | root => rw [root_case baseH,root_case baseH]
  | node hi lo => rw [node_case baseH (by omega),node_case baseH (by omega)]
  | @pair x y px xy yn =>
    have hH:2≤H.length:=baseH.length_le
    have m:=pair_seam px xy yn
    have q:=Generic.copied_aligned rel m (fun _ _ r=>remap p3 hh hb hc hd m r) hH
      (by change H.length≤y-1;omega)
      (by change y-1-H.length+(n-y)≤A.length;simp only [List.length_append] at at';omega)
    have e:=opt_none q
    change copied ((H++A)++[pr x y n])=none ↔ copied ((H++B)++[pr x y n])=none at e
    have la : ((H++A)++[pr x y n]).length ≠ 2 := by simp;omega
    have lb : ((H++B)++[pr x y n]).length ≠ 2 := by simp;omega
    simp only [Raw.case,if_neg la,if_neg lb]
    by_cases aa:copied ((H++A)++[pr x y n])=none
    · rw [if_pos aa,if_pos (e.mp aa)]
    · have bb : copied ((H++B)++[pr x y n])≠none := fun h=>aa (e.mpr h)
      rw [if_neg aa,if_neg bb,pair_kind hH,pair_kind hH]

/-- Local correspondence at the last row has been converted into
correspondence of every proper raw call, with validity of actual children. -/
theorem native_M_child {p h b c d n:ℕ} {H A B:Pat} {s:R}
    (nat:Native p n s) (baseH:base<+:H) (sH:Stable H) (pin:p=H.length+1)
    (p3:3≤p) (hh:h<p) (hb:b<p) (hc:c<p) (hd:d<p)
    (rel:List.Forall₂ (PairRel p h b c d) A B) (at':(H++A).length+1=n)
    (v:Valid ((H++A)++[s])) (ca:Raw.case ((H++B)++[s])=.M)
    {Q':Pat} (e:M ((H++B)++[s])=some Q') :
    ∃ P', M ((H++A)++[s])=some P' ∧
      Generic.Aligned (PairRel p h b c d) H P' Q' ∧ Valid P' := by
  cases nat with
  | root => rw [root_case baseH] at ca;contradiction
  | node hi lo => rw [node_case baseH (by omega)] at ca;contradiction
  | @pair x y px xy yn =>
    have q:=M_pair_aligned baseH.length_le sH baseH p3 hh hb hc hd rel px xy yn at' (by omega)
    change OptRel _ (M ((H++A)++[pr x y n])) (M ((H++B)++[pr x y n])) at q
    rw [e] at q
    obtain ⟨P',f,a⟩:=opt_from_right q
    exact ⟨P',f,a,M_valid v f⟩

theorem native_E_child {p h b c d n:ℕ} {H A B:Pat} {s:R}
    (nat:Native p n s) (baseH:base<+:H) (pin:p=H.length+1)
    (p3:3≤p) (hh:h<p) (hb:b<p) (hc:c<p) (hd:d<p)
    (rel:List.Forall₂ (PairRel p h b c d) A B) (at':(H++A).length+1=n)
    (v:Valid ((H++A)++[s])) (ca:Raw.case ((H++B)++[s])=.limit)
    {m:ℕ} {Q':Pat} (e:E ((H++B)++[s]) m=some Q') :
    ∃ P', E ((H++A)++[s]) m=some P' ∧
      Generic.Aligned (PairRel p h b c d) H P' Q' ∧ Valid P' := by
  cases nat with
  | root => rw [root_case baseH] at ca;contradiction
  | @node z hi lo =>
    have cP:=node_case (A:=A) baseH (z:=z) (n:=n) (by omega)
    obtain ⟨P',eP,vP⟩:=limit_E_total v cP m
    have align : Generic.Aligned (PairRel p h b c d) H (H++A) (H++B) := ⟨A,B,rfl,rfl,rel⟩
    have eSync:=eiter_typed align baseH.length_le p3 hh hb hc hd hi (by omega) (by omega) m
    change E ((H++A)++[([0,1,2,z,n,n+1],3)]) m=some P' at eP
    change E ((H++B)++[([0,1,2,z,n,n+1],3)]) m=some Q' at e
    rw [E_concat,show fromEnd [0,1,2,z,n,n+1] 3=z from rfl] at eP e
    rw [eP,e] at eSync
    cases eSync with
    | some a => exact ⟨P',by rw [nd,E_concat,show fromEnd [0,1,2,z,n,n+1] 3=z from rfl];exact eP,a,vP⟩
  | @pair x y px xy yn =>
    have hH:2≤H.length:=baseH.length_le
    unfold Raw.case at ca
    rw [if_neg (by simp;omega)] at ca
    split at ca
    · contradiction
    · rw [pair_kind hH] at ca;contradiction

/-- Fixed-seam equivalence of terminal aliases; supplied by the earlier
ladder theorem, independently of the existence of ranks. -/
def LocalEquiv (p h b c d : ℕ) (H : Pat) : Prop :=
  ∀ (A : Pat) (r s : R), EndAt p h b c d ((H++A).length+1) r s →
    Valid ((H++A)++[r]) → Stable (H++A) →
    Valid ((H++A)++[s]) ∧ ∀ α : Ordinal.{0},
      HasRankRaw ((H++A)++[r]) α ↔ HasRankRaw ((H++A)++[s]) α

def Sync (R : Pat→Pat→Prop) (P Q : Pat) : Prop :=
  P=Q ∨ ∃ U,
    (∀ α : Ordinal.{0}, HasRankRaw P α ↔ HasRankRaw U α) ∧
    Raw.case U=Raw.case Q ∧
    (R U.dropLast Q.dropLast ∧ Valid U.dropLast) ∧
    (∀ Q', Raw.case Q=.M → M Q=some Q' → ∃ P',M U=some P' ∧ R P' Q' ∧ Valid P') ∧
    (∀ m Q', Raw.case Q=.limit → E Q m=some Q' → ∃ P',E U m=some P' ∧ R P' Q' ∧ Valid P')

theorem typed_sync {p h b c d:ℕ} {H P Q:Pat}
    (baseH:base<+:H) (sH:Stable H) (pin:p=H.length+1)
    (p3:3≤p) (hh:h<p) (hb:b<p) (hc:c<p) (hd:d<p)
    (loc:LocalEquiv p h b c d H) (rel:Generic.Aligned (PairRel p h b c d) H P Q)
    (v:Valid P) : Sync (Generic.Aligned (PairRel p h b c d) H) P Q := by
  rcases aligned_last rel v with ⟨rfl,rfl⟩|⟨A,B,r,s,rfl,rfl,ab,ends⟩
  · exact .inl rfl
  · have a : Generic.Aligned (PairRel p h b c d) H (H++A) (H++B):=⟨A,B,rfl,rfl,ab⟩
    have st:Stable (H++A):=(aligned_stable sH baseH a).1
    obtain ⟨u,eq⟩:=loc A r s ends v st
    have same:=native_case_same ends.native baseH pin p3 hh hb hc hd ab rfl
    have hH:2≤H.length:=baseH.length_le
    refine .inr ⟨(H++A)++[s],eq,same,?_,?_,?_⟩
    · rw [List.dropLast_concat,List.dropLast_concat]
      exact ⟨a,by simpa only [List.dropLast_concat] using u.dropLast (by simp;omega)⟩
    · intro Q' ca e
      exact native_M_child ends.native baseH sH pin p3 hh hb hc hd ab rfl u ca e
    · intro m Q' ca e
      exact native_E_child ends.native baseH pin p3 hh hb hc hd ab rfl u ca e

#print axioms native_case_same
#print axioms native_M_child
#print axioms native_E_child
#print axioms typed_sync
end LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed

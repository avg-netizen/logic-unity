import LogicUnity.CrossRepo.WideBandOrigin
import LogicUnity.CrossRepo.WideWarmNormalize

/-! The first translated band in the literal construction
has a certified native source, rather than an opaque
starting prefix. -/
namespace LogicUnity.CrossRepo.WideNativeBand

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideBareBandBuild WideBareRibbon WideBandOrigin WideWarmNormalize
open LogicUnity.CrossRepo.WideCompletionRibbon WideWarmRibbon

def nativeBand (P : Pat) (u v b : ℕ) (addr : P.length+1=v) (ulo : 3<u) (uv : u<v)
    (bu : b<u) : Band (P++evenRows [3,b] u v) u v (v+3) := by
  refine ⟨P++[evenRow [3,b] u v 0,evenRow [3,b] u v 1],[evenRow [3,b] u v 2],?_,?_,by simp,?_,?_,?_⟩
  · simp [evenRows,List.range_succ,List.append_assoc]
  · simp
    omega
  · intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp only [evenRow,WideCompletionRibbon.head,List.take_of_length_le (by simp : ([3,b] : List ℕ).length≤2),
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_range',Nat.one_mul] at hx
    unfold WideWarmBottomSource.NamedAt
    rcases hx with h|⟨i,hi,rfl⟩ <;> omega
  · simp [evenRow,WideCompletionRibbon.head,suitable]
  · simp [evenRow,WideCompletionRibbon.head,suitable]

theorem starting_origin {Q : Pat} (K : MixedShape Q) :
    ∃ B : Band K.windowData.older K.renewal.u K.renewal.v K.lastOwner,
      B.rows.length=1 ∧ Nonempty (Origin B) := by
  obtain ⟨P,F,b,addr,low,pre,atF,deep,shape,_⟩ := K.original_link
  let old := nativeBand P K.u K.v b addr K.lo K.uv low
  have high : K.v+2<K.v+3 := by omega
  have next := K.renewal_history.addresses.2
  let N := band_seed F K.u K.v (K.v+3) K.renewal.u K.renewal.v atF K.uv high deep next
  let O := init old pre atF K.lo K.uv high deep next
  have ends : K.lastOwner=K.renewal.v+3 := by
    have h := K.windowData.owner_at
    rw [shape,List.length_append,WideHeadCompletion.evens_length] at h
    simp only [List.length_cons,List.length_nil] at h
    omega
  let Goal (U : Pat) (q : ℕ) : Prop :=
    ∃ B : Band U K.renewal.u K.renewal.v q,B.rows.length=1 ∧ Nonempty (Origin B)
  have start : Goal (F++evens [K.u,K.v,K.v+1] [K.v+2,K.v+3] K.renewal.u K.renewal.v)
      (K.renewal.v+3) := ⟨N,rfl,⟨O⟩⟩
  exact Eq.mp (congrArg₂ Goal shape.symm ends.symm) start

end LogicUnity.CrossRepo.WideNativeBand

#print axioms LogicUnity.CrossRepo.WideNativeBand.starting_origin

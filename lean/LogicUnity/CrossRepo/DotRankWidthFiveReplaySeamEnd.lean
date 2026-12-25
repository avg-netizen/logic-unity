import LogicUnity.CrossRepo.DotRankWidthFiveReplaySeamM
import LogicUnity.CrossRepo.RawValidExpansion

namespace LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed
open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.DotRankWidthFiveSeam

def rt (n:ℕ):R:=([0,1,2,n,n+1],2)
def nd (z n:ℕ):R:=([0,1,2,z,n,n+1],3)
def pr (x y n:ℕ):R:=([x,y,n,n+1],1)
def ndAlias (h b c z n:ℕ):R:=([h,b,c,z,n,n+1],3)
def prAlias (h b c d x y n:ℕ):R:=([h,b,c,d,x,y,n,n+1],4)

inductive Native (p n : ℕ) : R→Prop
  | root : Native p n (rt n)
  | node {z} (hi:p≤z) (lo:z<n) : Native p n (nd z n)
  | pair {x y} (hi:p≤x) (xy:x<y) (yn:y<n) : Native p n (pr x y n)

inductive EndAt (p h b c d n : ℕ) : R→R→Prop
  | root : EndAt p h b c d n (rt n) (rt n)
  | node {z} (hi:p≤z) (lo:z<n) : EndAt p h b c d n (nd z n) (nd z n)
  | pair {x y} (hi:p≤x) (xy:x<y) (yn:y<n) : EndAt p h b c d n (pr x y n) (pr x y n)
  | nodeAlias {z} (hi:p≤z) (lo:z<n) : EndAt p h b c d n (ndAlias h b c z n) (nd z n)
  | pairAlias {x y} (hi:p≤x) (xy:x<y) (yn:y<n) : EndAt p h b c d n (prAlias h b c d x y n) (pr x y n)

private theorem len2 {z:Row} (h:z.length=2) : ∃ a b,z=[a,b] := by
  rcases z with _|⟨a,_|⟨b,z⟩⟩ <;> simp at h
  subst z
  exact ⟨a,b,rfl⟩
private theorem len3 {z:Row} (h:z.length=3) : ∃ a b c,z=[a,b,c] := by
  rcases z with _|⟨a,_|⟨b,_|⟨c,z⟩⟩⟩ <;> simp at h
  subst z
  exact ⟨a,b,c,rfl⟩
private theorem len4 {z:Row} (h:z.length=4) : ∃ a b c d,z=[a,b,c,d] := by
  rcases z with _|⟨a,_|⟨b,_|⟨c,_|⟨d,z⟩⟩⟩⟩ <;> simp at h
  subst z
  exact ⟨a,b,c,d,rfl⟩

theorem EndAt.native {p h b c d n:ℕ} {r s:R} (e:EndAt p h b c d n r s) : Native p n s := by
  cases e with
  | root => exact .root
  | node hi lo => exact .node hi lo
  | pair hi xy yn => exact .pair hi xy yn
  | nodeAlias hi lo => exact .node hi lo
  | pairAlias hi xy yn => exact .pair hi xy yn

theorem PairRel.end_at {p h b c d n:ℕ} {r s:R} (e:PairRel p h b c d r s) (v:RowAt n r) :
    EndAt p h b c d n r s := by
  obtain ⟨sh,z,len,hi,rfl,rfl⟩ := e
  cases sh with
  | root =>
    obtain ⟨a,f,rfl⟩:=len2 len
    have o:=v.own
    have t:=v.next
    change a=n at o
    change f=n+1 at t
    subst a;subst f
    exact .root
  | node =>
    obtain ⟨a,g,f,rfl⟩:=len3 len
    have o:=v.own
    have t:=v.next
    change g=n at o
    change f=n+1 at t
    subst g;subst f
    have ord:=v.increasing
    simp [Shape.leftPrefix,Increasing] at ord
    exact .node (hi a (by simp)) (by omega)
  | pair =>
    obtain ⟨x,y,g,f,rfl⟩:=len4 len
    have o:=v.own
    have t:=v.next
    change g=n at o
    change f=n+1 at t
    subst g;subst f
    have ord:=v.increasing
    simp [Shape.leftPrefix,Increasing] at ord
    exact .pair (hi x (by simp)) (by omega) (by omega)
  | nodeAlias =>
    obtain ⟨a,g,f,rfl⟩:=len3 len
    have o:=v.own
    have t:=v.next
    change g=n at o
    change f=n+1 at t
    subst g;subst f
    have ord:=v.increasing
    simp [Shape.leftPrefix,Increasing] at ord
    exact .nodeAlias (hi a (by simp)) (by omega)
  | pairAlias =>
    obtain ⟨x,y,g,f,rfl⟩:=len4 len
    have o:=v.own
    have t:=v.next
    change g=n at o
    change f=n+1 at t
    subst g;subst f
    have ord:=v.increasing
    simp [Shape.leftPrefix,Increasing] at ord
    exact .pairAlias (hi x (by simp)) (by omega) (by omega)

private theorem rel_last {α β:Type} {rel:α→β→Prop} {A B}
    (h:List.Forall₂ rel A B) :
    (A=[] ∧ B=[]) ∨ ∃ A' B' a b,A=A'++[a] ∧ B=B'++[b] ∧ List.Forall₂ rel A' B' ∧ rel a b := by
  induction h with
  | nil=>exact .inl ⟨rfl,rfl⟩
  | @cons x y xs ys e tail ih =>
    rcases ih with ⟨rfl,rfl⟩ | ⟨A',B',a,b,rfl,rfl,p,q⟩
    · exact .inr ⟨[],[],x,y,rfl,rfl,.nil,e⟩
    · exact .inr ⟨x::A',y::B',a,b,rfl,rfl,.cons e p,q⟩

theorem aligned_last {p h b c d :ℕ} {H P Q:Pat}
    (e:Generic.Aligned (PairRel p h b c d) H P Q) (v:Valid P) :
    (P=H ∧ Q=H) ∨ ∃ A B r s,P=(H++A)++[r] ∧ Q=(H++B)++[s] ∧
      List.Forall₂ (PairRel p h b c d) A B ∧ EndAt p h b c d ((H++A).length+1) r s := by
  obtain ⟨A,B,rfl,rfl,rel⟩:=e
  rcases rel_last rel with ⟨rfl,rfl⟩|⟨A',B',r,s,rfl,rfl,z,rs⟩
  · exact .inl ⟨by simp,by simp⟩
  · have valid : Valid ((H++A')++[r]) := by simpa only [List.append_assoc] using v
    have atR : RowAt ((H++A').length+1) r := by
      have rr := valid.rows (H++A').length (by simp)
      simpa only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] using rr
    exact .inr ⟨A',B',r,s,(List.append_assoc ..).symm,(List.append_assoc ..).symm,z,rs.end_at atR⟩

#print axioms PairRel.end_at
#print axioms aligned_last
end LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed

import LogicUnity.CrossRepo.DotCrossRootJunkRank
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves
open scoped Ordinal

def attach (u v : Word) : Word := u++v.map (sh 3 u.length)

theorem attach_snoc (u v : Word) (p : ℕ) :
    attach u (v++[p])=attach u v++[sh 3 u.length p] := by simp [attach,List.append_assoc]

theorem open_attach (u v : Word) {p : ℕ} (P : 3≤p) (Q : p<v.length+3) (m : ℕ) :
    openAt (attach u v) (p+u.length) m=attach u (openAt v p m) := by
  have T : (attach u v).take (p+u.length-3)=u++(v.take (p-3)).map (sh 3 u.length) := by
    rw [attach,List.take_append,List.take_of_length_le (by omega),List.map_take]
    congr 2
    omega
  have D : (attach u v).drop (p+u.length-3)=(v.drop (p-3)).map (sh 3 u.length) := by
    rw [attach,List.drop_append,List.drop_of_length_le (by omega),List.nil_append,List.map_drop]
    rw [show p+u.length-3-u.length=p-3 by omega]
  unfold openAt
  rw [T,D]
  have B := RawPointerAccessible.blocks_map (c:=3) (p:=p) (d:=u.length) P (v.drop (p-3)) (2^(m+1))
  change blocks (p+u.length) ((v.drop (p-3)).map (sh 3 u.length)) (2^(m+1)) =
    (blocks p (v.drop (p-3)) (2^(m+1))).map (sh 3 u.length) at B
  rw [B,attach,List.map_append,List.append_assoc]

/-- Exact ordinal addition of arbitrary independent colored pointer words,
not only Shell words or ordered forests. The second word may have crossing
pointers into its own junk rows. -/
theorem rank_attach {u v : Word} {a b : O} (A : RankW u a) (B : RankW v b) :
    RankW (attach u v) (a+b) := by
  induction B with
  | empty => simpa [attach] using A
  | @junk v b R IH =>
    rw [attach_snoc,show sh 3 u.length 1=1 from if_pos (by decide)]
    exact .junk IH
  | @root v b R IH =>
    rw [attach_snoc,show sh 3 u.length 0=0 from if_pos (by decide),←add_assoc]
    exact .root IH
  | @lim v p P Q f R IH =>
    rw [attach_snoc,show sh 3 u.length p=p+u.length from if_neg (by omega),Ordinal.add_iSup]
    refine .lim (by omega) (by simp [attach];omega) (fun m=>a+f m) fun m=>?_
    rw [open_attach u v P Q m]
    exact IH m

theorem rank_blocks (w : Word) {a : O} (A : RankW w a) (k : ℕ) :
    RankW (blocks 3 w k) (a*k) := by
  induction k with
  | zero => rw [show blocks 3 w 0=[] from rfl,Nat.cast_zero,mul_zero];exact .empty
  | succ k IH =>
    have L : (blocks 3 w k).length=w.length*k := RawPointerAccessible.blocks_len _ _ _
    have E : attach (blocks 3 w k) w=blocks 3 w (k+1) := by
      rw [attach,L]
      rfl
    rw [←E,Nat.cast_succ,mul_add_one]
    exact rank_attach IH A

theorem rank_times_omega {w : Word} {a : O} (A : RankW w a) (pos : 0<w.length) :
    RankW (w++[3]) (a*ω) := by
  have E (m : ℕ) : openAt w 3 m=blocks 3 w (2^(m+1)) := by simp [openAt]
  have L : (⨆ m : ℕ,a*((2^(m+1):ℕ):O))=a*ω := by
    rw [←iSup_mul_natCast]
    apply le_antisymm
    · exact Ordinal.iSup_le fun m=>Ordinal.le_iSup (fun n : ℕ=>a*(n:O)) (2^(m+1))
    · apply Ordinal.iSup_le
      intro m
      have h : m≤2^(m+1) := by have:=Nat.lt_two_pow_self (n:=m+1);omega
      exact (mul_le_mul_right (by exact_mod_cast h) a).trans (Ordinal.le_iSup (fun n : ℕ=>a*((2^(n+1):ℕ):O)) m)
  rw [←L]
  exact .lim (by decide) (by omega) _ fun m=>E m ▸ rank_blocks w A (2^(m+1))

#print axioms rank_attach
#print axioms rank_blocks
#print axioms rank_times_omega
end LogicUnity.CrossRepo.DotCrossRootJunkWord

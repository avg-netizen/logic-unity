import LogicUnity.CrossRepo.DotRankNCTSix

namespace LogicUnity.CrossRepo.DotRankNCTEndpointChain

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RawTransientClosure
open LogicUnity.CrossRepo.RoadRankA LogicUnity.CrossRepo.RoadRankC
open LogicUnity.CrossRepo.DotRankNCTIterate DotRankNCTSound
open LogicUnity.CrossRepo.DotRankTransientMoveSound DotRankTransientMoveJump
open U3
open scoped Ordinal

private abbrev Rk := Ordinal.{0}

/-- Theta with its final limit row replaced by a transfer marker.
M changes that final marker back to the exact Theta term. -/
def cutTheta (n : ℕ) : U3 := .child .nil (.child .nil (.unit .nil (.tr (trs n))))

theorem top_cutTheta (n : ℕ) : Top (cutTheta n) :=
  .child .nil (.child .nil (Ok.unit Ok.nil (OkF.tr (okF_trs n))))

theorem cutTheta_M (n : ℕ) : M3 (cutTheta n) = theta n := rfl

theorem cutTheta_steps (n : ℕ) : steps3 (cutTheta n) = 1 := rfl

theorem cutTheta_val (n : ℕ) : t3 (cutTheta n) = t3 (theta n) := by
  have S : steps3 (cutTheta n) ≠ 0 := by rw [cutTheta_steps]; decide
  exact (cutTheta_M n ▸ t3_M3 (top_cutTheta n) S).symm

theorem space_trs (n : ℕ) : size3 (trs n) = n := by
  induction n with
  | zero => rfl
  | succ n I => simp [trs,size3,I]

theorem enc_trs_initial (n a u v i : ℕ) :
    enc3 (trs (n+1)) a u v i = [([u,v,a,i,i+1],2)] ++ enc3 (trs n) a u v (i+1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n I =>
    change enc3 (trs (n+1)) a u v i ++
      [([u,v,a,i+size3 (trs (n+1)),i+size3 (trs (n+1))+1],2)] =
      [([u,v,a,i,i+1],2)] ++ (enc3 (trs n) a u v (i+1) ++
      [([u,v,a,i+1+size3 (trs n),i+1+size3 (trs n)+1],2)])
    rw [I,space_trs,space_trs,List.append_assoc]
    have E : i+(n+1) = i+1+n := by omega
    rw [E]

def transferHead (j q : ℕ) : Pat :=
  tail j q ++ [nodeRow q (q+6),nodeRow (q+6) (q+7),
    ([q+6,q+7,q+8,q+9],1),([q+6,q+7,q+8,q+9,q+10],2)]

def transferUnit (_j q : ℕ) : Pat := [([q+6,q+7,q+8,q+10,q+11],2)]

theorem enc_trs_copies (n j q : ℕ) :
    enc3 (trs n) (q+8) (q+6) (q+7) (q+10) =
      copies (q+10) (transferUnit j q) n := by
  induction n with
  | zero => rfl
  | succ n IH =>
    change enc3 (trs n) (q+8) (q+6) (q+7) (q+10) ++
      [([q+6,q+7,q+8,q+10+size3 (trs n),q+10+size3 (trs n)+1],2)] = _
    rw [space_trs,IH,copies]
    have L₀ : sh (q+10) n (q+6) = q+6 := if_pos (by omega)
    have L₁ : sh (q+10) n (q+7) = q+7 := if_pos (by omega)
    have L₂ : sh (q+10) n (q+8) = q+8 := if_pos (by omega)
    have L₃ : sh (q+10) n (q+10) = q+10+n := if_neg (by omega)
    have L₄ : sh (q+10) n (q+11) = q+10+n+1 := by unfold sh; rw [if_neg (by omega)]; omega
    simp [transferUnit,mapRow,L₀,L₁,L₂,L₃,L₄]

noncomputable def transferOp (n : ℕ) : TailOp :=
  nctOp (cutTheta n) (iter (t3 (cutTheta n)))

/-- All finite initial segments of the cofinal chain are literally the
same head followed by repeated copies of one five-entry transfer row. -/
theorem transfer_rows (n j q : ℕ) :
    (transferOp n).rows j q = transferHead j q ++ copies (q+10) (transferUnit j q) n := by
  simp only [transferOp,nctOp,cutTheta,enc3,size3,List.nil_append]
  simp only [transferHead,List.append_assoc]
  rw [←enc_trs_copies n j q]
  have T := enc_trs_initial n (q+8) (q+6) (q+7) (q+9)
  have I : q+9+1 = q+10 := by omega
  simp only [I,List.singleton_append] at T
  change tail j q ++ (nodeRow q (q+6) :: nodeRow (q+6) (q+6+1) ::
    ([q+6,q+6+1,q+6+1+1,q+6+1+1+1],1) ::
      enc3 (trs (n+1)) (q+6+1+1) (q+6) (q+6+1) (q+6+1+1+1)) = _
  simp only [show q+6+1 = q+7 by omega,show q+7+1 = q+8 by omega,show q+8+1 = q+9 by omega,T]
  rfl

theorem transfer_idx_strict (n : ℕ) : t3 (cutTheta n) < t3 (cutTheta (n+1)) := by
  rw [cutTheta_val,cutTheta_val,t3_theta,t3_theta]
  have H : (n : Rk)+1 < ((n+1 : ℕ) : Rk)+1 := by
    rw [Nat.cast_succ]
    exact lt_add_one _
  have F := veblen_veblen_of_lt H (0 : Rk)
  rw [←F]
  exact veblen_lt_veblen_iff_right.2 veblen_pos

theorem transfer_chain : TailOp.Chain transferOp transferHead transferUnit 10 1 where
  sound n := nct_sound (top_cutTheta n)
  headLen _ _ := rfl
  unitLen _ _ := rfl
  pos := by decide
  rows n j q _ _ := transfer_rows n j q
  nested {T F} J n x := iter_fixed_of_lt J.normal (transfer_idx_strict n) x

/-- A single literal limit node over the transfer-row chain. -/
noncomputable def endpoint : TailOp :=
  TailOp.limit transferOp transferHead transferUnit 10 1

theorem endpoint_sound : endpoint.Sound := transfer_chain.limit_sound

theorem endpoint_on {T : ℕ → Pat} {G : Rk → Rk} (J : Jumps T G) :
    endpoint.on G = iter (veblen ω 0) G := by
  have L (n : ℕ) : t3 (cutTheta n) < veblen ω 0 := t3_lt_phiOmega (top_cutTheta n).ok
  have S : (⨆ n : ℕ, t3 (cutTheta n)) = veblen ω 0 := by
    simp_rw [cutTheta_val,t3_theta]
    exact iSup_veblen_succ
  have C (β : Rk) (B : β < veblen ω 0) : ∃ n, β < t3 (cutTheta n) := by
    rw [←S] at B
    exact Ordinal.lt_iSup_iff.mp B
  exact (iter_lim_general J.normal L C).symm

#print axioms transfer_rows
#print axioms transfer_chain
#print axioms endpoint_sound
#print axioms endpoint_on
end LogicUnity.CrossRepo.DotRankNCTEndpointChain

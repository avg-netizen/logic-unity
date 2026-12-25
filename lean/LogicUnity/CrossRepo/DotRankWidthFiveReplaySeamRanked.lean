import LogicUnity.CrossRepo.DotRankWidthFiveReplaySeamLadder
import LogicUnity.CrossRepo.RawFrozenSuffixRank

namespace LogicUnity.CrossRepo.DotRankWidthFiveReplay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawPairEncoding RawPairWords
open RawFrozenSuffixCopy RawTransientClosure RawMacroLeaves RawPrefixRelativeRank
open DotRankWidthFiveSeam.Typed

private theorem allowed_snoc {w:Word} {l:L} (a:Allowed w) (b:AllowedL (w.length+3) l) :
    Allowed (w++[l]) := by
  intro j fit
  by_cases old:j<w.length
  · rw [List.getElem_append_left old]
    exact a j old
  · have e:j=w.length:=by simp at fit;omega
    subst j
    simpa only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] using b

private theorem native_unlift {p n k:ℕ} {H:Pat} {s:Row×ℕ}
    (q:Native p n s) (hH:2≤H.length) (pin:p=H.length+1) (at':n=H.length+k+1):
    ∃ l:L,AllowedL (k+3) l ∧ mapRow (sh 3 (H.length-2)) (rowOf l (k+3))=s := by
  cases q with
  | root =>
    refine ⟨.root,trivial,?_⟩
    simp [mapRow,rowOf,rt,sh,show ¬k+3+1<3 by omega]
    omega
  | @node z hi lo =>
    let x:=z-(H.length-2)
    have x3:3≤x:=by dsimp [x];omega
    have xk:x<k+3:=by dsimp [x];omega
    refine ⟨.ptr x,⟨x3,xk⟩,?_⟩
    simp [mapRow,rowOf,nd,sh,show ¬k+3+1<3 by omega,show ¬x<3 by omega]
    dsimp [x];omega
  | @pair x y px xy yn =>
    let a:=x-(H.length-2)
    let b:=y-(H.length-2)
    have a3:3≤a:=by dsimp [a];omega
    have ab:a<b:=by dsimp [a,b];omega
    have bk:b<k+3:=by dsimp [b];omega
    refine ⟨.pair a b,⟨a3,ab,bk⟩,?_⟩
    simp [mapRow,rowOf,pr,sh,show ¬k+3+1<3 by omega,show ¬a<3 by omega,show ¬b<3 by omega]
    dsimp [a,b];omega

private theorem word_isolated {w:Word} (ok:Allowed w) : Isolated (rows 3 w) := by
  intro r mem
  obtain ⟨j,fit,rfl⟩:=mem_rows mem
  have e:=ok j fit
  cases h:w[j] with
  | root =>
    rw [rowOf]
    exact .root rfl (by simp [High];omega)
  | ptr z =>
    rw [h] at e
    change 3≤z ∧ z<j+3 at e
    rw [rowOf]
    exact .node rfl (by simp [High];omega)
  | pair x y =>
    rw [h] at e
    change 3≤x ∧ x<y ∧ y<j+3 at e
    rw [rowOf]
    exact .high (by simp [High];omega)

/-- The normalized suffix belongs to the existing, unconditionally
ranked three-letter language after lowering its dynamic addresses. -/
theorem normalized_word {p h b c d:ℕ} {H P Q:Pat}
    (hH:2≤H.length) (pin:p=H.length+1)
    (rel:DotRankWidthFiveSeam.Generic.Aligned (PairRel p h b c d) H P Q)
    (valid:Valid P) :
    ∃ w:Word,Allowed w ∧ Q=inflate H (rows 3 w) := by
  suffices haux:∀ k (P Q:Pat),P.length=k →
    DotRankWidthFiveSeam.Generic.Aligned (PairRel p h b c d) H P Q →
    Valid P → ∃ w:Word,Allowed w ∧ Q=inflate H (rows 3 w) from haux _ _ _ rfl rel valid
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro P Q size rel valid
    rcases aligned_last rel valid with ⟨rfl,rfl⟩|⟨A,B,r,s,rfl,rfl,ab,ends⟩
    · exact ⟨[],by simp [Allowed],by simp [inflate,Lift,rows]⟩
    · have pref:Valid (H++A):=by
        simpa only [List.dropLast_concat] using valid.dropLast (by simp;omega)
      have al:DotRankWidthFiveSeam.Generic.Aligned (PairRel p h b c d) H (H++A) (H++B):=
        ⟨A,B,rfl,rfl,ab⟩
      obtain ⟨w,ok,out⟩:=ih (H++A).length (by simp only [List.length_append,List.length_singleton] at size ⊢;omega) (H++A) (H++B) rfl al pref
      have lB:B.length=w.length:=by
        have e:=congrArg List.length out
        simp [inflate,Lift,rows_len] at e
        omega
      have lA:=ab.length_eq
      have at':(H++A).length+1=H.length+w.length+1:=by simp;omega
      obtain ⟨l,okl,wr⟩:=native_unlift ends.native hH pin at'
      refine ⟨w++[l],allowed_snoc ok okl,?_⟩
      rw [rows_append]
      change H++B++[s]=inflate H (rows 3 w++[rowOf l (3+w.length)])
      rw [show 3+w.length=w.length+3 by omega,inflate_snoc,wr,←out]

/-- FIXED-SEAM RANK EXISTENCE: every valid typed decorated extension of
a ranked stable header ladder is ranked, at arbitrary tail length. -/
theorem ladder_decorated_ranked {H P Q:Pat} {u:Header} {p:ℕ} {β:Ordinal.{0}}
    (q:Ladder H u) (vH:Valid H) (sH:Stable H) (rankH:HasRankRaw H β)
    (pin:p=H.length+1) (uh:u.h<p) (up:u.d<p)
    (rel:DotRankWidthFiveSeam.Generic.Aligned (PairRel p u.h u.b u.c u.d) H P Q)
    (valid:Valid P) :
    ∃ (w:Word) (α:Ordinal.{0}), Allowed w ∧
      HasRankRaw (encode w) α ∧ HasRankRaw P (β+α) := by
  have hH:=vH.base_len
  have p3:3≤p:=by omega
  obtain ⟨w,ok,out⟩:=normalized_word hH pin rel valid
  obtain ⟨α,hr⟩:=pair_patterns_ranked w ok
  have gain:=attach_suffix_rank vH sH hr rfl (encode_valid ok) (word_isolated ok)
  have rq:HasRankRaw Q (β+α):=out.symm ▸ gain.attach rankH
  exact ⟨w,α,ok,hr,ladder_rank_from_normalized q vH.starts sH pin p3 uh up rel valid rq⟩

#print axioms normalized_word
#print axioms ladder_decorated_ranked
end LogicUnity.CrossRepo.DotRankWidthFiveReplay

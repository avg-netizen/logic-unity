import LogicUnity.Lanes.AstraA2.Prefix
import LogicUnity.Lanes.AstraA.Saturation
import LogicUnity.Lanes.AstraA.CopyChild

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA

/-- Attach an independent U5 forest after the current prefix. -/
def graft (P : Pat) (x : U5) := P ++ enc5 x 0 0 0 (P.length+1)

theorem stable_graft {R : Pat} {x : U5} (hp : Stable (base ++ R)) (hx : Top5 x) :
    Stable (graft (base ++ R) x) := by
  intro tail r hr hsu
  rcases List.mem_append.mp hr with hr | hr
  · unfold graft
    rw [List.append_assoc]
    exact hp _ r hr hsu
  · exact (triv_enc5 x).1 hx.ok R tail 0 0 _ rfl (by omega) r hr hsu

private theorem copied_graft {P : Pat} (hlen : 2 ≤ P.length) {x : U5}
    (ht : Top5 x) (hs : steps5 x ≠ 0) :
    copied (graft P x) = some (graft P (M5 x)) := by
  cases ht with
  | nil => exact absurd rfl hs
  | @child i k _ hk =>
    let j := P.length+1+size5 i
    have split (z : U5) : graft P (.child i z) =
        (graft P i ++ [nodeRow 0 j]) ++ enc5 z j 0 0 (j+1) := by
      simp [graft,enc5,j,List.append_assoc]
    change copied (graft P (.child i k)) = some (graft P (.child i (M5 k)))
    rw [split,split]
    apply (copied_enc5 k).2.2 hk hs
    · simp [graft,j,length_enc5]; omega
    · dsimp [j]; omega
    · omega

private theorem transient_graft {R : Pat} {x : U5} (ht : Top5 x) (hs : steps5 x ≠ 0) :
    Raw.case (graft (base ++ R) x) = .M := by
  let P := base ++ R
  have hl : 2 ≤ P.length := by simp [P,base]
  have cp := copied_graft hl ht hs
  cases ht with
  | nil => exact absurd rfl hs
  | @child i k _ hk =>
    cases hk with
    | nil => exact absurd rfl hs
    | @child j z _ hz =>
      let a := P.length+1+size5 i
      let b := a+1+size5 j
      obtain ⟨X,t,l,he,hhead⟩ := (enc5_last_trans z).1 ((wf5_ok z).1 hz) hs b a (b+1)
        (by dsimp [b,a]; omega) (by dsimp [a]; omega) (by omega)
      let pre := P ++ (enc5 i 0 0 0 (P.length+1) ++ nodeRow 0 a ::
        (enc5 j a 0 0 (a+1) ++ nodeRow a b :: X))
      have e : graft P (.child i (.child j z)) = pre ++ [(t,l)] := by
        simp [graft,pre,enc5,a,b,List.append_assoc] at he ⊢
        rw [he]
      change Raw.case (graft P _) = _
      unfold Raw.case
      rw [if_neg (show (graft P _).length ≠ 2 by rw [e]; simp [pre]; omega),cp,if_neg (Option.some_ne_none _),e,
        kind_concat (by simp [pre]; omega),if_neg (fun h => hhead h.1),if_neg (fun h => hhead h.1)]

theorem rank_graft {R : Pat} {α : O} (hp : Stable (base ++ R))
    (hr : HasRankRaw (base ++ R) α) {x : U5} (hx : Top5 x) :
    HasRankRaw (graft (base ++ R) x) (α + t5 x) := by
  let P := base ++ R
  have hl : 2 ≤ P.length := by simp [P,base]
  suffices H : ∀ {z : U5} {β : O}, HasRankU5 z β → Top5 z → HasRankRaw (graft P z) (α+β) from
    H (theorem_J5 hx.ok) hx
  intro z β h
  induction h with
  | nil => intro _; simpa [graft,enc5] using hr
  | @succ i β _ ih =>
    intro ht
    cases ht with
    | child hi _ =>
      have e : graft P (.child i .nil) = graft P i ++ [nodeRow 0 (P.length+1+size5 i)] := by
        simp [graft,enc5,List.append_assoc]
      rw [e,← add_assoc]
      apply HasRankRaw.succ
      · change Raw.case (((base ++ R) ++ _) ++ _) = _
        rw [List.append_assoc base R,case_node]; rfl
      · simpa using ih hi
  | @trans x β hs _ ih =>
    intro ht
    have ht' := top5_M5 ht
    apply HasRankRaw.trans (transient_graft ht hs) _ (ih ht')
    apply M_of_triv (copied_graft hl ht hs)
    intro r hm hsu
    simpa using stable_graft hp ht' [] r hm hsu
  | @lim x lim f _ ih =>
    intro ht
    rw [(isNormal_add_right α).map_iSup Ordinal.bddAbove_of_small]
    apply HasRankRaw.lim _ (fun m => graft P (E5 (m+1) x))
    · obtain ⟨X,q,j,hq,e⟩ := enc5_last_lim x (Or.inl ht.ok) lim 0 0 0 (P.length+1) (by omega)
      unfold graft
      rw [e,← List.append_assoc]
      change Raw.case (((base ++ R) ++ X) ++ _) = _
      rw [List.append_assoc base R,case_node,if_neg hq.ne']
    · intro m
      exact E_enc5 _ x (Or.inl ht.ok) lim _ _ _ _ _ rfl (by omega) (by omega) (by omega) (by omega)
    · exact fun m => ih m (top5_E5 _ ht)

end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.rank_graft

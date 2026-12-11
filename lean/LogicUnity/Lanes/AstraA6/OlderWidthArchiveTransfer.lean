import LogicUnity.Lanes.AstraA6.OlderWidthArchivedCore

/-! A literal final mixed-stem copy records its immediately earlier
width anchor and the same mixed word; no chart length is treated as
a descending measure. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def EscapeSite.FinalWidthAnchorCore {d n : ℕ} (s : EscapeSite d n) : Prop :=
  ∃ C : WidthAnchorRun d n, s.h=C.cut ∧ s.pre=C.input 1 ∧ C.HasArchivedCore

theorem EscapeSite.FinalWidthAnchorCore.anchor {d n : ℕ} {s : EscapeSite d n}
    (A : s.FinalWidthAnchorCore) : s.FinalWidthAnchor := by
  obtain ⟨C,h,p,_⟩ := A
  have e : s=C.anchorSite := EscapeSite.ext_pre_h (s:=s) (t:=C.anchorSite) p h
  exact e.symm ▸ C.anchorSite_finalWidthAnchor

theorem EscapeSite.FinalWidthAnchor.v_succ {d n : ℕ} {s : EscapeSite d n}
    (A : s.FinalWidthAnchor) : s.v=s.h+1 := by
  obtain ⟨u,T,h,p,_,_⟩ := A
  have v := s.size
  have uL := u.size
  rw [p,List.length_append,List.length_append,u.widthAnchorBody_length,List.length_singleton] at v
  omega

def EscapeSite.widthCorePayload {d n : ℕ} (s : EscapeSite d n) (w : List ℕ) (k : ℕ) : Pat :=
  mixedPairRows d s.h s.v w++fixedStemRows [d,d+1,d+2,s.h] 3
    (s.v+pairWordWidth w) (k+1)

theorem EscapeSite.finalWidthArchive_core {d n : ℕ} {s t : EscapeSite d n}
    (A : s.FinalWidthAnchor) (w : List ℕ) (k : ℕ)
    (H : s.FinalWidthArchive t (s.widthCorePayload w k)) : t.FinalWidthAnchorCore := by
  obtain ⟨u,V,e,ha,ht,pre,ev,bv,et,bt⟩ := H
  let a := s.h+e
  let T := s.widthCorePayload w k
  let W := V++[escapeAnchor u.h u.v a]++T.map (mapRow (sh s.h e))
  have vc : s.v=s.h+1 := A.v_succ
  have shift : T.map (mapRow (sh s.h e))=
      mixedPairRows d a (a+1) w++
        fixedStemRows [d,d+1,d+2,a] 3 (a+1+pairWordWidth w) (k+1) := by
    have hv := s.hv
    rw [show T=s.widthCorePayload w k from rfl,EscapeSite.widthCorePayload,List.map_append,
      mixedPairRows_shift_at_owner,shifted_older_stems s.dh (by omega)]
    simp only [a,vc,show s.h+1+e=s.h+e+1 by omega,
      show s.h+1+pairWordWidth w+e=s.h+e+1+pairWordWidth w by omega]
  let C : WidthAnchorRun d n := ⟨u,W,et,ht ▸ bt⟩
  let D : WidthAnchorRun d n := ⟨u,V,ev,ha ▸ bv⟩
  have he : t.h=C.cut := ht
  have hD : a=D.cut := ha
  refine ⟨C,he,?_,D,w,k,rfl,?_⟩
  · change t.pre=C.input (0+1)
    rw [C.input_succ,pre,he]
    simp [C,W,a,T,WidthAnchorRun.input,WidthAnchorRun.body,WidthAnchorRun.anchors,templateBlocks,List.append_assoc]
  · change W=D.archivedCoreTail w k
    rw [WidthAnchorRun.archivedCoreTail,←hD]
    simp only [W,D,shift,List.append_assoc]

theorem EscapeSite.finalWidthAnchorCore_rank_iff_archived_limits {d n : ℕ}
    (s : EscapeSite d n) (A : s.FinalWidthAnchorCore) :
    ∃ q : ℕ→Pat,
      (∀ m, (∃ (t : EscapeSite d n) (w : List ℕ) (k : ℕ), t.FinalWidthAnchor ∧
          q m=(t.walkPairWord w).olderStemCut k) ∧
        (E (s.olderStemCut 0) (m+1)).bind (moves (2^(m+1)+n))=some (q m)) ∧
      ((∃ α, HasRankRaw (s.olderStemCut 0) α) ↔ ∀ m, ∃ α, HasRankRaw (q m) α) := by
  classical
  obtain ⟨C,h,p,A⟩ := A
  have J (m : ℕ) : ∃ q, (∃ (t : EscapeSite d n) (w : List ℕ) (k : ℕ), t.FinalWidthAnchor ∧
      q=(t.walkPairWord w).olderStemCut k) ∧
      moves (2^(m+1)+n) (C.input (2^(m+1)))=some q := by
    let D := C.after (2^(m+1))
    obtain ⟨V,w,k,site,tail⟩ := C.after_archived_core (2^(m+1)) A
    refine ⟨_,⟨V.anchorSite,w,k,V.anchorSite_finalWidthAnchor,rfl⟩,?_⟩
    exact moves_append_checked (C.moves_after (2^(m+1))) (D.archived_core_normalizes V site w k tail)
  choose q H using J
  have e (m : ℕ) := C.copy_factor s h p (m+1)
  refine ⟨q,fun m=>⟨(H m).1,by rw [e m,Option.bind_some,(H m).2]⟩,?_⟩
  constructor
  · rintro ⟨a,rank⟩ m
    obtain ⟨b,_,r⟩ := below_E m (s.olderStemCut_case 0) (e m) rank
    exact ⟨b,(moves_rank_iff (H m).2).mp r⟩
  · intro all
    choose a ranks using all
    exact ⟨_,HasRankRaw.lim a (fun m=>C.input (2^(m+1))) (s.olderStemCut_case 0) e
      (fun m=>(moves_rank_iff (H m).2).mpr (ranks m))⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.finalWidthAnchorCore_rank_iff_archived_limits

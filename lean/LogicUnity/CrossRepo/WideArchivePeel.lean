import LogicUnity.CrossRepo.WideArchiveTransport
import LogicUnity.CrossRepo.WideRereadStep

/-! Strip the complete finite run of archived warm cells.
No extra outer E is used when a cell is reactivated. -/
namespace LogicUnity.CrossRepo.WideArchivePeel

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareExit WideBareRibbon WideWarmReread WideRereadStep WideRibbonPrefix
open LogicUnity.CrossRepo.WidePackedWarmStep WidePackedChildStep WidePackedWord WideWarmArchiveRun
open LogicUnity.CrossRepo.WideLastWarmClone WideLastXArchive WideArchiveTransport WideBandOrigin
open LogicUnity.CrossRepo.WideWarmExit WideNormalizationTrace WideBareX WideRenewedBottom
open LogicUnity.CrossRepo.WideRereadCollar WideXDrain

theorem peel {P : Pat} {k r d n : ℕ} {hasX : Bool} (H : HeadExit P) (even : k=2*r)
    (O : Origin H.band) (T : WarmTail H.earlier H.u H.v H.parent k d)
    (rest : WarmStack H.u H.v k d T.prefixRows T.owner n hasX) :
    ∃ (Q : Pat) (G : HeadExit Q),Nonempty (Origin G.band) ∧ Nonempty (WarmStack G.u G.v k (d+1) G.earlier G.parent n hasX) ∧
      G.band.rows.length+T.window.length=H.band.rows.length ∧
      (∀ α : Ordinal.{0},HasRankRaw P α ↔ HasRankRaw Q α) := by
  let F : WarmHeadExit P k := ⟨H,d,T⟩
  let R := translate F
  let S := ReadTail.asOpened R
  have one : S.packed.word=[]++[0] := R.single
  have pre0 : T.prefixRows<+:H.earlier := ⟨T.window,T.split.symm⟩
  have pre1 := pre0.trans H.retained
  have moved := copyRun H T.band pre1 (T.before.trans H.beforeAnchor) rest
  change Nonempty (WarmStack H.anchor H.site k (d+1) R.prefixRows R.owner n hasX) at moved
  obtain ⟨C,J,h,b,_,none,_,run,_,hu,hv,hp,retains⟩ :=
    WidePackedWarmStep.Opened.warm_step S [] r even one
  let G := from_warm S J R.band hu hv hp retains
  have length : G.band.rows.length=R.owner-(H.site+2) := by
    have l : C.v+2+G.band.rows.length=C.parent := G.band.endAt
    change C.v=H.site at hv
    change C.parent=R.owner at hp
    omega
  let mapped := O.copyPrefix T.band pre0 T.packing.before (T.before.trans H.beforeAnchor)
  have newO : Origin R.band := mapped.extend R.band (show R.prefixRows<+:R.prefixRows from ⟨[],by simp⟩)
  refine ⟨J.window.older,G,?_,?_,?_,?_⟩
  · have old : ∃ B : Band R.prefixRows C.u C.v C.parent,Nonempty (Origin B) := by
      rw [hu,hv,hp]
      exact ⟨R.band,⟨newO⟩⟩
    obtain ⟨B,⟨link⟩⟩ := old
    exact ⟨link.extend G.band (show R.prefixRows<+:R.prefixRows from ⟨[],by simp⟩)⟩
  · change Nonempty (WarmStack C.u C.v k (d+1) R.prefixRows C.parent n hasX)
    rw [hu,hv,hp]
    exact moved
  · rw [length]
    change R.owner-(H.site+2)+T.window.length=H.band.rows.length
    have e : R.owner-(H.site+2)=T.band.rows.length := R.prefixLength
    rw [e,compare_bands H.band T.band T.split,List.length_append]
  · intro α
    have e : S.pattern=H.read := R.shape.symm
    exact H.rank_iff.trans ((e ▸ run).rank_iff.trans
      (mixed_bare_rank J.window h J.older b J.packing none α))

theorem face {P : Pat} {u v p k d : ℕ} (T : WarmTail P u v p k d) :
    T.window.length=3*k+7 := by
  rw [T.packing.length_eq,T.single]
  simp [WidePacketWord.span,WidePacketWord.width]
  omega

theorem castEndX_word {P : Pat} {u v p k d d' : ℕ} (X : EndX P u v p k d) (h : d=d') :
    (Eq.mp (congrArg (EndX P u v p k) h) X).packing.word=X.packing.word := by
  cases h
  rfl

theorem peel_to_collar {k r : ℕ} (even : k=2*r) :
    ∀ (n : ℕ) {P : Pat} (H : HeadExit P) {d : ℕ},
      Origin H.band → WarmRun H.u H.v k d H.earlier H.parent n →
    ∃ (Q : Pat) (G : HeadExit Q) (D : EndX G.earlier G.u G.v G.parent k (d+n)),
      Nonempty (Origin G.band) ∧ D.packing.word=[0] ∧ G.band.rows.length+(3*k+7)*n=H.band.rows.length ∧
      (∀ α : Ordinal.{0},HasRankRaw P α ↔ HasRankRaw Q α) := by
  intro n
  induction n with
  | zero =>
    intro P H d O A
    cases A with
    | collar _ X one => exact ⟨P,H,X,⟨O⟩,one,by simp,fun _=>Iff.rfl⟩
  | succ n ih =>
    intro P H d O A
    cases A with
    | snoc T rest =>
      obtain ⟨Q,G,⟨O'⟩,⟨U⟩,len,rank⟩ := peel H even O T rest
      obtain ⟨Z,J,X,link,one,sl,tail⟩ := ih G O' U
      have rel : d+1+n=d+(n+1) := by omega
      let typed : EndX J.earlier J.u J.v J.parent k (d+(n+1)) :=
        Eq.mp (congrArg (EndX J.earlier J.u J.v J.parent k) rel) X
      have word : typed.packing.word=[0] := (castEndX_word X rel).trans one
      refine ⟨Z,J,typed,link,word,?_,fun a=>(rank a).trans (tail a)⟩
      rw [face T] at len
      rw [Nat.mul_succ]
      omega

theorem peel_to_seed {k r : ℕ} (even : k=2*r) :
    ∀ (n : ℕ) {P : Pat} (H : HeadExit P) {d : ℕ},
      Origin H.band → SeedRun H.u H.v k d H.earlier H.parent n →
    ∃ (Q : Pat) (G : HeadExit Q), ∃ L : WideRibbonSeedLink.SeedLink G,
      G.band.rows.length+(3*k+7)*n=H.band.rows.length ∧
      (∀ α : Ordinal.{0},HasRankRaw P α ↔ HasRankRaw L.reread α) := by
  intro n
  induction n with
  | zero =>
    intro P H d O A
    cases A with
    | seed B one =>
      have e := (split_payload (W:=[]) B H.band (by simp)).2
      have h : H.band.rows.length=1 := by simpa only [e,List.append_nil] using one
      exact ⟨P,H,O.toLink h,by simp,fun _=>(O.toLink h).rank_iff⟩
  | succ n ih =>
    intro P H d O A
    cases A with
    | snoc T rest =>
      obtain ⟨Q,G,⟨O'⟩,⟨U⟩,len,rank⟩ := peel H even O T rest
      obtain ⟨Z,J,L,sl,tail⟩ := ih G O' U
      refine ⟨Z,J,L,?_,fun a=>(rank a).trans (tail a)⟩
      rw [face T] at len
      rw [Nat.mul_succ]
      omega

end LogicUnity.CrossRepo.WideArchivePeel

#print axioms LogicUnity.CrossRepo.WideArchivePeel.peel_to_collar

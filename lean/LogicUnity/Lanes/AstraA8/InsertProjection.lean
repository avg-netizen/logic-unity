import LogicUnity.Lanes.AstraA8.BeforeInsert

/-! Projection at a fixed insertion. A high call can only obstruct
projection when its copy straddles the whole insertion. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}

def Crosses (k : ℕ) (t : R) :=
  src t≤k ∧ (hd t<3 ∨ k<cutHi t)

def placed (K : Pat) (p d : ℕ) (V : Pat) := K++V.map (mapRow (sh p d))

theorem project_call (v : Valid (H++B++[t])) (cl : Clean (H++B++[t]))
    (sub : H<+:K) (lo : 3≤p) (eq : H.length+1=p) (len : K.length=H.length+d)
    (s : Six (placed K p d B++[mapRow (sh p d) t]))
    (safe : ¬Crosses H.length t)
    (go : StepR rawStep Q (placed K p d B++[mapRow (sh p d) t])) :
    Q=placed K p d B ∨
    ∃ D, Q=placed K p d D ∧ StepR rawStep (H++D) (H++B++[t]) := by
  let f := sh p d
  have F : Ren H.length K.length (fun _=>True) f := by
    rw [len,show H.length=p-1 by omega]
    exact shift_ren lo _
  have u := rowAt_last v
  have w := s.1
  have nice := cl t (by simp) (by rw [u.own,List.length_append];omega)
  have sup : OnRows (fun _=>True) (B++[t]) := fun _ _ _ _=>trivial
  obtain ⟨k,hk⟩ := go
  rcases nice with ⟨i,j,rfl⟩|⟨a,i,j,pos,rfl⟩|⟨hi,_⟩
  · exact (safe ⟨show 2≤H.length by omega,.inl (by change 0<3;decide)⟩).elim
  · have l : H.length<a := lt_of_not_ge fun b=>safe ⟨b,.inl (by change 0<3;decide)⟩
    have nt : mapRow f (([0,1,2,a,i,j] : Row),3)=([0,1,2,f a,f i,f j],3) := by
      simp [mapRow,F.fix]
    unfold placed at w hk
    change Valid (K++B.map (mapRow f)++[mapRow f _]) at w
    erw [nt] at w hk
    have run := (node_run pos v k).2
    have run' := (node_run (F.big trivial pos) w k).2
    rw [F.lay (fun _ _ _ _=>trivial) l] at run'
    rw [run'] at hk
    cases hk
    rw [lay l] at run
    exact .inr ⟨_,rfl,k,run⟩
  have ha : 3≤hd (mapRow f t) := by rw [F.head];exact F.big trivial hi
  by_cases fail : copied (placed K p d B++[mapRow (sh p d) t])=none
  · have cs : Raw.case (placed K p d B++[mapRow (sh p d) t])=.del := by
      unfold Raw.case
      rw [if_neg (by simp [placed];omega),if_pos fail]
    exact .inl ((step_del cs hk).trans (List.dropLast_concat ..))
  have fit := fits_of_copy w ha fail
  have mirror : Fits t (spanRows (H++B) t) ∧
      (spanRows (placed K p d B) (mapRow f t)).map (mapRow (act (mapRow f t))) =
        ((spanRows (H++B) t).map (mapRow (act t))).map (mapRow f) := by
    rcases lt_or_ge H.length (cutLo t) with l|l
    · exact F.mirror v sup l fit
    have sm : cutHi t<p := by
      by_contra! big
      exact safe ⟨by rwa [src,if_neg (by omega)],.inr (by omega)⟩
    exact shift_before_mirror v sub lo eq sm fit
  obtain ⟨orig,same⟩ := mirror
  have e := step_M (high_case w ha fit)
    (m_run w (clean_pre s.2.1 (List.prefix_append ..)) ha fit) hk
  rw [same] at e
  right
  refine ⟨B++(spanRows (H++B) t).map (mapRow (act t)),?_,0,?_⟩
  · rw [e,placed,placed,List.map_append,List.append_assoc]
  simp only [rawStep,high_case v hi orig,if_pos,
    m_run v (clean_pre cl (List.prefix_append ..)) hi orig]
  rw [List.append_assoc]

theorem cross_image (lo : 3≤p) (eq : H.length+1=p) (len : K.length=H.length+d)
    (h : Crosses H.length t) :
    src (mapRow (sh p d) t)<p ∧
      (hd (mapRow (sh p d) t)<3 ∨ K.length<cutHi (mapRow (sh p d) t)) := by
  have F := shift_ren lo d
  obtain ⟨l,b⟩ := h
  have ch : cutHi (mapRow (sh p d) t)=sh p d (cutHi t) := F.last _ _
  rw [F.src t trivial,F.head,ch]
  unfold sh
  rcases b with b|b <;> split_ifs <;> omega

#print axioms project_call
#print axioms cross_image
end LogicUnity.Lanes.AstraA8.Transform


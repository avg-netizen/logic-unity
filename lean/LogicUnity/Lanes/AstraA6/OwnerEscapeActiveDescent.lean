import LogicUnity.Lanes.AstraA6.OwnerEscapeActiveWindow

/-! The active internal window decreases exactly one width after
each positive choice, even with a shifted nonconsecutive owner. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

structure RelativeActive {d n : ℕ} (s : EscapeSite d n) where
  P : Pat
  p : ℕ
  len : P.length+1=p
  older : s.v+1 < p
  stable : Stable P
  carried : ∃ mid : Pat, P=s.pre++[escapeLink d s.h s.v]++mid
  anchor : P.getD s.v ([],0)=escapeAnchor s.h s.v (s.v+1)

theorem RelativeActive.starts {d n : ℕ} {s : EscapeSite d n} (A : RelativeActive s) :
    ∃ xs, A.P=([0,1,2],1)::xs := by
  obtain ⟨xs,e⟩ := s.starts
  obtain ⟨mid,eq⟩ := A.carried
  exact ⟨xs++[escapeLink d s.h s.v]++mid,by simp [eq,e]⟩

def RelativeActive.limitState {d n : ℕ} {s : EscapeSite d n} (A : RelativeActive s) (w : ℕ) : Pat :=
  A.P++relativeWindow s.h s.v (s.v+1) A.p w++[nodeRow A.p (A.p+w+1)]

theorem RelativeActive.limitState_case {d n : ℕ} {s : EscapeSite d n}
    (A : RelativeActive s) (w : ℕ) : Raw.case (A.limitState w)=.limit := by
  obtain ⟨xs,e⟩ := A.starts
  have p2 : 2≤A.p := by have := A.older; omega
  have H := shifted_successor_output_case (c:=A.p-2) (j:=A.p+w+1)
    (xs:=xs++relativeWindow s.h s.v (s.v+1) A.p w) (by simp)
  change Raw.case (([([0,1,2],1)] : Pat)++(xs++relativeWindow s.h s.v (s.v+1) A.p w)++
    [([0,1,2,A.p-2+2,A.p+w+1,A.p+w+1+1],3)])=.limit at H
  simpa [RelativeActive.limitState,e,nodeRow,show A.p-2+2=A.p by omega,
    show A.p≠0 by omega,List.append_assoc,List.singleton_append] using H

def RelativeActive.advance {d n : ℕ} {s : EscapeSite d n} (A : RelativeActive s)
    (w m : ℕ) : RelativeActive s where
  P := A.P++relativeWindows s.h s.v (s.v+1) A.p w (2^(m+1)-1)
  p := A.p+(w+1)*(2^(m+1)-1)
  len := by simp; have := A.len; omega
  older := A.older.trans_le (Nat.le_add_right _ _)
  stable := stable_append_relativeWindows A.stable (by omega)
    (by have := A.len; have := A.older; omega)
    (by simpa using A.anchor) _ _ _
  carried := by
    obtain ⟨mid,e⟩ := A.carried
    exact ⟨mid++relativeWindows s.h s.v (s.v+1) A.p w (2^(m+1)-1),
      by simp [e,List.append_assoc]⟩
  anchor := by
    rw [List.getD_append _ _ _ _ (by have := A.len; have := A.older; omega),A.anchor]

private theorem relative_six_finish {d n : ℕ} (s : EscapeSite d n)
    {mid : Pat} {q j : ℕ} (hq : s.v+1≤q)
    (hs : Stable (s.pre++[escapeLink d s.h s.v]++mid)) :
    moves (n+1) (s.pre++[escapeLink d s.h s.v]++mid++[relativeSix s.h s.v (s.v+1) q j]) =
      some (s.pre++[escapeLink d s.h s.v]++mid++[nodeRow q j]) := by
  let u := escapeLink d s.h s.v
  let g := s.v+1
  let c := q-g
  let P := s.pre++[u]++mid
  have qc : g+c=q := by dsimp [g,c]; omega
  have dh := s.dh
  have hv := s.hv
  have sz := s.size
  have adm : EscapeAdmissible s.h s.v g [u] := by
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp only [u,escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
    dsimp [g]
    omega
  have map : [u].map (escapeRollRow s.h s.v (g+c) j)=[escapeLink d q j] := by
    simp [u,escapeLink_roll s.dh s.hv,qc]
  have st : Stable (P++[escapeLink d q j]) := stable_append_escapeLink hs d q j
  have H := M_escapeRollSix (p:=c) (j:=j) (mid:=mid) (by omega : 0<s.h) s.hv
    (by omega : s.v<g) s.size (by simp [g]) (by simp; omega) adm (by rwa [map])
  dsimp only at H
  rw [map] at H
  have p : relativeSix s.h s.v (s.v+1) q j=escapeRollSix s.h s.v g c j := by
    simp [relativeSix,escapeRollSix,g,qc]
  have ch := ((s.chain.append [u]).append mid).normalize (a:=q) (j:=j) hs
  rw [p,moves,H.1,if_pos rfl,H.2,Option.bind_some]
  simpa only [u,escapeLink,nodeRow,if_neg (show q≠0 by omega)] using ch

theorem RelativeActive.shrink {d n : ℕ} {s : EscapeSite d n} (A : RelativeActive s) (w m : ℕ) :
    (E (A.limitState (w+1)) (m+1)).bind (moves (n+1))=
      some ((A.advance (w+1) m).limitState w) := by
  let B := A.advance (w+1) m
  let k := 2^(m+1)-1
  let j := B.p+w+1
  have older := A.older
  have hB := B.older
  have dh := s.dh
  have hv := s.hv
  have kt : 2^(m+1)=k+1 := by
    have p : 0<2^(m+1) := by positivity
    dsimp [k]
    omega
  have exp := E_relative_windows (U:=A.P) (h:=s.h) (v:=s.v) (g:=s.v+1)
    (by omega) (by omega) older (by omega) A.len (w+1) (m+1)
  rw [kt,relativeWindows,←List.append_assoc] at exp
  change Raw.E (A.limitState (w+1)) (m+1)=some (B.P++relativeWindow s.h s.v (s.v+1) B.p (w+1)) at exp
  rw [exp,Option.bind_some,relativeWindow_succ,←List.append_assoc]
  obtain ⟨mid,eq⟩ := B.carried
  have Pstable : Stable ((s.pre++[escapeLink d s.h s.v]++mid)++relativeWindow s.h s.v (s.v+1) B.p w) := by
    rw [←eq]
    exact stable_append_relativeWindow B.stable (by omega)
      (by have := B.len; omega) (by simpa using B.anchor) _ _
  have step := relative_six_finish s (mid:=mid++relativeWindow s.h s.v (s.v+1) B.p w)
    (q:=B.p) (j:=j) hB.le (by simpa only [List.append_assoc] using Pstable)
  rw [show B.p+1+w=j by dsimp [j]; omega]
  change moves (n+1) (B.P++relativeWindow s.h s.v (s.v+1) B.p w++[relativeSix s.h s.v (s.v+1) B.p j]) =
    some (B.P++relativeWindow s.h s.v (s.v+1) B.p w++[nodeRow B.p j])
  simpa only [eq,List.append_assoc] using step

def RelativeActive.exitPattern {d n : ℕ} {s : EscapeSite d n} (A : RelativeActive s) : Pat :=
  A.P++[nodeRow (s.v+1) A.p]

theorem RelativeActive.exitPattern_case {d n : ℕ} {s : EscapeSite d n}
    (A : RelativeActive s) : Raw.case A.exitPattern=.limit := by
  obtain ⟨xs,e⟩ := A.starts
  have big := s.hv
  have dh := s.dh
  have P := A.len
  have older := A.older
  have eq := congrArg List.length e
  have pos : 0<xs.length := by simp at eq; omega
  have H := shifted_successor_output_case (c:=s.v-1) (j:=A.p) pos
  change Raw.case (([([0,1,2],1)] : Pat)++xs++
    [([0,1,2,s.v-1+2,A.p,A.p+1],3)])=.limit at H
  simpa [RelativeActive.exitPattern,e,nodeRow,show s.v-1+2=s.v+1 by omega,
    show s.v+1≠0 by omega,List.singleton_append] using H

theorem RelativeActive.shrink_zero {d n : ℕ} {s : EscapeSite d n} (A : RelativeActive s) (m : ℕ) :
    (E (A.limitState 0) (m+1)).bind (moves (n+1))=some (A.advance 0 m).exitPattern := by
  let B := A.advance 0 m
  let k := 2^(m+1)-1
  have older := A.older
  have dh := s.dh
  have hv := s.hv
  have kt : 2^(m+1)=k+1 := by
    have p : 0<2^(m+1) := by positivity
    dsimp [k]
    omega
  have exp := E_relative_windows (U:=A.P) (h:=s.h) (v:=s.v) (g:=s.v+1)
    (by omega) (by omega) older (by omega) A.len 0 (m+1)
  rw [kt,relativeWindows,←List.append_assoc] at exp
  change E (A.limitState 0) (m+1)=some (B.P++relativeWindow s.h s.v (s.v+1) B.p 0) at exp
  rw [exp,Option.bind_some]
  obtain ⟨mid,eq⟩ := B.carried
  have st : Stable (s.pre++[escapeLink d s.h s.v]++mid) := eq ▸ B.stable
  have ch := (s.chain.append [escapeLink d s.h s.v]).append mid
  have step := escape_finish (pre:=s.pre) (mid:=mid) (j:=B.p) s.dh s.hv s.size st ch
  change moves (n+1) (B.P++[escapeRollFive s.h s.v (s.v+1) B.p])=some (B.P++[nodeRow (s.v+1) B.p])
  simpa only [eq,escapeLink] using step

/-- The generic rank clause for a fundamental choice followed by
an exact finite transient normalization. -/
theorem rank_iff_limit_bind_moves {p : Pat} {d : ℕ} {q : ℕ→Pat} {α : Ordinal.{0}}
    (kind : Raw.case p=.limit) (exp : ∀ m, (E p (m+1)).bind (moves d)=some (q m)) :
    HasRankRaw p α ↔ ∃ f : ℕ→Ordinal.{0}, (∀ m, HasRankRaw (q m) (f m)) ∧ α=⨆ m,f m := by
  have H (m : ℕ) := Option.bind_eq_some_iff.mp (exp m)
  choose children Eeq mv using H
  constructor
  · intro h
    cases h with
    | zero bad | del bad _ | succ bad _ | trans bad _ _ => rw [kind] at bad; cases bad
    | lim f q' _ eq ranks =>
      exact ⟨f,fun m=>(moves_rank_iff (mv m)).mp
        (Option.some.inj ((eq m).symm.trans (Eeq m)) ▸ ranks m),rfl⟩
  · rintro ⟨f,ranks,rfl⟩
    exact HasRankRaw.lim f children kind Eeq (fun m=>(moves_rank_iff (mv m)).mpr (ranks m))

def RelativeActive.boundary {d n : ℕ} {s : EscapeSite d n} :
    (w : ℕ) → RelativeActive s → WindowChoices w → Pat
  | 0,A,m=>(A.advance 0 m).exitPattern
  | w+1,A,c=>(A.advance (w+1) c.1).boundary w c.2

theorem RelativeActive.rank_exists_window {d n : ℕ} {s : EscapeSite d n} (w : ℕ) :
    ∀ A : RelativeActive s, (∃ α, HasRankRaw (A.limitState w) α) ↔
      ∀ c : WindowChoices w, ∃ α, HasRankRaw (A.boundary w c) α := by
  induction w with
  | zero=>
    intro A
    have H {α : Ordinal.{0}} := rank_iff_limit_bind_moves (α:=α) (A.limitState_case 0) A.shrink_zero
    constructor
    · rintro ⟨α,h⟩ m
      obtain ⟨f,r,_⟩ := H.mp h
      exact ⟨f m,r m⟩
    · intro h
      choose f r using h
      exact ⟨_,H.mpr ⟨f,r,rfl⟩⟩
  | succ w ih=>
    intro A
    have H {α : Ordinal.{0}} := rank_iff_limit_bind_moves (α:=α)
      (A.limitState_case (w+1)) (A.shrink w)
    constructor
    · rintro ⟨α,h⟩ c
      obtain ⟨f,r,_⟩ := H.mp h
      exact ((ih (A.advance (w+1) c.1)).mp ⟨f c.1,r c.1⟩) c.2
    · intro h
      have ex (m : ℕ) : ∃ α, HasRankRaw ((A.advance (w+1) m).limitState w) α :=
        (ih (A.advance (w+1) m)).mpr (fun c=>h (m,c))
      choose f r using ex
      exact ⟨_,H.mpr ⟨f,r,rfl⟩⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.RelativeActive.shrink

#print axioms LogicUnity.Lanes.AstraA6.RelativeActive.rank_exists_window

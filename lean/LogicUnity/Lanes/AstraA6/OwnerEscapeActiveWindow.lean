import LogicUnity.Lanes.AstraA6.OwnerEscapeBridge

/-! Relative active windows after a six-row exit. The three
owner coordinates are fixed, but need not be consecutive. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA6.BlockAmplification

def relativeSix (h v g p j : ℕ) : Row × ℕ := ([h,v,g,p,j,j+1],3)

def relativeWindow (h v g p width : ℕ) : Pat :=
  escapeRollFive h v g p :: (List.range width).map (fun i=>relativeSix h v g p (p+1+i))

@[simp] theorem relativeWindow_length (h v g p width : ℕ) :
    (relativeWindow h v g p width).length=width+1 := by
  simp [relativeWindow]

theorem relativeWindow_succ (h v g p w : ℕ) :
    relativeWindow h v g p (w+1)=relativeWindow h v g p w++[relativeSix h v g p (p+1+w)] := by
  simp [relativeWindow,List.range_succ]

private theorem relativeWindow_bound {h v g p : ℕ} (hg : h<g) (vg : v<g) (gp : g<p) (w : ℕ) :
    ∀ r∈relativeWindow h v g p w, ∀ x∈r.1, x≤p+(relativeWindow h v g p w).length := by
  intro r hr x hx
  rw [relativeWindow,List.mem_cons] at hr
  simp only [relativeWindow_length]
  rcases hr with rfl|rest
  · simp only [escapeRollFive,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · obtain ⟨i,wi,rfl⟩ := List.mem_map.mp rest
    rw [List.mem_range] at wi
    simp only [relativeSix,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega

private theorem relativeWindow_shift {h v g p : ℕ} (hg : h<g) (vg : v<g) (gp : g<p)
    (w delta : ℕ) :
    (relativeWindow h v g p w).map (mapRow (sh p delta))=
      relativeWindow h v g (p+delta) w := by
  simp only [relativeWindow,List.map_cons,List.map_map]
  congr 1
  · simp [escapeRollFive,mapRow,sh,show h<p by omega,show v<p by omega,gp]
    omega
  · apply List.map_congr_left
    intro i _
    simp [relativeSix,mapRow,sh,show h<p by omega,show v<p by omega,gp,
      show ¬(p+1+i<p) by omega,show ¬(p+1+i+1<p) by omega]
    omega

def relativeWindows (h v g p w : ℕ) : ℕ → Pat
  | 0=>[]
  | k+1=>relativeWindows h v g p w k++relativeWindow h v g (p+(w+1)*k) w

@[simp] theorem relativeWindows_length (h v g p w k : ℕ) :
    (relativeWindows h v g p w k).length=(w+1)*k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [relativeWindows,ih,Nat.mul_succ]

/-- Fundamental children of an active relative window preserve its
fixed three-address prefix and duplicate the full current width. -/
theorem E_relative_windows {U : Pat} {h v g p : ℕ} (hg : h<g) (vg : v<g) (gp : g<p)
    (p3 : 3≤p) (len : U.length+1=p) (w m : ℕ) :
    E (U++relativeWindow h v g p w++[nodeRow p (p+w+1)]) m=
      some (U++relativeWindows h v g p w (2^m)) := by
  let B := relativeWindow h v g p w
  have pos : 0<B.length := by simp [B]
  have bd := relativeWindow_bound hg vg gp w
  have eq (k : ℕ) : (suffixLayout p B pos bd).blocks p k=relativeWindows h v g p w k := by
    induction k with
    | zero=>rfl
    | succ k ih=>
      rw [Layout.blocks,ih,relativeWindows]
      simp only [suffixLayout,B,Nat.add_sub_cancel_left,relativeWindow_length,relativeWindow_shift hg vg gp]
  have H := E_suffix len p3 pos bd (p+w+1) m
  rw [eq] at H
  exact H

theorem stable_append_relativeWindow {U : Pat} {h v g : ℕ} (st : Stable U) (vg : v<g)
    (inU : g-1<U.length)
    (anchor : U.getD (g-1) ([],0)=escapeAnchor h v g) (p w : ℕ) :
    Stable (U++relativeWindow h v g p w) := by
  intro tail r hr hs
  rcases List.mem_append.mp hr with old|newR
  · simpa only [List.append_assoc] using st (relativeWindow h v g p w++tail) r old hs
  · rw [relativeWindow,List.mem_cons] at newR
    rcases newR with rfl|newR
    · change Triv (U++relativeWindow h v g p w++tail) ([h,v,g,p,p+1],2)
      apply triv_T _ vg
      rw [List.append_assoc,List.getD_append _ _ _ _ inU,anchor]
      rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp newR
      simp [relativeSix,suitable] at hs

theorem stable_append_relativeWindows {U : Pat} {h v g : ℕ} (st : Stable U) (vg : v<g)
    (inU : g-1<U.length)
    (anchor : U.getD (g-1) ([],0)=escapeAnchor h v g) (p w k : ℕ) :
    Stable (U++relativeWindows h v g p w k) := by
  induction k with
  | zero=>simpa [relativeWindows] using st
  | succ k ih=>
    rw [relativeWindows,←List.append_assoc]
    have iU : g-1<(U++relativeWindows h v g p w k).length := by simp; omega
    have eq : (U++relativeWindows h v g p w k).getD (g-1) ([],0)=escapeAnchor h v g := by
      rwa [List.getD_append U _ _ _ inU]
    exact stable_append_relativeWindow ih vg iU eq _ _

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.E_relative_windows

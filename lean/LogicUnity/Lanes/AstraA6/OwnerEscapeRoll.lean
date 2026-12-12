import LogicUnity.Lanes.AstraA6.OwnerBoundaryExpansion

/-! The growing step after a BO escape: one address uses the owner
triple, later addresses use the literal shift. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA6.BlockAmplification

def escapeRollAddress (h v w j x : ℕ) : ℕ :=
  if x<h then x else if x=h then w else j+x-v

def EscapeAdmissible (h v w : ℕ) (B : Pat) : Prop :=
  ∀ r∈B, ∀ x∈r.1, x≤h ∨ (v≤x ∧ x≤w)

def escapeRollRow (h v w j : ℕ) (r : Row × ℕ) : Row × ℕ :=
  (r.1.map (escapeRollAddress h v w j),r.2)

def escapeRollFive (h v w j : ℕ) : Row × ℕ := ([h,v,w,j,j+1],2)

private theorem escapeRollEntry {h v w j x : ℕ}
    (hv : h<v) (vw : v<w) (hx : x≤h ∨ (v≤x ∧ x≤w)) :
    apEntry (escapeRollFive h v w j).1 2 x=some (escapeRollAddress h v w j x) := by
  have bound : x≤w := hx.elim (fun h=>by omega) And.right
  have h0 := show ¬w<x from not_lt.mpr bound
  by_cases xl : x<h
  · simp [escapeRollFive,apEntry,fromEnd,escapeRollAddress,h0,xl]
  · by_cases eq : x=h
    · subst x
      simp [escapeRollFive,apEntry,fromEnd,escapeRollAddress,h0,List.idxOf,
        List.findIdx,List.findIdx.go,hv]
    · have ge : v≤x := hx.elim (fun h=>by omega) And.left
      simp [escapeRollFive,apEntry,fromEnd,escapeRollAddress,h0,xl,eq,not_lt.mpr ge]

/-- Exact growing copy, allowing both an arbitrary fixed header and an
arbitrary intervening prefix between the copied block and the terminal. -/
theorem copied_escapeRoll {pre B mid : Pat} {h v w j : ℕ}
    (hv : h<v) (vw : v<w) (preLen : pre.length+1=v) (blockLen : B.length=w-v)
    (ne : pre.length+B.length+mid.length≠1) (adm : EscapeAdmissible h v w B) :
    copied (pre++B++mid++[escapeRollFive h v w j])=
      some (pre++B++mid++B.map (escapeRollRow h v w j)) := by
  apply copied_block (by simp) (by simpa [fromEnd] using preLen)
    (by simpa [fromEnd] using blockLen) ne
  apply optMap_eq_map
  intro r hr
  have apEq := ap_of_entries (s:=r.1) (t:=(escapeRollFive h v w j).1) (l:=2)
    (by simp [escapeRollFive,fromEnd]; omega)
    (fun x hx=>escapeRollEntry (j:=j) hv vw (adm r hr x hx))
  change (ap r.1 (escapeRollFive h v w j).1 2).map _=_
  rw [apEq]
  rfl

theorem M_escapeRoll {pre B mid : Pat} {h v w j : ℕ}
    (h0 : 0<h) (hv : h<v) (vw : v<w) (preLen : pre.length+1=v) (blockLen : B.length=w-v)
    (ne : pre.length+B.length+mid.length≠1) (adm : EscapeAdmissible h v w B)
    (st : Stable (pre++B++mid++B.map (escapeRollRow h v w j))) :
    let p := pre++B++mid++[escapeRollFive h v w j]
    Raw.case p=.M ∧ M p=some (pre++B++mid++B.map (escapeRollRow h v w j)) := by
  dsimp only
  have C := copied_escapeRoll hv vw preLen blockLen ne adm (j:=j)
  refine ⟨?_,M_of_triv C (fun r hr hs=>by simpa using st [] r hr hs)⟩
  rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton]; omega),C,if_neg (by simp)]
  have N : (pre++B++mid).length≠1 := by simpa only [List.length_append] using ne
  rw [kind_concat N]
  simp [escapeRollFive,show h≠0 by omega]

/-- The final roll copies just the completed owner-link row. Its
first three entries may already have been shifted nonuniformly. -/
theorem escape_finish {pre mid : Pat} {d h v j k : ℕ}
    (dh : d+2<h) (hv : h<v) (len : pre.length+1=v)
    (st : Stable (pre++[([d,d+1,d+2,h,v,v+1],3)]++mid))
    (ch : TerminalOwnerChain (pre++[([d,d+1,d+2,h,v,v+1],3)]++mid) d k) :
    let P := pre++[([d,d+1,d+2,h,v,v+1],3)]++mid
    moves (k+1) (P++[escapeRollFive h v (v+1) j])=some (P++[nodeRow (v+1) j]) := by
  dsimp only
  let row : Row × ℕ := ([d,d+1,d+2,h,v,v+1],3)
  let P := pre++[row]++mid
  have adm : EscapeAdmissible h v (v+1) [row] := by
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  have map : escapeRollRow h v (v+1) j row=([d,d+1,d+2,v+1,j,j+1],3) := by
    simp [escapeRollRow,escapeRollAddress,row,show d<h by omega,show d+1<h by omega,dh,
      show ¬v<h by omega,show v≠h by omega,show ¬v+1<h by omega,show v+1≠h by omega]
    omega
  have stable : Stable (P++[([d,d+1,d+2,v+1,j,j+1],3)]) := by
    intro tail r hr hs
    rcases List.mem_append.mp hr with old|one
    · simpa only [P,row,List.append_assoc] using st ([([d,d+1,d+2,v+1,j,j+1],3)]++tail) r old hs
    · obtain rfl := List.mem_singleton.mp one
      simp [suitable] at hs
  have H := M_escapeRoll (h:=h) (v:=v) (w:=v+1) (j:=j) (by omega) hv (by omega)
    len (by simp) (by simp; omega) adm (by simpa only [List.map_singleton,map] using stable)
  dsimp only at H
  simp only [List.map_singleton,map,row] at H
  have rest := ch.normalize (a:=v+1) (j:=j) st
  simp only [moves,H.1,if_true,H.2,Option.bind_some,rest,nodeRow,if_neg (show v+1≠0 by omega)]


end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.M_escapeRoll

#print axioms LogicUnity.Lanes.AstraA6.escape_finish

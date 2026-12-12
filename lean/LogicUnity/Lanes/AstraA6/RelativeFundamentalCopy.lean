import LogicUnity.Lanes.AstraA6.FirstLimitCopy

/-! Literal fundamental-sequence copying commutes with translation of
a header. The child is fully shifted; any restoration of the last
root is a separate transient normalization. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.OpusA6

private theorem shifted_length {c : ℕ} {h p : Pat} (hh : h.length=c+1) (hp : 1≤p.length) :
    (headerShift c h p).length=p.length+c := by
  simp only [headerShift,List.length_append,List.length_map,List.length_drop,hh]
  omega

private theorem shifted_snoc {c : ℕ} {h p : Pat} {r : Row × ℕ} (hp : 1≤p.length) :
    headerShift c h (p++[r])=headerShift c h p++[relRow c false r] := by
  cases p with
  | nil=>simp at hp
  | cons z ps=>simp [headerShift,List.append_assoc]

private theorem estep_prefix {a : ℕ} {p q : Pat} (hp : 2≤p.length)
    (hq : Estep a p=some q) : p <+: q := by
  unfold Estep at hq
  rw [copied_concat (by omega)] at hq
  unfold copiedWith at hq
  split at hq
  · contradiction
  · obtain ⟨xs,hxs,eq⟩ := Option.map_eq_some_iff.mp hq
    exact ⟨xs,by simpa only [List.dropLast_concat] using eq⟩

theorem Estep_headerShift {c a : ℕ} {h p : Pat} (hh : h.length=c+1) (hp : 2≤p.length)
    (lo : 2≤a) (hi : a≤p.length) :
    Estep (a+c) (headerShift c h p)=(Estep a p).map (headerShift c h) := by
  have W : CopyWindow (p++[([a,p.length+1,p.length+2],1)]) := by
    simp only [CopyWindow,List.getLastD_concat,List.length_append,List.length_singleton]
    refine ⟨by omega,by simp,?_,?_⟩
    · simp (disch := omega) <;> omega
    · simpa [fromEnd] using lo
  have r : relRow c false ([a,p.length+1,p.length+2],1)=
      ([a+c,(headerShift c h p).length+1,(headerShift c h p).length+2],1) := by
    simp [shifted_length hh (by omega : 1≤p.length),Nat.add_right_comm]
  have H := copied_headerShift hh W
  rw [shifted_snoc (by omega),r] at H
  exact H

theorem Eiter_headerShift {c a : ℕ} {h : Pat} (hh : h.length=c+1) (lo : 2≤a)
    (m : ℕ) {p : Pat} (hp : 2≤p.length) (hi : a≤p.length) :
    Eiter (a+c) m (headerShift c h p)=(Eiter a m p).map (headerShift c h) := by
  induction m generalizing p with
  | zero=>rfl
  | succ m ih=>
    rw [Eiter,Eiter,Estep_headerShift hh hp lo hi]
    cases eq : Estep a p with
    | none=>rfl
    | some q=>
      have le := (estep_prefix hp eq).length_le
      simp only [Option.map_some,Option.bind_some]
      exact ih (hp.trans le) (hi.trans le)

theorem relativeLift_node {c a j : ℕ} {h U : Pat} (hp : 1≤U.length) (lo : 3≤a) (aj : a≤j) :
    h++rel c (U++[nodeRow a j])=headerShift c h U++[nodeRow (a+c) (j+c)] := by
  cases U with
  | nil=>simp at hp
  | cons z xs=>
    rw [rel_cons_append]
    have ra : relRow c true (nodeRow a j)=nodeRow (a+c) (j+c) := by
      simp [nodeRow,relRow,show a≠0 by omega,show a+c≠0 by omega,
        show ¬a<3 by omega,show ¬j<3 by omega,show ¬j+1<3 by omega,Nat.add_right_comm]
    rw [ra,headerShift]
    simp [List.append_assoc]

/-- Every positive fundamental index commutes with translation at a
genuine root, with the child fully translated rather than normalized.
The same identity also checks at index zero. -/
theorem E_relativeLift_node {c a j : ℕ} {h U : Pat} (hh : h.length=c+1)
    (hp : 2≤U.length) (lo : 3≤a) (hi : a≤U.length) (aj : a≤j) (m : ℕ) :
    E (h++rel c (U++[nodeRow a j])) m=(E (U++[nodeRow a j]) m).map (headerShift c h) := by
  rw [relativeLift_node (by omega) lo aj,E_concat,E_concat]
  have A : fromEnd (nodeRow a j).1 3=a := by simp [nodeRow,show a≠0 by omega,fromEnd]
  have B : fromEnd (nodeRow (a+c) (j+c)).1 3=a+c := by
    simp [nodeRow,show a≠0 by omega,fromEnd]
  rw [A,B]
  exact Eiter_headerShift hh (by omega) m hp hi

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.E_relativeLift_node

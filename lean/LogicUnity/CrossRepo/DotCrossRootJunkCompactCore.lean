import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Basic
namespace LogicUnity.CrossRepo.DotCrossRootJunkCompactCore
abbrev W := List ℕ

def shift (a d p : ℕ) := if p<a then p else p+d
def clean (w : W) := w.filter fun p => p != 1
def lc (w : W) := (clean w).length
def ren (w : W) (p : ℕ) := if p<3 then p else 3+lc (w.take (p-3))
def compact (w : W) := (clean w).map (ren w)
def Bound (w : W) := ∀ p∈w, 3≤p → p-3<w.length
def Safe (w : W) := ∀ p∈w,3≤p → ∃ q,w[p-3]?=some q ∧ q≠1

theorem lc_append (u v : W) : lc (u++v)=lc u+lc v := by simp [lc,clean]
theorem lc_le (w : W) : lc w≤w.length := List.length_filter_le _ _
theorem lc_take_mono (w : W) {i j : ℕ} (h : i≤j) : lc (w.take i)≤lc (w.take j) := by
  apply List.Sublist.length_le
  exact (List.take_sublist_take_left h).filter _

theorem lc_take_strict (w : W) {i j : ℕ} {q : ℕ} (e : w[i]?=some q) (L : q≠1) (h : i<j) :
    lc (w.take i)<lc (w.take j) := by
  have hi : i<w.length := (List.getElem?_eq_some_iff.mp e).choose
  have e' : w[i]=q := (List.getElem?_eq_some_iff.mp e).choose_spec
  have same : w.take (i+1)=w.take i++[q] := by
    rw [List.take_succ_eq_append_getElem hi,e']
  have A : lc (w.take (i+1))=lc (w.take i)+1 := by rw [same,lc_append];simp [lc,clean,L]
  have B := lc_take_mono w (show i+1≤j by omega)
  omega

theorem ren_append (u v : W) (p : ℕ) (h : p≤u.length+3) :
    ren (u++v) p=ren u p := by
  unfold ren
  split_ifs with e
  · rfl
  · rw [List.take_append_of_le_length (by omega)]

theorem compact_append (u v : W) (B : Bound u) :
    compact (u++v)=compact u++(clean v).map (ren (u++v)) := by
  unfold compact clean at *
  rw [List.filter_append,List.map_append]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h : p∈u := List.mem_of_mem_filter hp
  apply ren_append
  by_cases P : 3≤p
  · have := B p h P
    omega
  · omega

theorem clean_shift (a d : ℕ) (A : 3≤a) (w : W) :
    clean (w.map (shift a d))=(clean w).map (shift a d) := by
  unfold clean
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  simp only [Function.comp_apply]
  have E : shift a d p=1 ↔ p=1 := by unfold shift;split <;> omega
  by_cases H : p=1
  · rw [E.mpr H,H]
  · exact (bne_iff_ne.mpr (fun h=>H (E.mp h))).trans (bne_iff_ne.mpr H).symm

theorem lc_shift (a d : ℕ) (A : 3≤a) (w : W) : lc (w.map (shift a d))=lc w := by
  simp [lc,clean_shift a d A]

theorem ren_external (H B Z : W) (p : ℕ) (P : p<H.length+3) :
    ren (H++Z++B.map (shift (H.length+3) Z.length)) (shift (H.length+3) Z.length p)=
    ren (H++B) p := by
  rw [shift,if_pos P,List.append_assoc,ren_append H _ p (by omega),ren_append H B p (by omega)]

theorem ren_external_below (H B : W) (p : ℕ) (S : Safe (H++B)) (M : p∈B) (P : p<H.length+3) :
    ren (H++B) p<lc H+3 := by
  by_cases p3 : 3≤p
  · obtain ⟨q,E,Q⟩:=S p (by simp [M]) p3
    have L : p-3<H.length := by omega
    rw [List.getElem?_append_left L] at E
    have I := lc_take_strict H E Q L
    rw [List.take_of_length_le (Nat.le_refl _)] at I
    rw [ren_append H B p (by omega),ren,if_neg (by omega)]
    omega
  · simp [ren,show p<3 by omega];omega

theorem ren_internal (H B Z : W) (p : ℕ) (P : H.length+3≤p) :
    ren (H++Z++B.map (shift (H.length+3) Z.length)) (shift (H.length+3) Z.length p)=
    ren (H++B) p+lc Z := by
  have A : 3≤p := by omega
  rw [shift,if_neg (by omega),ren,if_neg (by omega),ren,if_neg (by omega)]
  have t1 : (H++B).take (p-3)=H++B.take (p-3-H.length) := by
    rw [List.take_append,List.take_of_length_le (by omega)]
  have t2 : (H++Z++B.map (shift (H.length+3) Z.length)).take (p+Z.length-3)=
      H++Z++(B.take (p-3-H.length)).map (shift (H.length+3) Z.length) := by
    rw [List.take_append,List.take_of_length_le (by simp;omega),List.map_take]
    congr 2
    simp;omega
  rw [t1,t2,lc_append,lc_append,lc_append,lc_shift _ _ (by omega)]
  omega

theorem ren_internal_above (H B : W) (p : ℕ) (P : H.length+3≤p) :
    lc H+3≤ren (H++B) p := by
  rw [ren,if_neg (by omega),List.take_append,List.take_of_length_le (by omega),lc_append]
  omega

theorem ren_transport (H B Z : W) (p : ℕ) (S : Safe (H++B)) (M : p∈B) :
    ren (H++Z++B.map (shift (H.length+3) Z.length)) (shift (H.length+3) Z.length p)=
    shift (lc H+3) (lc Z) (ren (H++B) p) := by
  by_cases P : p<H.length+3
  · rw [ren_external H B Z p P,shift,if_pos (ren_external_below H B p S M P)]
  · rw [ren_internal H B Z p (by omega),shift,if_neg (Nat.not_lt.mpr (ren_internal_above H B p (by omega)))]

theorem compact_copy (H B Z : W) (S : Safe (H++B)) (B1 : Bound (H++Z)) :
    compact (H++Z++B.map (shift (H.length+3) Z.length))=
    compact (H++Z)++((clean B).map (ren (H++B))).map (shift (lc H+3) (lc Z)) := by
  rw [compact_append _ _ B1,clean_shift _ _ (by omega),List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact ren_transport H B Z p S (List.mem_of_mem_filter hp)
#print axioms compact_copy
#print axioms ren_transport
end LogicUnity.CrossRepo.DotCrossRootJunkCompactCore


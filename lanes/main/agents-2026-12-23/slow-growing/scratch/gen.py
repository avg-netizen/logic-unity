L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadCrossRootFastMove.lean'
T=open(L).read()
def cut(a,b):
    i=T.index(a);return T[i:T.index(b,i)]
FS=cut("/-- The transient step at a row `F z` or","theorem step_F (n2")
F=cut("theorem step_F (n2","theorem step_S (n2")
S=cut("theorem step_S (n2","theorem step_V (n2")
V=cut("theorem step_V (n2","/-! ## The row `K` -/")
KF=cut("/-- `K b` over a row `F a`: the copy","theorem step_K (n2")
K=cut("theorem step_K (n2","/-! ## Openings -/")
old="∃ Q, copied (tape g (n+1)) = some Q ∧ TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q"
fk="((∃ a, g st = N a ∧ k' = N %s) ∨ ∃ t a, g st = S t a ∧ k' = S t %s)"
def sub(s,a,b,c=1):
    assert s.count(a)>=1,(a,s[:80]);return s.replace(a,b)
FS=sub(FS,"theorem step_FS","theorem did_FS");FS=sub(FS,old,"∃ st k', pt g en = st ∧ "+fk%("z","z")+" ∧ Did g n st en k'")
FS=sub(FS,"  refine copy_step n2 G e len e1 e2 se\n","  refine ⟨st,k',pt_K k,hk,copy_did n2 G e len e1 e2 se\n")
FS=sub(FS,"H.1.law,fun _ => H.1⟩\n    ⟨x3,low,high,by rw [one,lk],fun y e => (nk y e).elim,fun u _ T => ?_⟩ H.2\n","H.1.law,fun _ => H.1⟩\n    ⟨x3,low,high,by rw [one,lk],fun y e => (nk y e).elim,fun u _ T => ?_⟩ H.2⟩\n")
F=sub(F,"theorem step_F ","theorem did_F ");F=sub(F,old,"∃ st k', pt g z = st ∧ "+fk%("z","z")+" ∧ Did g n st z k'");F=sub(F,"step_FS","did_FS")
S=sub(S,"theorem step_S ","theorem did_S ");S=sub(S,old,"∃ st k', pt g t = st ∧ "+fk%("z","z")+" ∧ Did g n st t k'");S=sub(S,"step_FS","did_FS")
V=sub(V,"theorem step_V ","theorem did_V ");V=sub(V,old,"∃ t, g n = S t (n-1) ∧ g (n-1) = F t ∧ Did g n t (n-1) (K n)")
V=sub(V,"  refine copy_step (st := t) (en := z) (d := z+1+1-t) (x := pt g y) (k := K (z+1)) n2 G' er","  refine ⟨t,es,ef,copy_did (st := t) (en := z) (x := pt g y) (k := K (z+1)) n2 G' er")
V=sub(V,"fun _ _ => ?_,fun u _ T => ?_⟩ ?_\n","fun _ _ => ?_,fun u _ T => ?_⟩ ?_⟩\n")
V=sub(V,"    simp [List.idxOf_cons,xy.ne]\n","    simp [xy.ne]\n")
V=sub(V,"  generalize zz : n+1-2 = z at *\n","  rw [show n+1-2 = n-1 by omega] at *\n  generalize zz : n-1 = z at *\n")
KF=sub(KF,"theorem step_KF","theorem did_KF")
KF=sub(KF,"""    (∃ Q, copied (tape g (n+1)) = some Q) ∧
      ∃ Q, TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by""","""    b = n ∧ ∃ h : ℕ → Kd, (∀ i < b+1, h i = g i) ∧ h (b+1) = S a b ∧ h (b+2) = V ∧ Good h (b+2+1) ∧
      TrackA.Raw.M (tape g (n+1)) = some (tape h (b+2)) := by""")
KF=sub(KF,"  refine ⟨⟨_,c⟩,?_⟩\n","  refine ⟨rfl,?_⟩\n")
KF=sub(KF,"  refine ⟨tape h (b+2),?_,_,_,rfl,H⟩\n","  refine ⟨h,E,h1,h2,H,?_⟩\n")
K=sub(K,"theorem step_K ","theorem did_K ")
K=sub(K,"(e : g (n+1) = K b) :","(e : g (n+1) = K b) (hF : ∀ a, g b ≠ F a) :")
K=sub(K,"""    (∃ Q, copied (tape g (n+1)) = some Q) ∧
      ∃ Q, TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by""","    ∃ k', ((∃ a, g b = N a ∧ k' = N b) ∨ ∃ t a, g b = S t a ∧ k' = S t b) ∧ Did g n b (n+1) k' := by")
K=sub(K,"""  by_cases hF : ∃ a, g b = F a
  · obtain ⟨a,f⟩ := hF; exact step_KF n2 G e f
  have hF : ∀ a, g b ≠ F a := fun a f => hF ⟨a,f⟩
""","")
K=sub(K,"  obtain ⟨Q,q1,q2,q3⟩ := copy_step (st := b) (en := n+1) (d := n+1-b) (k := k') (x := pt g b) n2 G'","  exact ⟨k',hk,copy_did (st := b) (en := n+1) (k := k') (x := pt g b) n2 G'")
K=sub(K,"have := pt_link f; omega)⟩ H.2\n  exact ⟨⟨Q,q1⟩,Q,q2,q3⟩\n","have := pt_link f; omega)⟩ H.2⟩\n")
HD='''import LogicUnity.CrossRepo.RoadCrossRootFastCone
import OpsUpper

/-!
# CROSS-ROOT: how long rules 2 and 5 can go on in the chain cones

The tapes of a chain cone are sequences of seven shapes (`cone_lawful`). This module follows one step of rule 5 on the shapes and bounds a stretch of such steps.

* `Did`: the result of the step as shapes: the last row is replaced by a copy of the block of rows `st, …, en-1`. `did_F`, `did_S`, `did_V`, `did_K`, `did_KF`: the block for each shape. The proofs follow `step_F`, …, `step_K` of `RoadCrossRootFastMove`, which give only that the result is lawful.
* `cost w g m`: a sum along the references of row `m`, where a step that copies `s` rows has the price `w s`. **`cost_copy`**: copying a block does not raise it, except by `w 1` at a row `V`. **`step_cost`**: price of the step + cost after ≤ cost before.
* `cost_one`: `2 cost ≤ 3 m` for price 1. `cost_len`: `cost ≤ m²` for price `s`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder
open Kd

variable {g h : ℕ → Kd} {n m a b d q r s t y z st en x l i j N₀ : ℕ} {w : ℕ → ℕ}

/-! ## One step of rule 5 on the shapes -/

/-- The step on `tape g (n+1)` copies the rows `st, …, en-1` behind row `n`, the first of them as shape `k`. -/
structure Did (g : ℕ → Kd) (n st en : ℕ) (k : Kd) : Prop where
  copy : Copy g (glue g st (n+1-st) (n+1) k) st en (n+1) (n+1-st)
  run : TrackA.Raw.M (tape g (n+1)) = some (tape (glue g st (n+1-st) (n+1) k) (n+(en-st)))
  good : Good (glue g st (n+1-st) (n+1) k) (n+(en-st)+1)

theorem copy_did {t : Row} {k : Kd} (n2 : 2 ≤ n) (G : Good g (n+1))
    (e : row g (n+1) = (t,l)) (len : l+2 ≤ t.length)
    (e1 : fromEnd t (l+2) = st) (e2 : fromEnd t (l+1) = en) (se : st < en)
    (C : Copy g (glue g st (n+1-st) (n+1) k) st en (n+1) (n+1-st))
    (A : Moves g (glue g st (n+1-st) (n+1) k) (apEntry t l) x st en (n+1) (n+1-st))
    (first : optMap (apEntry t l) (row g st).1 = some (row (glue g st (n+1-st) (n+1) k) (n+1)).1 ∧
      (row (glue g st (n+1-st) (n+1) k) (n+1)).2 = (row g st).2) : Did g n st en k := by
  have p3 := C.three; have pn := C.en_le; have sh := C.shift
  have H := copy_good G C
  have c := copied_tape (h := glue g st (n+1-st) (n+1) k) n2 e len e1 e2 (by omega) se.le pn sh
    (fun i a b => row_congr (G.mono (by omega)) (fun j l => C.old j (by omega))
      (G i a (by omega)) a) (fun i a b => by
        rcases a.eq_or_lt with rfl|a
        · rw [sh]; exact first
        · exact move_row G C A a b)
  have H' : Good (glue g st (n+1-st) (n+1) k) (n+(en-st)+1) := H.mono (by omega)
  exact ⟨C,M_eq H' c,H'⟩

'''
open('OpsStretch.lean','w').write(HD+FS+F+S+V+KF+K+open('st_tail.txt').read())

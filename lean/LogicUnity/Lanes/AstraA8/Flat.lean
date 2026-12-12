import LogicUnity.Lanes.AstraA8.Handover

namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open LogicUnity.Lanes.AstraA7.Resumption
variable {P Q : Pat}

open Frames Frames.Saved
open RawPairWords (Word L names ren att blocks Clear)
namespace Flat
variable {h b i p q n k : ℕ} {U : Pat} {w v : Word} {l : L}

/-- Absolute addresses. No five occurs in the active suffix. -/
def emit (i : ℕ) : L → R
  | .root => rt i
  | .ptr p => pt p i
  | .pair q p => face q p i

def write : ℕ → Word → Pat
  | _,[] => []
  | i,l::w => emit i l :: write (i+1) w

def showWord (U : Pat) (b : ℕ) (w : Word) := U++write b w
def padded (b : ℕ) (w : Word) := List.replicate (b-3) L.root++w
def localWord (h b : ℕ) (w : Word) :=
  ∀ l∈w, l≠.root ∧ ∀ x∈names l,x=h ∨ b≤x

structure Stage (U : Pat) (h b : ℕ) (w : Word) : Prop where
  lo : 3<h
  lt : h<b
  addr : U.length+1=b
  localRows : localWord h b w
  first : [L.ptr h] <+: w
  valid : Valid (showWord U b w)
  stable : Stable (showWord U b w)

@[simp] theorem size (i) (w : Word) : (write i w).length=w.length := by
  induction w generalizing i <;> simp [write, *]

theorem plus (i) (w v : Word) :
    write i (w++v)=write i w++write (i+w.length) v := by
  induction w generalizing i with
  | nil => simp [write]
  | cons l w ih => simp [write,ih,show i+1+w.length=i+(w.length+1) by omega]

theorem snoc (U : Pat) (b) (w : Word) (l) :
    showWord U b (w++[l])=showWord U b w++[emit (b+w.length) l] := by
  simp [showWord,plus,write]

theorem map_write {f : ℕ→ℕ} (fix : ∀ x,x≤3 → f x=x)
    (up : ∀ x,i≤x → f x=x+n) (w : Word) :
    (write i w).map (mapRow f)=write (i+n) (w.map (ren f)) := by
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    rw [write,List.map_cons,List.map_cons,write,ih (by intro x hx;apply up;omega),
      show i+1+n=i+n+1 by omega]
    congr 1
    cases l <;> simp [emit,rt,pt,face,mapRow,ren,fix,up i le_rfl,up (i+1) (by omega)] <;> omega

theorem replicas (hp : 3<p) (w : Word) (k) :
    RawTransientClosure.copies p (write p w) k=write p (blocks p w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RawTransientClosure.copies,ih,size,blocks,plus,RawPairWords.blocks_len,
      map_write (n:=w.length*k) (by intros;unfold sh;split <;> omega)
        (by intros;unfold sh;split <;> omega)]

theorem clear (hq : 3<q) (le : p≤ i) :
    Gap q p (write i w) ↔ Clear q p w := by
  induction w generalizing i with
  | nil => simp [write,Gap,Clear]
  | cons l w ih =>
    have one : (∀ x∈(emit i l).1, x≤q ∨ p≤x) ↔ ∀ x∈names l,x≤q ∨ p≤x := by
      cases l <;> simp [emit,pt,face,rt,names] <;> omega
    specialize ih (i:=i+1) (by omega)
    simp only [Gap,Clear,write,List.forall_mem_cons] at ih ⊢
    rw [one,ih]

theorem dry (s : localWord h b w) (i) : ∀ t∈write i w, suitable t.1=false := by
  induction w generalizing i with
  | nil => simp [write]
  | cons l w ih =>
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · have := (s l (by simp)).1
      cases l <;> simp [emit,face,pt,suitable] at *
    exact ih (fun _ u=>s _ (List.mem_cons_of_mem _ u)) _ _ m

theorem splitAt (ad : U.length+1=b) (bp : b≤p) (le : p<b+w.length) :
    (showWord U b (w.take (p-b))).length+1=p ∧
    showWord U b w=showWord U b (w.take (p-b))++write p (w.drop (p-b)) := by
  have e : b+(w.take (p-b)).length=p := by rw [List.length_take];omega
  refine ⟨by simp [showWord];omega,?_⟩
  conv_lhs => rw [←List.take_append_drop (p-b) w]
  simp only [List.append_assoc,showWord,plus,e]

def turn (b p : ℕ) (w : Word) (m : ℕ) :=
  w.take (p-b)++blocks p (w.drop (p-b)) (2^(m+1))

def faceTurn (b q p : ℕ) (w : Word) :=
  let S := w.drop (p-b)
  if Clear q p S then w++S.map (ren (att q p S.length)) else w

theorem limit (f : Stage U h b (w++[.ptr p])) (bp : b≤p) :
    Branch (showWord U b (w++[.ptr p])) (fun m=>showWord U b (turn b p w m)) := by
  have lo := f.lo
  have lt := f.lt
  apply limit_branch
  intro m
  have v := f.valid
  rw [Flat.snoc] at v ⊢
  obtain ⟨le,e⟩ := node_run (p:=p) (by omega) v m
  have ub := f.addr
  have gt : p<b+w.length := by simp [showWord] at le;omega
  obtain ⟨ln,eq⟩ := Flat.splitAt ub bp gt
  erw [e,eq,show p-1=(showWord U b (w.take (p-b))).length by omega,
    List.take_left,List.drop_left,replicas (by omega)]
  simp only [List.append_assoc,showWord,turn,plus,show b+(w.take (p-b)).length=p by rw [List.length_take];omega]

theorem pair (f : Stage U h b (w++[.pair q p])) (bp : b≤p) :
    Branch (showWord U b (w++[.pair q p])) (fun _=>showWord U b (faceTurn b q p w)) := by
  have v := f.valid
  have s := f.stable
  rw [Flat.snoc] at v s ⊢
  have inc := (rowAt_last v).increasing
  simp [emit,face,Increasing,List.pairwise_cons] at inc
  have ub := f.addr
  have gt : p<b+w.length := by omega
  obtain ⟨ln,eq⟩ := Flat.splitAt ub bp gt
  have len : (showWord U b w).length+1=b+w.length := by simp [showWord];omega
  let S := w.drop (p-b)
  have loc : localWord h b S := fun _ m=>f.localRows _
    (List.mem_append_left _ (List.mem_of_mem_drop m))
  apply face_branch eq ln (by omega : 3<q) (by omega) gt len v s
  · exact fun r m su=>False.elim (by rw [dry loc _ _ m] at su;contradiction)
  · intro c
    have g := (Flat.clear (by omega : 3<q) (le_refl p)).mp c
    unfold faceTurn
    dsimp only
    rw [if_pos g,size,map_write (n:=(w.drop (p-b)).length)
      (by intros;unfold att;split_ifs <;> omega) (by intros;unfold att;split_ifs <;> omega)]
    simp only [showWord,plus,List.append_assoc,
      show b+w.length=p+(w.drop (p-b)).length by rw [List.length_drop];omega]
  intro c
  unfold faceTurn;dsimp only
  rw [if_neg (mt (Flat.clear (by omega : 3<q) (le_refl p)).mpr c)]

#print axioms limit
#print axioms pair
end Flat
end LogicUnity.Lanes.AstraA8.Joint

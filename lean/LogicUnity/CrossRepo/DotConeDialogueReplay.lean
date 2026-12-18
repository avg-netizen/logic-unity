import LogicUnity.CrossRepo.DotConeForestClosure

/-! Ordinary item trees can be replayed after adding arbitrary frames,
provided requests, including owners inside the item, are relocated. -/
namespace LogicUnity.CrossRepo.DotConeDialogueReplay
open Ordinal
open LogicUnity.Lanes.AstraA3 (Zone)
open LogicUnity.CrossRepo.DotConeForest (Term Items Cap Form)
private abbrev O := Ordinal.{0}

private def form (n : ℕ) (o : Form) := o.map (n + ·)
private def cap (n : ℕ) (f : Cap) : Cap := ⟨form n f.form,f.list.lift 0 n⟩
private def ext (u fs : List Cap) := u ++ fs.map (cap u.length)
private theorem cross (t : Term z) (a n d : ℕ) :
    (t.lift a d).lift 0 n = (t.lift 0 n).lift (n+a) d := by
  induction t with
  | req c i k hi hk =>
    simp only [Term.lift,Nat.not_lt_zero,if_false,hi,hk]
    congr 1; split_ifs <;> omega
  | _ => simp_all [Term.lift]

private theorem material {z : Zone} (o : Form) (i : Term z) (k : Items) (n : ℕ) :
    (Term.X o i k).lift 0 n = Term.X (form n o) (i.lift 0 n) (k.lift 0 n) := by
  cases o with
  | none => cases z <;> rfl
  | some c => simp [Term.X,Term.lift,form,Nat.add_comm]

private theorem push (u fs : List Cap) (F : Cap) : ext u (fs++[F]) = ext u fs ++ [cap u.length F] := by
  simp [ext]
private theorem len (u fs : List Cap) : (ext u fs).length = u.length + fs.length := by simp [ext]

private theorem move {z : Zone} {fs o} {t s : Term z} (h : Term.Move fs o t s) (u : List Cap)
    (hn : z = .forest ∨ z = .body → fs ≠ []) :
    Term.Move (ext u fs) (form u.length o) (t.lift 0 u.length) (s.lift 0 u.length) := by
  induction h with
  | node _ ih => exact .node (ih fun h => (Term.under_inner _ h).elim)
  | req _ ih =>
    simp only [Term.lift,Nat.not_lt_zero,if_false]
    rw [Nat.add_comm _ u.length]; exact .req (ih (by simp))
  | unit _ ih =>
    have h := ih (by simp)
    rw [push] at h
    exact .unit h
  | mark _ ih => exact .mark (ih fun _ => hn (.inl rfl))
  | @deep fs _ _ _ _ _ ih =>
    have a := hn (.inr rfl)
    have b := List.length_pos_iff.mpr a
    apply Term.Move.deep
    rw [len,show u.length + fs.length - 1 = u.length + (fs.length-1) by omega]
    exact ih (by simp)
  | unit0 => rw [material]; exact .unit0
  | om => simp only [Term.lift,material,cross]; simpa only [len] using
      (Term.Move.om (fs := ext u _) (own := form u.length _) (i := Term.lift 0 u.length _))
  | @mark0 gs F o l =>
    rw [push,material,cross,←len]
    exact Term.Move.mark0 (gs := ext u gs) (F := cap u.length F)
  | @copy gs F o b =>
    rw [push,material,cross,←len]
    exact Term.Move.copy (gs := ext u gs) (F := cap u.length F)
  | @kf gs F o =>
    simp only [push,Term.lift,material,cross,←len]
    exact Term.Move.kf (gs := ext u gs) (F := cap u.length F)
  | donors n =>
    cases n <;> exact .donors _
  | @reqLeaf z fs o c i h =>
    have l : u.length+c < (ext u fs).length := by rw [len]; omega
    have e : (ext u fs)[u.length+c] = cap u.length fs[c] := by simp [ext]
    have m := Term.Move.reqLeaf (own := form u.length o) (i := i.lift 0 u.length) l
    rw [e,len, Nat.add_sub_add_left] at m
    simp only [Term.lift,Nat.not_lt_zero,if_false,material,cross,Nat.add_comm c u.length]
    exact m

private theorem repLift {z : Zone} (n : ℕ) (f g : Term z → Term z)
    (h : ∀ i, (f i).lift 0 n = g (i.lift 0 n)) (m : ℕ) (t : Term z) :
    (Term.rep f m t).lift 0 n = Term.rep g m (t.lift 0 n) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Term.rep_succ,h,ih,Term.rep_succ]

private theorem lim {z : Zone} {t : Term z} {f} (h : Term.Lim t f) (n : ℕ) :
    Term.Lim (t.lift 0 n) (fun j => (f j).lift 0 n) := by
  induction h with
  | node _ ih => exact .node ih
  | req _ ih => exact .req ih
  | unit _ ih => exact .unit ih
  | mark _ ih => exact .mark ih
  | deep _ ih => exact .deep ih
  | nodeLeaf i k =>
    simp only [repLift n (fun j => .node j k) (fun j => .node j (k.lift 0 n)) (fun _ => rfl)]
    exact .nodeLeaf ..
  | reqLeaf c i k =>
    simp only [repLift n (fun j => .req c j k) (fun j => .req (c+n) j (k.lift 0 n)) (fun _ => by simp [Term.lift]) _ i, Term.lift, Nat.not_lt_zero, if_false]
    exact .reqLeaf ..
  | unitLeaf i k =>
    simp only [repLift n (fun j => .unit j k) (fun j => .unit j (k.lift 0 n)) (fun _ => rfl)]
    exact .unitLeaf ..
  | markLeaf i k =>
    simp only [repLift n (fun j => .mark j k) (fun j => .mark j (k.lift 0 n)) (fun _ => rfl)]
    exact .markLeaf ..
  | copyLeaf i k =>
    simp only [repLift n (fun j => .copy j k) (fun j => .copy j (k.lift 0 n)) (fun _ => rfl)]
    exact .copyLeaf ..

theorem replayMove {t s : Items} (h : Term.Move [] none t s) (u : List Cap) :
    Term.Move u none (t.lift 0 u.length) (s.lift 0 u.length) := by
  have a := move h u (by simp)
  simp only [ext,List.map_nil,List.append_nil] at a
  exact a

theorem replayLim {t : Items} {f} (h : Term.Lim t f) (n : ℕ) :
    Term.Lim (t.lift 0 n) (fun j => (f j).lift 0 n) := lim h n

#print axioms replayMove
#print axioms replayLim
end LogicUnity.CrossRepo.DotConeDialogueReplay

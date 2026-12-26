-- Origin: logic-unity, module LogicUnity.CrossRepo.DotConeOwnerCompositionRename; 80 of 106 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotConeForestSyntax

/-! # DotConeOwnerCompositionRename

14 of the 14 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotConeOwnerComposition:
`rename`, `rename_congr`, `rename_comp`, `rename_id`, `rebase`, `insertAt`, `rename_insertAt`, `rebase_below`,
`rebase_above`, `capture_shift`, `rename_X`, `rename_pending`, `rename_lim`.
-/

namespace LogicUnity.CrossRepo.DotConeOwnerComposition

open LogicUnity.Lanes.AstraA3 (Zone)

open DotConeForest (Term Cap Items)

def rename : Term z → (ℕ → ℕ) → Term z
  | .nil, _ => .nil
  | .node a b, f => .node (rename a f) (rename b f)
  | .unit a b, f => .unit (rename a f) (rename b f)
  | .mark a b, f => .mark (rename a f) (rename b f)
  | .copy a b, f => .copy (rename a f) (rename b f)
  | .req c a b, f => .req (f c) (rename a f) (rename b f)
  | .om a, f => .om (rename a f)
  | .kf, _ => .kf
  | .donors i, _ => .donors i

theorem rename_congr {z : Zone} {f g : ℕ→ℕ} (e : ∀ i,f i=g i) (t : Term z) :
    rename t f=rename t g := by rw [funext e]

theorem rename_comp {z : Zone} (t : Term z) (f g : ℕ→ℕ) :
    rename (rename t f) g = rename t (g ∘ f) := by
  induction t <;> simp_all [rename]

theorem rename_id {z : Zone} (t : Term z) : rename t id=t := by
  induction t <;> simp_all [rename]

def rebase (a m : ℕ) (f : ℕ→ℕ) : ℕ→ℕ :=
  fun i => if i<a then f i else m+(i-a)

def insertAt (a d : ℕ) : ℕ→ℕ := fun i => if i<a then i else i+d

theorem rename_insertAt {z : Zone} (t : Term z) (a d : ℕ) :
    rename t (insertAt a d)=t.lift a d := by
  induction t <;> simp_all [rename,Term.lift,insertAt]

theorem rebase_below {a m f i} (hi : i<a) : rebase a m f i=f i := if_pos hi

theorem rebase_above {a m f i} (hi : a ≤ i) : rebase a m f i=m+(i-a) := if_neg (not_lt.mpr hi)

theorem capture_shift {z : Zone} (t : Term z) {n m c : ℕ} {f : ℕ→ℕ}
    (cn : c ≤ n) (fc : f c ≤ m)
    (low : ∀ i < c, f i < f c) (tail : ∀ i ≥ n, f i=m+(i-n)) :
    rename (t.lift c (n-c)) f =
      (rename t (rebase c (f c) f)).lift (f c) (m-f c) := by
  rw [←rename_insertAt,←rename_insertAt,rename_comp,rename_comp]
  apply rename_congr
  intro i
  by_cases h : i < c
  · have hf := low i h
    simp [Function.comp_apply,insertAt,rebase,h,hf]
  · have nle : n ≤ i+(n-c) := by omega
    have hf : ¬ f c+(i-c) < f c := by omega
    simp only [Function.comp_apply,insertAt,rebase,if_neg h,if_neg hf,tail _ nle]
    omega

theorem rename_X {z : Zone} (o : DotConeForest.Form) (a : Term z) (p : Items) (f : ℕ→ℕ) :
    rename (Term.X o a p) f = Term.X (o.map f) (rename a f) (rename p f) := by
  cases o <;> cases z <;> rfl

theorem rename_pending (n : ℕ) (f : ℕ→ℕ) :
    rename (Term.pending n) f=Term.pending n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem rename_rep {z : Zone} (f : ℕ→ℕ) (a b : Term z → Term z)
    (h : ∀ t, rename (a t) f=b (rename t f)) (n : ℕ) (t : Term z) :
    rename (Term.rep a n t) f=Term.rep b n (rename t f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ,h,ih,Term.rep_succ]

theorem rename_lim {z : Zone} {t : Term z} {g} (h : Term.Lim t g) (f : ℕ→ℕ) :
    Term.Lim (rename t f) (fun n => rename (g n) f) := by
  induction h with
  | node _ ih => exact .node ih
  | req _ ih => exact .req ih
  | unit _ ih => exact .unit ih
  | mark _ ih => exact .mark ih
  | deep _ ih => exact .deep ih
  | nodeLeaf a b =>
    simp only [rename,rename_rep f (fun t=>.node t b) (fun t=>.node t (rename b f)) (fun _=>by simp [rename])]
    exact .nodeLeaf ..
  | reqLeaf c a b =>
    have w (n : ℕ) : rename (Term.rep (fun t=>.req c t b) (2^n) a) f =
        Term.rep (fun t=>.req (f c) t (rename b f)) (2^n) (rename a f) :=
      rename_rep f (fun t=>.req c t b) (fun t=>.req (f c) t (rename b f)) (fun _=>by simp [rename]) _ _
    simp only [rename,w]
    exact .reqLeaf ..
  | unitLeaf a b =>
    simp only [rename,rename_rep f (fun t=>.unit t b) (fun t=>.unit t (rename b f)) (fun _=>by simp [rename])]
    exact .unitLeaf ..
  | markLeaf a b =>
    simp only [rename,rename_rep f (fun t=>.mark t b) (fun t=>.mark t (rename b f)) (fun _=>by simp [rename])]
    exact .markLeaf ..
  | copyLeaf a b =>
    simp only [rename,rename_rep f (fun t=>.copy t b) (fun t=>.copy t (rename b f)) (fun _=>by simp [rename])]
    exact .copyLeaf ..

end LogicUnity.CrossRepo.DotConeOwnerComposition

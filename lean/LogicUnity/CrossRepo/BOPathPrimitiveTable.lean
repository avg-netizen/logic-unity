import LogicUnity.CrossRepo.BOPathPrimitiveSort
import LogicUnity.CrossRepo.BOPathPrimitiveChain

/-!
# Primitive recursion of the full inserted table
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


theorem piece {s T : X → Row} {i l r j : X → ℕ} (u : Primrec s) (v : Primrec T)
    (a : Primrec i) (b : Primrec l) (c : Primrec r) (d : Primrec j) :
    Primrec (fun x => (((s x).take (l x) ++ T x ++ ((s x).drop (l x)).dropLast ++
      List.range' (i x + 1) (r x + 1)),j x)) :=
  (list_append.comp
    (list_append.comp (list_append.comp (list_take.comp b u) v)
      (init.comp (list_drop.comp b u)))
    (span.comp (nat_add.comp a (const 1)) (nat_add.comp c (const 1)))).pair d

theorem shifted {p : X → Pat} {i n : X → ℕ} (u : Primrec p) (a : Primrec i)
    (b : Primrec n) : Primrec (fun x => ((p x).drop (i x)).map (fun r =>
      (r.1.map (fun z => if i x < z then z + n x else z),r.2))) := by
  have f : Primrec (fun q : (X × Row × ℕ) × ℕ =>
      if i q.1.1 < q.2 then q.2 + n q.1.1 else q.2) :=
    Primrec.ite (nat_lt.comp (a.comp (fst.comp fst)) snd)
      (nat_add.comp snd (b.comp (fst.comp fst))) snd
  exact list_map (list_drop.comp a u)
    ((list_map (fst.comp snd) f.to₂).pair (snd.comp snd)).to₂

def rows (p : Pat) (i : ℕ) (T : Row) (r : Row × ℕ) : Pat :=
  let s := r.1
  let l := r.2
  let u := T.length
  p.take (i - 1)
    ++ (List.range u).map (fun k =>
        (s.take l ++ T.take (k + 1) ++ (s.drop l).dropLast ++ List.range' (i + 1) (k + 1),
         l + k + 1))
    ++ [(s.take l ++ T ++ (s.drop l).dropLast ++ List.range' (i + 1) (u + 1), l + u)]
    ++ (p.drop i).map (fun t => (t.1.map (fun x => if i < x then x + u else x), t.2))

theorem rows_pr {p : X → Pat} {i : X → ℕ} {T : X → Row} {r : X → Row × ℕ}
    (u : Primrec p) (a : Primrec i) (v : Primrec T) (b : Primrec r) :
    Primrec (fun x => rows (p x) (i x) (T x) (r x)) := by
  have z := list_length.comp v
  have h := fst.comp b
  have t := snd.comp b
  have q := piece (h.comp (fst (β:=ℕ)))
    (list_take.comp (nat_add.comp snd (const 1)) (v.comp fst))
    (a.comp fst) (t.comp fst) snd (nat_add.comp (nat_add.comp (t.comp fst) snd) (const 1))
  have c := list_map (list_range.comp z) q.to₂
  have d := one (piece h v a t z (nat_add.comp t z))
  have f := list_take.comp (nat_sub.comp a (const 1)) u
  exact list_append.comp (list_append.comp (list_append.comp f c) d) (shifted u a z)

theorem table {p : X → Pat} {i : X → ℕ} {T : X → Row}
    (u : Primrec p) (a : Primrec i) (v : Primrec T) :
    Primrec (fun x => LogicUnity.TrackA.Raw.comp (p x) (i x) (T x)) := by
  have w := sorted.comp v
  have h := list_getElem?.comp u (nat_sub.comp a (const 1))
  have r := option_map h (rows_pr (u.comp fst) (a.comp fst) (w.comp fst) snd).to₂
  apply (Primrec.ite (Primrec.eq.comp (list_length.comp w) (const 0))
    u (option_getD.comp r u)).of_eq
  intro x
  unfold LogicUnity.TrackA.Raw.comp
  dsimp only
  split
  · rfl
  cases (p x)[i x - 1]? <;> rfl

def fill (p : Pat) (i : ℕ) (r : Row × ℕ) : Pat :=
  let s := r.1
  let l := r.2
  LogicUnity.TrackA.Raw.comp p i
    ((chainXs p (s.getD (l-1) 0) (s.getD l 0) (s.getD l 0)).drop 1).dropLast

theorem fill_pr {p : X → Pat} {i : X → ℕ} {r : X → Row × ℕ}
    (u : Primrec p) (a : Primrec i) (b : Primrec r) :
    Primrec (fun x => fill (p x) (i x) (r x)) := by
  have f := (list_getD 0).comp (fst.comp b) (snd.comp b)
  have l := (list_getD 0).comp (fst.comp b) (nat_sub.comp (snd.comp b) (const 1))
  exact table u a (init.comp (list_drop.comp (const 1) (chain u l f f)))

theorem full : Primrec₂ fullcomp := by
  have h : Primrec (fun x : Pat × ℕ => x.1[x.2 - 1]?) :=
    list_getElem?.comp fst (nat_sub.comp snd (const 1))
  have r := option_map h (fill_pr (fst.comp fst) (snd.comp fst) snd).to₂
  apply (option_getD.comp r fst).to₂.of_eq
  intro p i
  unfold fullcomp
  dsimp only
  cases p[i-1]? <;> rfl


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.rows_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.table
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.fill_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.full

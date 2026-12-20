import LogicUnity.CrossRepo.BOPathPrimitiveLists

/-!
# Primitive recursiveness of partial row substitution and copying

No validity premise is needed. The success or failure bit and
the literal output tape are computed together.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


theorem entry {t : X → Row} {l x : X → ℕ}
    (a : Primrec t) (b : Primrec l) (c : Primrec x) :
    Primrec fun z => apEntry (t z) (l z) (x z) := by
  have f := back.comp a (nat_add.comp b (const 1))
  have g := back.comp a (nat_add.comp b (const 2))
  exact Primrec.ite (nat_lt.comp f c) (const none) <|
    Primrec.ite (nat_lt.comp c ((head 0).comp a)) (option_some.comp c) <|
    Primrec.ite (nat_lt.comp c g)
      (Primrec.ite (contains.comp a c)
        (option_some.comp ((list_getD 0).comp a (nat_add.comp (list_idxOf.comp c a) b)))
        (const none))
      (option_some.comp (nat_sub.comp (nat_add.comp (back.comp a (const 2)) c) g))

theorem substitute {s t : X → Row} {l : X → ℕ}
    (v : Primrec s) (a : Primrec t) (b : Primrec l) :
    Primrec fun z => ap (s z) (t z) (l z) := by
  have k := nat_add.comp b (const 2)
  exact Primrec.ite ((nat_lt.comp (list_length.comp a) k).or
    (Primrec.eq.comp (back.comp a k) (const 0))) (const none)
    (mapOpt v (entry (a.comp fst) (b.comp fst) snd).to₂)

theorem copyRow {r : X → Row × ℕ} {t : X → Row} {l : X → ℕ}
    (v : Primrec r) (a : Primrec t) (b : Primrec l) :
    Primrec fun z => (ap (r z).1 (t z) (l z)).map fun s => (s,(r z).2) :=
  option_map (substitute (fst.comp v) a b) (snd.pair ((snd.comp v).comp fst)).to₂

theorem copyWith {p : X → Pat} {t : X → Row} {l : X → ℕ}
    (u : Primrec p) (a : Primrec t) (b : Primrec l) :
    Primrec fun z => copiedWith (p z) (t z) (l z) := by
  have k := nat_add.comp b (const 2)
  have j := back.comp a k
  have w := back.comp a (nat_add.comp b (const 1))
  have q := list_take.comp (nat_sub.comp w j) (list_drop.comp (nat_sub.comp j (const 1)) u)
  exact Primrec.ite ((nat_lt.comp (list_length.comp a) k).or
    (nat_lt.comp j (const 1))) (const none)
    (option_map (mapOpt q (copyRow snd (a.comp fst) (b.comp fst)).to₂)
      (list_append.comp ((init.comp u).comp fst) snd).to₂)

theorem copy : Primrec copied := by
  have q : Primrec (fun p : Pat => p.getLast?.bind (fun r => copiedWith p r.1 r.2)) :=
    option_bind last (copyWith fst (fst.comp snd) (snd.comp snd)).to₂
  apply (Primrec.ite (Primrec.eq.comp list_length (const 2)) (const none) q).of_eq
  intro p
  unfold copied
  split
  · rfl
  cases p.getLast? <;> rfl


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.entry
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.substitute
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.copyWith
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.copy

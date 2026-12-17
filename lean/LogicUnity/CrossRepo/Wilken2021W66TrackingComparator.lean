import LogicUnity.CrossRepo.Wilken2021W65MixedBranchTies
import Mathlib.Data.List.Lex

namespace LogicUnity.CrossRepo.Wilken2021W66TrackingComparator
open Ordinal Order
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W65MixedBranchTies

noncomputable section

abbrev Key := Lex (O × Lex (ℕ × O))

def kKey (x : O) : Key := toLex (x,toLex (0,x))
def nKey (a x : O) : Key := toLex (tEnd a,toLex (1,x))
def primary (k : Key) : O := (ofLex k).1
def tag (k : Key) : ℕ := (ofLex (ofLex k).2).1
def original (k : Key) : O := (ofLex (ofLex k).2).2

def nKeys (a : O) : List O → List Key
  | [] => []
  | x::xs => nKey a x :: nKeys x xs

def rowKeys : List O → List Key
  | [] => []
  | x::xs => kKey x :: nKeys x xs

def keys (r : Grid) : List Key := r.flatMap rowKeys

def ChainLT (r s : Grid) : Prop := keys r < keys s

private def flush (acc : Grid) (row : List O) : Grid :=
  if row=[] then acc else acc++[row]

private def decode (acc : Grid) (row : List O) : List Key → Grid
  | [] => flush acc row
  | k::ks =>
    if tag k=0 then decode (flush acc row) [original k] ks
    else decode acc (row++[original k]) ks

private theorem decode_nKeys (xs : List O) (a : O) (acc : Grid) (r : List O) (rest : List Key) :
    decode acc r (nKeys a xs++rest)=decode acc (r++xs) rest := by
  induction xs generalizing a r with
  | nil => simp [nKeys]
  | cons x xs ih =>
    simp only [nKeys,List.cons_append,decode]
    change (if (1:ℕ)=0 then _ else decode acc (r++[x]) (nKeys x xs++rest))=_
    rw [if_neg (by decide : (1:ℕ)≠0),ih,List.append_assoc,List.singleton_append]

private theorem decode_keys (z : IndexChain) (acc : Grid) (r : List O) :
    decode acc r (keys z.rows)=flush acc r++z.rows := by
  have aux : ∀ g : Grid, (∀ row∈g, row≠[]) → ∀ a row, decode a row (keys g)=flush a row++g := by
    intro g
    induction g with
    | nil => intro _ a row; simp [keys,decode]
    | cons head t ih =>
      intro no a row
      have ne : head≠[] := no _ (by simp)
      cases head with
      | nil => contradiction
      | cons x xs =>
        have ih' := ih (fun row h => no row (by simp [h])) (flush a row) (x::xs)
        simp only [keys,List.flatMap_cons,rowKeys,List.cons_append,decode]
        change (if (0:ℕ)=0 then decode (flush a row) [x] (nKeys x xs++keys t) else _)=_
        rw [if_pos rfl,decode_nKeys,List.singleton_append,ih']
        simp [flush,List.append_assoc]
  exact aux z.rows z.nonemptyRow acc r

theorem keys_injective {r s : IndexChain} (h : keys r.rows=keys s.rows) : r=s := by
  have q := congrArg (decode [] []) h
  rw [decode_keys,decode_keys] at q
  have g : r.rows=s.rows := by simpa [flush] using q
  cases r
  cases s
  cases g
  rfl

theorem chainLT_irrefl (r : Grid) : ¬ ChainLT r r := lt_irrefl _

theorem chainLT_trans {r s t : Grid} : ChainLT r s → ChainLT s t → ChainLT r t := lt_trans

theorem chainLT_trichotomy (r s : IndexChain) :
    ChainLT r.rows s.rows ∨ r=s ∨ ChainLT s.rows r.rows := by
  rcases lt_trichotomy (keys r.rows) (keys s.rows) with h|h|h
  · exact .inl h
  · exact .inr (.inl (keys_injective h))
  · exact .inr (.inr h)

private theorem lex_prefix (p xs ys : List Key) : p++xs< p++ys ↔ xs< ys := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change List.Lex (· < ·) (a::(p++xs)) (a::(p++ys)) ↔ _
    rw [List.lex_cons_iff]
    exact ih

private theorem lex_diff {a b : Key} (h : a≠b) (l r : List Key) :
    a::l< b::r ↔ a< b := by
  change List.Lex (· < ·) (a::l) (b::r) ↔ _
  constructor
  · intro h'
    cases h' with
    | rel d => exact d
    | cons _ => exact (h rfl).elim
  · exact List.Lex.rel

private theorem outer_key_order {p q : Key} (h : primary p≠primary q) :
    p< q ↔ primary p< primary q := by
  constructor
  · intro e
    have A := Prod.Lex.toLex_lt_toLex.1 (show toLex (ofLex p)< toLex (ofLex q) from e)
    cases A with
    | inl a => exact a
    | inr a => exact (h a.1).elim
  · intro e
    exact Prod.Lex.toLex_lt_toLex.2 (.inl e)

private theorem kKey_order {x y : O} (h : x≠y) : kKey x< kKey y ↔ x< y :=
  outer_key_order h

private theorem nKey_order (a x y : O) : nKey a x< nKey a y ↔ x< y := by
  constructor
  · intro h
    have e := Prod.Lex.toLex_lt_toLex.1 h
    cases e with
    | inl b => exact (lt_irrefl _ b).elim
    | inr b =>
      have f := Prod.Lex.toLex_lt_toLex.1 b.2
      cases f with
      | inl z => exact (lt_irrefl _ z).elim
      | inr z => exact z.2
  · intro h
    exact Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl,Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl,h⟩)⟩)

private theorem keys_append (p r : Grid) : keys (p++r)=keys p++keys r := by
  simp [keys,List.flatMap_append]

private theorem nKeys_split (a : O) (p : List O) (x : O) (xs : List O) :
    nKeys a (p++x::xs)=nKeys a p++nKey ((a::p).getLastD 0) x::nKeys x xs := by
  induction p generalizing a with
  | nil => rfl
  | cons b p ih =>
    simp only [List.cons_append,nKeys]
    rw [ih]
    rfl

private theorem rowKeys_split {p : List O} (h : p≠[]) (x : O) (xs : List O) :
    rowKeys (p++x::xs)=rowKeys p++nKey (p.getLastD 0) x::nKeys x xs := by
  cases p with
  | nil => contradiction
  | cons a p => simp [rowKeys,nKeys_split]

theorem proper_row_prefix (p : Grid) (x : O) (xs : List O) (r : Grid) :
    ChainLT p (p++(x::xs)::r) := by
  rw [ChainLT,keys_append]
  have h : ([] : List Key) < keys ((x::xs)::r) := List.Lex.nil
  simpa only [List.append_nil] using (lex_prefix (keys p) [] _).2 h

theorem proper_column_prefix (p : Grid) {s : List O} (hs : s≠[])
    (x : O) (xs : List O) (r : Grid) :
    ChainLT (p++[s]) (p++(s++x::xs)::r) := by
  rw [ChainLT,keys_append,keys_append,lex_prefix]
  simp only [keys,List.flatMap_cons,List.flatMap_nil,List.append_nil,rowKeys_split hs,List.append_assoc,List.cons_append]
  simpa only [List.append_nil] using (lex_prefix (rowKeys s) [] _).2 List.Lex.nil

theorem differing_row_heads (p : Grid) {x y : O} (h : x≠y)
    (xs ys : List O) (r s : Grid) :
    ChainLT (p++(x::xs)::r) (p++(y::ys)::s) ↔ x< y := by
  rw [ChainLT,keys_append,keys_append,lex_prefix]
  simp only [keys,List.flatMap_cons,rowKeys,List.cons_append]
  have ne : kKey x≠kKey y := fun e => h (congrArg primary e)
  rw [lex_diff ne,kKey_order h]

theorem differing_nu_columns (p : Grid) {s : List O} (hs : s≠[])
    {x y : O} (h : x≠y) (xs ys : List O) (u t : Grid) :
    ChainLT (p++(s++x::xs)::u) (p++(s++y::ys)::t) ↔ x< y := by
  rw [ChainLT,keys_append,keys_append,lex_prefix]
  simp only [keys,List.flatMap_cons,rowKeys_split hs,List.append_assoc,List.cons_append]
  have ne : nKey (s.getLastD 0) x≠nKey (s.getLastD 0) y := fun e => h (congrArg original e)
  rw [lex_prefix,lex_diff ne,nKey_order]

theorem mixed_kappa_before_nu (p : Grid) {s : List O} (hs : s≠[]) (y z : O)
    (ys zs : List O) (u t : Grid)
    (nu : NuRegularRows (p++(s++y::ys)::u))
    (kLong : KappaRegularRows (p++(s++y::ys)::u))
    (kShort : KappaRegularRows (p++s::(z::zs)::t)) :
    ChainLT (p++s::(z::zs)::t) (p++(s++y::ys)::u) ↔ z< tEnd (s.getLastD 0) := by
  have h := mixed_branch_keys_ne p hs y z ys zs u t nu kLong kShort
  rw [ChainLT,keys_append,keys_append,lex_prefix]
  simp only [keys,List.flatMap_cons,rowKeys_split hs,List.append_assoc,List.cons_append]
  rw [lex_prefix]
  have ne : kKey z≠nKey (s.getLastD 0) y := fun e => h (congrArg primary e)
  change kKey z :: _ < nKey (s.getLastD 0) y :: _ ↔ _
  rw [lex_diff ne]
  exact outer_key_order h

theorem mixed_nu_before_kappa (p : Grid) {s : List O} (hs : s≠[]) (y z : O)
    (ys zs : List O) (u t : Grid)
    (nu : NuRegularRows (p++(s++y::ys)::u))
    (kLong : KappaRegularRows (p++(s++y::ys)::u))
    (kShort : KappaRegularRows (p++s::(z::zs)::t)) :
    ChainLT (p++(s++y::ys)::u) (p++s::(z::zs)::t) ↔ tEnd (s.getLastD 0)< z := by
  have h := (mixed_branch_keys_ne p hs y z ys zs u t nu kLong kShort).symm
  rw [ChainLT,keys_append,keys_append,lex_prefix]
  simp only [keys,List.flatMap_cons,rowKeys_split hs,List.append_assoc,List.cons_append]
  rw [lex_prefix]
  have ne : nKey (s.getLastD 0) y≠kKey z := fun e => h (congrArg primary e)
  change nKey (s.getLastD 0) y :: _ < kKey z :: _ ↔ _
  rw [lex_diff ne]
  exact outer_key_order h

/-- The printed first-divergence clauses. The two witnesses for a
proper prefix split at a row boundary or inside the last row. -/
inductive PrintedLT : Grid → Grid → Prop where
  | rowPrefix (p : Grid) (x : O) (xs : List O) (v : Grid) :
      PrintedLT p (p++(x::xs)::v)
  | columnPrefix (p : Grid) (s : List O) (hs : s≠[]) (x : O) (xs : List O) (v : Grid) :
      PrintedLT (p++[s]) (p++(s++x::xs)::v)
  | rowHead (p : Grid) (x y : O) (h : x<y) (xs ys : List O) (u v : Grid) :
      PrintedLT (p++(x::xs)::u) (p++(y::ys)::v)
  | column (p : Grid) (s : List O) (hs : s≠[]) (x y : O) (h : x<y)
      (xs ys : List O) (u v : Grid) :
      PrintedLT (p++(s++x::xs)::u) (p++(s++y::ys)::v)
  | mixedK (p : Grid) (s : List O) (hs : s≠[]) (y z : O)
      (h : z<tEnd (s.getLastD 0)) (ys zs : List O) (u t : Grid) :
      PrintedLT (p++s::(z::zs)::t) (p++(s++y::ys)::u)
  | mixedN (p : Grid) (s : List O) (hs : s≠[]) (y z : O)
      (h : tEnd (s.getLastD 0)<z) (ys zs : List O) (u t : Grid) :
      PrintedLT (p++(s++y::ys)::u) (p++s::(z::zs)::t)

def WeakRegular (r : Grid) : Prop := NuRegularRows r ∧ KappaRegularRows r

theorem printed_to_key {r s : Grid} (l : WeakRegular r) (m : WeakRegular s)
    (h : PrintedLT r s) : ChainLT r s := by
  cases h with
  | rowPrefix p x xs v => exact proper_row_prefix _ x xs v
  | columnPrefix p s hs x xs v => exact proper_column_prefix p hs x xs v
  | rowHead p x y lt xs ys u v => exact (differing_row_heads p lt.ne xs ys u v).2 lt
  | column p s hs x y lt xs ys u v => exact (differing_nu_columns p hs lt.ne xs ys u v).2 lt
  | mixedK p s hs y z h ys zs u t => exact (mixed_kappa_before_nu p hs y z ys zs u t m.1 m.2 l.2).2 h
  | mixedN p s hs y z h ys zs u t => exact (mixed_nu_before_kappa p hs y z ys zs u t l.1 l.2 m.2).2 h

private inductive Split {A : Type*} : List A → List A → Prop where
  | same (s : List A) : Split s s
  | shorter (p : List A) (x : A) (xs : List A) : Split p (p++x::xs)
  | longer (p : List A) (x : A) (xs : List A) : Split (p++x::xs) p
  | diff (p : List A) (x y : A) (h : x≠y) (xs ys : List A) : Split (p++x::xs) (p++y::ys)

private theorem split_cons {A : Type*} (a : A) {l r : List A} (h : Split l r) :
    Split (a::l) (a::r) := by
  cases h with
  | same x => exact .same _
  | shorter x y ys => exact .shorter (a::l) y ys
  | longer x y ys => exact .longer (a::r) y ys
  | diff p x y ne xs ys => exact .diff (a::p) x y ne xs ys

private theorem split_lists {A : Type*} (l r : List A) : Split l r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact .same _
    | cons b r => exact .shorter [] b r
  | cons a l ih =>
    cases r with
    | nil => exact .longer [] a l
    | cons b r =>
      by_cases e : a=b
      · subst b
        exact split_cons a (ih r)
      · exact .diff [] a b e l r

private theorem printed_of_key_aux {r s : Grid}
    (rn : ∀ row∈r, row≠[]) (sn : ∀ row∈s, row≠[])
    (R : WeakRegular r) (S : WeakRegular s) (lt : ChainLT r s) : PrintedLT r s := by
  have opposite {r s : Grid} (a : ChainLT r s) (b : ChainLT s r) : False :=
    chainLT_irrefl r (chainLT_trans a b)
  cases split_lists r s with
  | same r => exact (chainLT_irrefl r lt).elim
  | shorter p row v =>
    have h : row≠[] := sn _ (by simp)
    cases row with
    | nil => contradiction
    | cons x xs => exact .rowPrefix r x xs v
  | longer p row v =>
    have h : row≠[] := rn _ (by simp)
    cases row with
    | nil => contradiction
    | cons x xs => exact (opposite lt (proper_row_prefix s x xs v)).elim
  | diff p a b h u v =>
    have ha : a≠[] := rn _ (by simp)
    have hb : b≠[] := sn _ (by simp)
    cases split_lists a b with
    | same a => exact (h rfl).elim
    | shorter common y ys =>
      cases u with
      | nil => exact .columnPrefix p a ha y ys v
      | cons zrow t =>
        have non : zrow≠[] := rn _ (by simp)
        cases zrow with
        | nil => contradiction
        | cons z zs =>
          exact .mixedK p a ha y z
            ((mixed_kappa_before_nu p ha y z ys zs v t S.1 S.2 R.2).1 lt) ys zs v t
    | longer common y ys =>
      cases v with
      | nil => exact (opposite lt (proper_column_prefix p hb y ys u)).elim
      | cons zrow t =>
        have non : zrow≠[] := sn _ (by simp)
        cases zrow with
        | nil => contradiction
        | cons z zs =>
          exact .mixedN p b hb y z
            ((mixed_nu_before_kappa p hb y z ys zs u t R.1 R.2 S.2).1 lt) ys zs u t
    | diff common x y ne xs ys =>
      by_cases empty : common=[]
      · subst common
        exact .rowHead p x y ((differing_row_heads p ne xs ys u v).1 lt) xs ys u v
      · exact .column p common empty x y ((differing_nu_columns p empty ne xs ys u v).1 lt)
          xs ys u v

theorem printed_iff_key (r s : IndexChain) (R : WeakRegular r.rows) (S : WeakRegular s.rows) :
    PrintedLT r.rows s.rows ↔ ChainLT r.rows s.rows :=
  ⟨printed_to_key R S,printed_of_key_aux r.nonemptyRow s.nonemptyRow R S⟩

theorem printed_strict_total (r s : IndexChain) (R : WeakRegular r.rows) (S : WeakRegular s.rows) :
    PrintedLT r.rows s.rows ∨ r=s ∨ PrintedLT s.rows r.rows := by
  rcases chainLT_trichotomy r s with l|e|l
  · exact .inl ((printed_iff_key r s R S).2 l)
  · exact .inr (.inl e)
  · exact .inr (.inr ((printed_iff_key s r S R).2 l))

theorem printed_trans (r s t : IndexChain)
    (R : WeakRegular r.rows) (S : WeakRegular s.rows) (T : WeakRegular t.rows)
    (h : PrintedLT r.rows s.rows) (g : PrintedLT s.rows t.rows) : PrintedLT r.rows t.rows :=
  (printed_iff_key r t R T).2 (chainLT_trans (printed_to_key R S h) (printed_to_key S T g))

end
end LogicUnity.CrossRepo.Wilken2021W66TrackingComparator

open LogicUnity.CrossRepo.Wilken2021W66TrackingComparator
#print axioms keys_injective
#print axioms chainLT_trans
#print axioms chainLT_trichotomy
#print axioms proper_row_prefix
#print axioms proper_column_prefix
#print axioms differing_row_heads
#print axioms differing_nu_columns
#print axioms mixed_kappa_before_nu
#print axioms mixed_nu_before_kappa
#print axioms printed_iff_key
#print axioms printed_strict_total
#print axioms printed_trans

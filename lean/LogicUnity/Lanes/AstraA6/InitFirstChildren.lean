import LogicUnity.Lanes.AstraA6.InitFirstLimit

/-! The initial fundamental step at the original p_init first limit
repeats one fixed-prefix eight-entry row. No normalization of those
children is assumed. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

def fixedStemRows (s : Row) (l a : ℕ) : ℕ → Pat
  | 0 => []
  | k+1 => fixedStemRows s l a k ++ [(s++[a+k,a+k+1],l)]

theorem fixedStemRows_length (s : Row) (l a k : ℕ) :
    (fixedStemRows s l a k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fixedStemRows,ih]

private theorem fixedStemRows_append (s : Row) (l a k d : ℕ) :
    fixedStemRows s l a k ++ fixedStemRows s l (a+k) d = fixedStemRows s l a (k+d) := by
  induction d with
  | zero => simp [fixedStemRows]
  | succ d ih => simp [fixedStemRows,←List.append_assoc,ih,Nat.add_assoc]

private theorem fixedStemRows_bound {s : Row} {a l k : ℕ} (hs : ∀ x∈s,x<a)
    {r : Row × ℕ} (hr : r∈fixedStemRows s l a k) : ∀ x∈r.1,x≤a+k := by
  induction k with
  | zero => simp [fixedStemRows] at hr
  | succ k ih =>
    rw [fixedStemRows] at hr
    rcases List.mem_append.mp hr with hr|hr
    · intro x hx
      exact (ih hr x hx).trans (by omega)
    · obtain rfl := List.mem_singleton.mp hr
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact (hs x hx).le.trans (by omega)
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl <;> omega

private theorem fixedStemRows_shift {s : Row} {a l : ℕ} (hs : ∀ x∈s,x<a) (k d : ℕ) :
    (fixedStemRows s l a k).map (shRow a d)=fixedStemRows s l (a+d) k := by
  have same : s.map (sh a d)=s := by
    calc s.map (sh a d) = s.map id :=
           List.map_congr_left (fun x hx=>if_pos (hs x hx))
      _ = s := List.map_id s
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fixedStemRows,List.map_append,List.map_cons,List.map_nil,ih,shRow,Prod.fst,Prod.snd]
    simp only [List.map_append,same,List.map_cons,List.map_nil,sh,
      if_neg (show ¬ a+k<a by omega),if_neg (show ¬ a+k+1<a by omega)]
    rw [show a+k+d=a+d+k by omega,show a+k+1+d=a+d+k+1 by omega]

theorem Estep_fixedStemRows {U : Pat} {s : Row} {l a : ℕ} (hU : U.length+1=a)
    (ha : 3≤a) (hs : ∀ x∈s,x<a) (k : ℕ) :
    Estep a (U++fixedStemRows s l a k)=some (U++fixedStemRows s l a (k+k)) := by
  have len : (U++fixedStemRows s l a k).length+1=a+k := by
    simp only [List.length_append,fixedStemRows_length]
    omega
  unfold Estep
  rw [←fixedStemRows_append,←List.append_assoc]
  apply copied_snoc hU (by simp [fixedStemRows_length]) (by omega)
  rw [←fixedStemRows_shift hs k k]
  apply optMap_eq_map
  intro r hr
  rw [len,show (U++fixedStemRows s l a k).length+2=a+k+1 by omega,
    ap_shift (by omega : 0<a) (fixedStemRows_bound hs hr)]
  rfl

theorem Eiter_fixedStemRows {U : Pat} {s : Row} {l a : ℕ} (hU : U.length+1=a)
    (ha : 3≤a) (hs : ∀ x∈s,x<a) (m k : ℕ) :
    Eiter a m (U++fixedStemRows s l a k)=some (U++fixedStemRows s l a (k*2^m)) := by
  induction m generalizing k with
  | zero => simp [Eiter]
  | succ m ih =>
    rw [Eiter,Estep_fixedStemRows hU ha hs,Option.bind_some,ih]
    congr 3
    ring

def initChildRows (m : ℕ) : Pat := fixedStemRows [64,65,66,67,68,69] 4 70 (2^m)

/-- Exact fundamental children at all indices: the 69-row prefix is
fixed and the suffix is a block of precisely 2^m four-step rows. -/
theorem E_firstInitLimit (m : ℕ) :
    E firstInitLimit m=some (firstInitPrefix++initChildRows m) := by
  have Eq : firstInitLimit=(firstInitPrefix++[([64,65,66,67,68,69,70,71],4)])++[nodeRow 70 71] := by
    simpa only [List.append_assoc,List.singleton_append] using firstInitLimit_suffix
  rw [Eq,E_concat]
  change Eiter 70 m (firstInitPrefix++fixedStemRows [64,65,66,67,68,69] 4 70 1)=_
  rw [Eiter_fixedStemRows (by rw [firstInitPrefix_length]) (by decide) (by decide),one_mul]
  rfl

private theorem init_moves_iff {p q : Pat} {n : ℕ} {α : Ordinal.{0}} (step : moves n p=some q) :
    HasRankRaw p α ↔ HasRankRaw q α := by
  induction n generalizing p with
  | zero=>obtain rfl := Option.some.inj step; exact Iff.rfl
  | succ n ih=>
    simp only [moves] at step
    split at step
    · next kind =>
      obtain ⟨x,Mx,tail⟩ := Option.bind_eq_some_iff.mp step
      rw [←ih tail]
      constructor
      · intro h
        cases h with
        | zero c | del c _ | succ c _ | lim _ _ c _ _ => rw [kind] at c; cases c
        | trans _ e h => exact Option.some.inj (e.symm.trans Mx) ▸ h
      · exact HasRankRaw.trans kind Mx
    · contradiction

/-- The rank of the original p_init is exactly the supremum of the
ranks of the explicit repeated-stem children, if they all have ranks. -/
theorem init_rank_iff_stem_children {α : Ordinal.{0}} :
    HasRankRaw Named.init α ↔
      ∃ f : ℕ→Ordinal.{0},
        (∀ m, HasRankRaw (firstInitPrefix++initChildRows (m+1)) (f m)) ∧ α=⨆ m, f m := by
  rw [init_moves_iff init_moves_first_limit]
  constructor
  · intro h
    cases h with
    | zero c | del c _ | succ c _ | trans c _ _ => rw [firstInitLimit_case] at c; cases c
    | lim f q _ eq rank =>
      refine ⟨f,fun m=>?_,rfl⟩
      exact Option.some.inj ((eq m).symm.trans (E_firstInitLimit (m+1))) ▸ rank m
  · rintro ⟨f,rank,rfl⟩
    exact HasRankRaw.lim f (fun m=>firstInitPrefix++initChildRows (m+1)) firstInitLimit_case
      (fun m=>E_firstInitLimit (m+1)) rank

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.E_firstInitLimit

#print axioms LogicUnity.Lanes.AstraA6.init_rank_iff_stem_children

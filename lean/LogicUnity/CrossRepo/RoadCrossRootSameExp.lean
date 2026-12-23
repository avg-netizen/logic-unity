import LogicUnity.CrossRepo.RoadCrossRootSamePlan

/-!
# CROSS-ROOT: the exponent of a sequence of rows, computed

`exN n l y`: `n+1` enclosing starts, `l` the targets of the rows (0 is the cut), `y` the exponent so far. It is a
notation below `ε₀`; `Moves.every_exp` puts it into the law for any sequence of rows, `every_cmp` compares two
sequences after the same word.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
/-- `ω^y`. -/
def powN (y : NONote) : NONote := ⟨.oadd y.1 1 0,@ONote.NF.oadd y.1 0 y.2 1 ONote.NFBelow.zero⟩
theorem powN_repr (y : NONote) : (powN y).repr = (ω:O)^y.repr := by
  change ONote.repr (.oadd y.1 1 0) = _
  simp [ONote.repr,NONote.repr]

def natN (n : ℕ) : NONote := ⟨ONote.ofNat n,inferInstance⟩
theorem natN_repr (n : ℕ) : (natN n).repr = ((n:ℕ):O) := ONote.repr_ofNat n

def mulN (x y : NONote) : NONote := ⟨x.1*y.1,@ONote.mul_nf x.1 y.1 x.2 y.2⟩
theorem mulN_repr (x y : NONote) : (mulN x y).repr = x.repr*y.repr := @ONote.repr_mul x.1 y.1 x.2 y.2

/-- The number of rows to the current start up to the last one, and the targets after it, seen from the next start. -/
def splitR : List ℕ → ℕ × List ℕ
  | [] => (0,[])
  | 0::l => ((splitR l).1+1,(splitR l).2)
  | (t+1)::l => if (splitR l).1 = 0 then (0,t::(splitR l).2) else splitR l

/-- The exponent. -/
def exN : ℕ → List ℕ → NONote → NONote
  | 0, l, y => mulN y (powN (natN (splitR l).1))
  | n+1, l, y => exN n (splitR l).2 (powN (mulN y (powN (natN (splitR l).1))))

/-- The targets of the rows among the posts. -/
def skR : List Post → List ℕ
  | [] => []
  | .inl t::l => t::skR l
  | .inr _::l => skR l

theorem skR_append : ∀ l l' : List Post, skR (l ++ l') = skR l ++ skR l'
  | [], _ => rfl
  | .inl t::l, l' => by rw [List.cons_append,skR,skR,skR_append l,List.cons_append]
  | .inr c::l, l' => by rw [List.cons_append,skR,skR,skR_append l]

def cntP : Option (List Post) → ℕ
  | none => 0
  | some p => zp p+1

theorem split_up : ∀ s : List Post, splitR (skR (s.map posU)) = (0,skR s)
  | [] => rfl
  | .inl t::s => by rw [List.map_cons,posU,skR,splitR,split_up s,if_pos rfl,skR]
  | .inr c::s => by rw [List.map_cons,posU,skR,split_up s,skR]

theorem split_plan : ∀ (x : Option (List Post)) (s : List Post),
    splitR (skR (phP x ++ s.map posU)) = (cntP x,skR s)
  | none, s => split_up s
  | some [], s => by
    change splitR (0::skR (s.map posU)) = _
    rw [splitR,split_up s]; rfl
  | some (.inl 0::p), s => by
    change splitR (0::skR (phP (some p) ++ s.map posU)) = _
    rw [splitR,split_plan (some p) s]; rfl
  | some (.inl (t+1)::p), s => by
    change splitR ((t+1)::skR (phP (some p) ++ s.map posU)) = _
    rw [splitR,split_plan (some p) s]
    exact if_neg (Nat.succ_ne_zero _)
  | some (.inr c::p), s => by
    change splitR (skR (phP (some p) ++ s.map posU)) = _
    rw [split_plan (some p) s]; rfl

theorem phO_cnt (x : Option (List Post)) (y : O) : phO x y = y*(ω:O)^((cntP x : ℕ):O) := by
  cases x with
  | none => rw [phO,cntP,Nat.cast_zero,opow_zero,mul_one]
  | some p => rfl

theorem exN_nil : ∀ (n : ℕ) (y : NONote), (exN n [] y).repr = twr n y.repr
  | 0, y => by
    rw [exN,mulN_repr,powN_repr,natN_repr]
    change y.repr*(ω:O)^((0:ℕ):O) = y.repr
    rw [Nat.cast_zero,opow_zero,mul_one]
  | n+1, y => by
    change (exN n [] _).repr = _
    rw [exN_nil n,powN_repr,mulN_repr,powN_repr,natN_repr]
    change twr n ((ω:O)^(y.repr*(ω:O)^((0:ℕ):O))) = _
    rw [Nat.cast_zero,opow_zero,mul_one]; rfl

/-- **The notation is the exponent** of the plan. -/
theorem exN_plan : ∀ (P : Plan) (n : ℕ) (y : NONote), P.length ≤ n+1 →
    (exN n (skR (plP P)) y).repr = plO n P y.repr
  | [], n, y, _ => by
    change (exN n [] y).repr = _
    rw [exN_nil]; cases n <;> rfl
  | x::xs, 0, y, len => by
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at len; omega)
    rw [plP,exN,split_plan,mulN_repr,powN_repr,natN_repr,plO,phO_cnt]
  | x::xs, n+1, y, len => by
    rw [plP,exN,split_plan]
    dsimp only
    rw [exN_plan xs n _ (by rw [List.length_cons] at len; omega),powN_repr,mulN_repr,powN_repr,natN_repr,
      plO,phO_cnt]

/-- **Every sequence of rows**, with its computed exponent; only the targets of the rows enter. -/
theorem Moves.every_exp (n : ℕ) (L : ℕ → Lvl) (b : Mw) (cl : ∀ i, i < n+1 → none ∈ (L i).2) (l : List Post)
    (lt : ∀ t, .inl t ∈ l → t ≤ n+1) {S : ℕ → Pat}
    (hS : ∀ j, S j = fr (n+1) L b.1.1 j ++ poR (opens n L j) l (j+(fr (n+1) L b.1.1 j).length)) :
    ∃ h : O → O, Moves S h ∧ ∀ (k : List Post) (t : ℕ), t ≤ n → (∀ t, .inl t ∈ k → t ≤ n+1) →
      (∀ w : Mw, .inr w ∈ k → ∀ r, w.1.2 r ≤ h r) →
        Moves (fun j => S j ++ poR (opens n L j) (.inl 0::(k ++ [.inl t])) (j+(S j).length))
          (powF h (exN n (skR k ++ [t]) (powN (natN (zp l+1)))).repr) := by
  obtain ⟨h,mS,all⟩ := Moves.plan n L b cl l lt hS
  refine ⟨h,mS,fun k t ht hk hw => ?_⟩
  obtain ⟨P,hP,len⟩ := plan_exists t k
  have p := all P (by omega) (fun s q => ?_) fun w q => ?_
  · have e := exN_plan P n (powN (natN (zp l+1))) (by omega)
    rw [hP,skR_append,powN_repr,natN_repr] at e
    change (exN n (skR k ++ [t]) _).repr = _ at e
    rw [e]
    rwa [hP] at p
  · rw [hP] at q
    rcases List.mem_append.mp q with q|q
    · exact hk s q
    · obtain rfl := Sum.inl.inj (List.mem_singleton.mp q); omega
  · rw [hP] at q
    rcases List.mem_append.mp q with q|q
    · exact hw w q
    · cases List.mem_singleton.mp q

/-- Two sequences after one word: the notations decide which action is at most the other. -/
theorem every_cmp {h : O → O} (m : Monotone h) (i : ∀ r, r ≤ h r) {x y : NONote}
    (c : NONote.cmp x y ≠ .gt) (r : O) : powF h x.repr r ≤ powF h y.repr r := by
  have q := NONote.cmp_compares x y
  cases e : NONote.cmp x y with
  | lt => rw [e] at q; exact powF_le m i (le_of_lt q) r
  | eq => rw [e] at q; have q : x = y := q; rw [q]
  | gt => exact absurd e c

/-- Examples with three enclosing starts and one row to the cut before; each action is at most the next. In
order: nothing more; a row to the second start; to the first; the first and then the second; twice the first; one
more row to the cut; the first, then the cut again. The third start is the outermost: a last row to it is an
ordinary closing and not part of the law, so `exN` must not be used for it. -/
theorem exN_chain : (([[],[2],[1],[1,2],[1,1],[0],[1,0]] : List (List ℕ)).map fun l => exN 2 l (powN (natN 1))).Pairwise
    (fun x y => NONote.cmp x y ≠ .gt) := by decide +kernel
theorem exN_facts : NONote.cmp (exN 2 [2] (powN (natN 1))) (exN 2 [1] (powN (natN 1))) = .lt ∧
    NONote.cmp (exN 2 [1] (powN (natN 1))) (exN 2 [1,1] (powN (natN 1))) = .lt ∧
    NONote.cmp (exN 2 [1,1] (powN (natN 1))) (exN 2 [0] (powN (natN 1))) = .lt ∧
    exN 2 [1,0] (powN (natN 1)) = exN 2 [0] (powN (natN 1)) := by decide +kernel

/-! ## Rows to the outermost start at the end -/

theorem Moves.closes {h : O → O} {T : ℕ → Pat} {e : O} (m : Monotone h) (i : ∀ r, r ≤ h r)
    (hT : Moves T (powF h e)) : ∀ u : ℕ, Moves (fun j => T j ++ rowsTo j (j+(T j).length) u) (powF h (e+(u:O)))
  | 0 => by simpa only [rowsTo,List.append_nil,Nat.cast_zero,add_zero] using hT
  | u+1 => by
    have p := (Moves.closes m i hT u).cap
    have e1 : limF (powF h (e+(u:O))) = powF h (e+((u+1 : ℕ):O)) := by
      funext r; rw [Nat.cast_succ,← add_assoc,powF_succ m i]
    rw [e1] at p
    refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) p
    rw [capStep,rowsTo_last,List.length_append,rowsTo_length,List.append_assoc,Nat.add_assoc]

/-- Any list of targets: rows to the outermost start at the end, and before them a last row further in or none. -/
theorem outer_split (n : ℕ) (r : List ℕ) (b : ∀ t ∈ r, t ≤ n+1) : ∃ (r0 : List ℕ) (u : ℕ),
    r = r0 ++ List.replicate u (n+1) ∧ (r0 = [] ∨ ∃ k t, t ≤ n ∧ r0 = k ++ [t]) := by
  induction r using List.reverseRecOn with
  | nil => exact ⟨[],0,rfl,.inl rfl⟩
  | append_singleton l t ih =>
    rcases Nat.lt_or_eq_of_le (b t (List.mem_append_right _ (List.mem_singleton_self _))) with q|rfl
    · exact ⟨l ++ [t],0,by simp,.inr ⟨l,t,Nat.lt_succ_iff.mp q,rfl⟩⟩
    · obtain ⟨r0,u,e,h⟩ := ih fun t q => b t (List.mem_append_left _ q)
      exact ⟨r0,u+1,by rw [e,List.append_assoc,← List.replicate_succ'],h⟩

theorem skR_inl : ∀ r : List ℕ, skR (r.map .inl) = r
  | [] => rfl
  | t::r => by rw [List.map_cons,skR,skR_inl r]

theorem poR_outer (n : ℕ) (L : ℕ → Lvl) (j : ℕ) : ∀ (u p : ℕ),
    poR (opens n L j) ((List.replicate u (n+1)).map .inl) p = rowsTo j p u
  | 0, _ => rfl
  | u+1, p => by
    rw [List.replicate_succ,List.map_cons,poR,opens_last,poR_outer n L j u,rowsTo]

/-- **Every list of rows** after the word, the first one to the cut: the action is a computed power. -/
theorem Moves.all_rows (n : ℕ) (L : ℕ → Lvl) (b : Mw) (cl : ∀ i, i < n+1 → none ∈ (L i).2) (l : List Post)
    (lt : ∀ t, .inl t ∈ l → t ≤ n+1) {S : ℕ → Pat}
    (hS : ∀ j, S j = fr (n+1) L b.1.1 j ++ poR (opens n L j) l (j+(fr (n+1) L b.1.1 j).length)) :
    ∃ h : O → O, Moves S h ∧ ∀ r : List ℕ, (∀ t ∈ r, t ≤ n+1) → ∃ (r0 : List ℕ) (u : ℕ),
      r = r0 ++ List.replicate u (n+1) ∧ (r0 = [] ∨ ∃ k t, t ≤ n ∧ r0 = k ++ [t]) ∧
        Moves (fun j => S j ++ poR (opens n L j) ((0::r).map .inl) (j+(S j).length))
          (powF h ((exN n r0 (powN (natN (zp l+1)))).repr+(u:O))) := by
  obtain ⟨h,mS,all⟩ := Moves.plan n L b cl l lt hS
  refine ⟨h,mS,fun r br => ?_⟩
  obtain ⟨r0,u,e,c⟩ := outer_split n r br
  refine ⟨r0,u,e,c,?_⟩
  have base : Moves (fun j => S j ++ poR (opens n L j) ((0::r0).map .inl) (j+(S j).length))
      (powF h (exN n r0 (powN (natN (zp l+1)))).repr) := by
    have pl : ∃ P : Plan, plP P = r0.map .inl ∧ P.length ≤ n+1 := by
      rcases c with rfl|⟨k,t,ht,rfl⟩
      · exact ⟨[],rfl,Nat.zero_le _⟩
      · obtain ⟨P,hP,len⟩ := plan_exists t (k.map .inl)
        exact ⟨P,by rw [hP,List.map_append]; rfl,by omega⟩
    obtain ⟨P,hP,len⟩ := pl
    have p := all P len (fun t q => by
      rw [hP] at q
      obtain ⟨t',q',w⟩ := List.mem_map.mp q
      obtain rfl := Sum.inl.inj w
      exact br _ (by rw [e]; exact List.mem_append_left _ q')) fun w q => by
        rw [hP] at q
        obtain ⟨_,_,w⟩ := List.mem_map.mp q
        cases w
    have v := exN_plan P n (powN (natN (zp l+1))) len
    rw [hP,skR_inl,powN_repr,natN_repr] at v
    rw [v,List.map_cons,← hP]
    exact p
  have q := Moves.closes mS.mono mS.le base u
  refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) q
  rw [e,← List.cons_append,List.map_append,poR_append,poR_outer,List.length_append,List.append_assoc,Nat.add_assoc]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

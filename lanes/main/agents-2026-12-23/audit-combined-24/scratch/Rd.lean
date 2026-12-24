import LogicUnity.CrossRepo.RoadWeakBaseRcmGood
open Lean Elab Command LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Rcm
-- The constants on which the DEFINITION of RCv rests: types and values of definitions, only the types of theorems (a function given by `choose` is fixed by such a type).
def used (e : Expr) : Array Name := e.getUsedConstants
run_cmd do
  let env ← getEnv
  let mut todo : List Name := [``Rcm.RCv]
  let mut seen : NameSet := {}
  let mut own : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.head!; todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.find? c | continue
    if (`LogicUnity).isPrefixOf c then own := own.push c
    let mut u := used i.type
    match i with
    | .defnInfo d => u := u ++ used d.value
    | .thmInfo _ => pure ()
    | .inductInfo d => u := u ++ d.ctors.toArray
    | _ => pure ()
    for x in u do todo := x :: todo
  logInfo m!"{toString own.size} constants of the project: {toString own.toList}"
  for b in [``prs, ``srcT, ``can, ``cp, ``cE, ``prt, ``RR, ``Rcm.th, ``Rcm.Rd, ``Emb, ``Cod, ``HP, ``cLt, ``Cov] do
    logInfo m!"{b}: {if seen.contains b then "USED" else "not used"}"
#print Rcm.RCv
#print Rcm.CM
#print axioms rcv_iff
#print axioms rcv_clash
#print axioms rcv_good
#print axioms no_descent_of_rcv
#print axioms break_rcv
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd
/-- atom 2 is in the tree of every notation -/
theorem seed_in (v : 𝔐.N) (i : 𝔐.N) : Emb (atom (1 + 1)) (th i v) := by
  refine strong2 (R := fun v i => Emb (atom (1 + 1)) (th i v)) (by rdd [sig_emb.ap2, fn_th.app2]) (fun v ih i => ?_) v i
  by_cases h : v = 0
  · rw [h, th_seed]; exact emb_a _
  · rw [th_ne h]
    have k : ∀ r : 𝔐.N, ∀ t, Emb (atom (1 + 1)) t → Emb (atom (1 + 1)) (ups t r) := fun r t ht => by
      refine strong1 (R := fun r => Emb (atom (1 + 1)) (ups t r)) (by rdd [sig_emb.ap2, fn_ups.app2]) (fun r ih => ?_) r
      rcases zero_or_succ r with rfl | ⟨r, rfl⟩
      · rwa [ups_zero]
      · rw [ups_succ]; exact emb_l (.inr (.inr (ih r (lt_succ_self r))))
    exact k _ _ (emb_l (.inl (ih _ (t1_lt h) _)))
/-- control: in every model the tape of the seed is covered by every canonical code; so RCv is more than equality as soon as there is a second canonical code -/
theorem seed_cov {V : 𝔐.N} (h : Cod V) : RCv (prt (0 : 𝔐.N)) V := by
  refine (rcv_iff cod_seed h).mpr ?_
  have e : Rcm.ex (prt (0 : 𝔐.N)) = 0 := by
    rw [Rcm.ex, ← cp_can (srcT_leg _), can_print leg_seed, cp_can leg_seed, cp_seed, tid_seed]
  rw [e, th_seed]; exact seed_in _ _

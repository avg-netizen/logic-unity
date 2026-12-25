p='MainBenchCttTab.lean'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("theorem not_news_om (L : Level.{u+1, u+1})","theorem not_news_om (L : Level.{a, b})")
r("universe u\n","universe u a b\n")
r("""end LogicUnity.CrossRepo.MainBenchCtt""","""/-! ### Constants, the trail, colours -/

section
variable {X : Type b} [LinearOrder X] {x : ℕ → X}

/-- **Lists of constants give new names over order alone** as soon as some x m has infinitely many points z 0 < z 1 < … below it. They have no maps. So condition 2 does not exclude constants; `Few` does. -/
theorem tups_news {z : ℕ → X} (hz : StrictMono z) {m : ℕ} (hm : ∀ n, z n < x m) : News (ordPart (MainBench.tups x)) () := by
  refine ⟨x m, ⟨[m], fun _ => x m, ⟨funext fun i => ?_, fun d hd => ?_⟩, (0 : Fin 1), rfl⟩, fun k => ?_⟩
  · have : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst this; rfl
  · rw [show d = _ from hd]
    intro i
    have : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst this; exact le_rfl
  · obtain ⟨n, h⟩ := named_ord (L := MainBench.tups x) (v := ()) hz k
    exact absurd (hm n) (not_lt.mpr h)

/-- The same for the trail; it is excluded by `Types`. -/
theorem trail_news (inj : Function.Injective x) {z : ℕ → X} (hz : StrictMono z) {m : ℕ} (hm : ∀ n, z n < x m) : News (ordPart (MainBench.trail x)) () := by
  refine ⟨x m, ⟨m, fun i => x i.val, ⟨(MainBench.trail_copy inj m _).mpr rfl, fun d hd => ((MainBench.trail_copy inj m d).mp hd).ge⟩, ⟨m, Nat.lt_succ_self m⟩, rfl⟩, fun k => ?_⟩
  obtain ⟨n, h⟩ := named_ord (L := MainBench.trail x) (v := ()) hz k
  exact absurd (hm n) (not_lt.mpr h)

end

end LogicUnity.CrossRepo.MainBenchCtt""")
r("* `movers_own`, `movers_news`, `movers_not_news`: for `oneMover`, `allMovers`, `closedMovers` over order alone condition 1 holds along every infinite α, condition 2 exactly along α > ω.",
"""* `oneMover_own`, `allMovers_own`, `closedMovers_own`; `…_news`; `not_news_om`: over order alone condition 1 holds for the levels of movers along every infinite α, condition 2 along every α > ω and not along ω.
* `tups_news`, `trail_news`: constants and the trail meet condition 2 on long orders. The conditions do not replace `Types`, `Few` or a closure.""")
open(p,'w').write(s)

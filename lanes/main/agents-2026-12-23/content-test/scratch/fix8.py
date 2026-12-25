p='MainBenchCttNamed.lean'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
i=s.index("/-- For the identity the map adds nothing"); s=s[:i]+"end LogicUnity.CrossRepo.MainBenchCtt\n"
r("      have := hV.le_apply (x := n)\n","")
r("""/-- `fam S` without its map is `mrp`. -/
noncomputable def famPart (S : Ordinal.{u} → Ordinal.{u}) : Part mrp.{u} (fam S) := ⟨id, fun _ => OrderIso.refl _⟩
""","""/-- The level with the identity as its map: the patterns of `mrp` with first point 0. This is the part without the map; `mrp` itself does not say where 0 is. -/
noncomputable abbrev still : Level.{u+1, u+1} := nmv.{u} [] id

noncomputable def famPart (S : Ordinal.{u} → Ordinal.{u}) : Part still.{u} (fam S) := ⟨id, fun _ => OrderIso.refl _⟩

/-- The names of the part without the map lie below ω^ω. -/
theorem still_named {α : Ordinal.{u}} {x : Iio α} (h : x ∈ Named still.{u} α) : (x : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := by
  obtain ⟨P, c, hc, i, rfl⟩ := h
  have hP : CopyN (mv.{u} [] id) P.1 c := hc.1
  obtain ⟨d, hd, e⟩ := mrp_least ⟨P.1.1, P.2.1⟩ α ⟨c, hP.1.1⟩
  have hid : mv.{u} [] id = id := mv_id (by simp [sm]) fun _ => rfl
  have : CopyN (mv.{u} [] id) P.1 d := by
    refine ⟨⟨hd.1, fun i hi => by rw [e i, hi]; rfl⟩, fun i j g => ?_⟩
    have q := hP.2 i j g
    rw [hid] at q ⊢
    obtain rfl := hP.1.1.1.injective (Subtype.ext q)
    rfl
  exact lt_of_le_of_lt (Subtype.coe_le_coe.mpr (hc.2 d this i)) (by rw [e i]; exact MainMeasBoth.pl_dl _ _)
""")
r("refine (news_mrp (famPart (mv.{u} b h)) α).mpr ⟨c i, ⟨P, c, hc, i, rfl⟩, ?_⟩","refine ⟨c i, ⟨P, c, hc, i, rfl⟩, fun k => absurd (still_named k) (not_lt.mpr ?_)⟩")
r("N.own (mrp_passes.2.1 _)","N.own (nmv_least strictMono_id _)")
r("Its patterns without the map are those of `mrp`.","Its patterns without the map are those of `mrp` with first point 0 (`still`).")
r("the map gives new names over `mrp`, and","the map gives new names over `still`, and")
open(p,'w').write(s)

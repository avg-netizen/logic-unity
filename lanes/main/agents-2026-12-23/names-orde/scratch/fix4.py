f='RoadCrossRootNamesOrdE.lean'
t=open(f).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r("obtain ⟨i,e,rfl⟩ := Option.map_eq_some_iff.mp (show (p k U).map nmL = some l from e)\n      exact .inl ⟨rfl,s _ _ _ e⟩","obtain ⟨i,e',rfl⟩ := Option.map_eq_some_iff.mp (show (p k U).map nmL = some l from e)\n      exact .inl ⟨rfl,s _ _ _ e'⟩")
r("obtain ⟨l,e,rfl⟩ := Option.map_eq_some_iff.mp e\n    exact (s _ _ _ e).bl","obtain ⟨l,e',rfl⟩ := Option.map_eq_some_iff.mp e\n    exact (s _ _ _ e').bl")
r("  · obtain ⟨n,e⟩ := t _ (in_cls k)\n    exact ⟨n,by simpa using e⟩","  · obtain ⟨n,e⟩ := t (true,U) (in_cls k)\n    exact ⟨n,by simpa using e⟩")
r(""" := .leaf (by
      have h := Wide.OrdC.toA (P:=stem++B (L i))
      exact BlkC.toA mU)"""," := .leaf (Wide.BlkC.toA mU)")
open(f,'w').write(t)

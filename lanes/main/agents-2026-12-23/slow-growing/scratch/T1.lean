import OpsSlowEx
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#eval slowT ⟨wwT,_,wwT_rank⟩ 0
#eval slowT ⟨wwT,_,wwT_rank⟩ 1
#eval slowT ⟨tapW2,_,small_ranks.2.2.2.2.2⟩ 2
#eval stretch preW ⟨_,.trans (by decide) (by decide) wwT_rank⟩
#eval chainG 0

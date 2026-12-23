import LogicUnity.CrossRepo.RoadCrossRootWqoVemb
import LogicUnity.CrossRepo.RoadCrossRootOpsClass
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
def sh (P : Pat) : String := String.join (P.map fun r => "(" ++ ",".intercalate (r.1.map toString) ++ ")" ++ (if r.2=0 then "" else s!"/{r.2}"))
abbrev T := Te Ix
def z : T := .z
def p (e r : T) : T := .pw e r
def o := p z z
#eval sh (tapeZ o)
#eval sh (tapeZ (p z o))
#eval sh (tapeZ (p z (p z o)))
#eval ("w", sh (tapeZ (p o z)))
#eval ("w+1", sh (tapeZ (p o o)))
#eval ("w2", sh (tapeZ (p o (p o z))))
#eval ("w^2", sh (tapeZ (p (p z o) z)))
#eval ("w^3", sh (tapeZ (p (p z (p z o)) z)))
#eval ("w^w", sh (tapeZ (p (p o z) z)))
#eval ("w^(w+1)", sh (tapeZ (p (p o o) z)))
#eval ("w^(w^2)", sh (tapeZ (p (p (p z o) z) z)))
#eval ("w^(w^w)", sh (tapeZ (p (p (p o z) z) z)))
#eval ("w^w+w^2+1", sh (tapeZ (p (p o z) (p (p z o) o))))

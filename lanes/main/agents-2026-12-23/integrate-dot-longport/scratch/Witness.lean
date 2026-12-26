import LogicUnity.CrossRepo.MatrixTapeEnd
import LogicUnity.CrossRepo.DotLongPortPayoff
open LogicUnity.CrossRepo LogicUnity.TrackA.Raw
#eval ([1,2,3,4].map fun K => ((MatrixTape.rankWitness K).map fun r => (r.1, r.2)))

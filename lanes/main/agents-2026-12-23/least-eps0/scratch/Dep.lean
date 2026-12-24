import RoadCrossRootLeastFour
import Lean
open Lean
partial def go (env : Environment) (todo : List Name) (seen : NameSet) : NameSet := match todo with
  | [] => seen
  | n :: r => if seen.contains n then go env r seen else match env.find? n with
    | none => go env r seen
    | some c => go env (c.getUsedConstantsAsSet.toList ++ r) (seen.insert n)
#eval show CoreM Unit from do
  let env ← getEnv
  let s := go env [``LogicUnity.CrossRepo.RoadCrossRoot.LeastFour.leastEps0] {}
  let ms := s.toList.filterMap fun n => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let ms := ms.eraseDups.filter fun m => (m.toString.splitOn "Gemini").length > 1 || (m.toString.splitOn ".Dot").length > 1
  logInfo m!"{s.size} constants; modules: {ms}"

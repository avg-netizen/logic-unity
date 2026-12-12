import LogicUnity.Lanes.AstraA6.InitFifthRunPart2

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_run_cert_12 : fifthRunCert 12 := by decide +kernel
theorem fifth_run_cert_13 : fifthRunCert 13 := by decide +kernel
theorem fifth_run_cert_14 : fifthRunCert 14 := by decide +kernel
theorem fifth_run_cert_15 : fifthRunCert 15 := by decide +kernel

end LogicUnity.Lanes.AstraA6

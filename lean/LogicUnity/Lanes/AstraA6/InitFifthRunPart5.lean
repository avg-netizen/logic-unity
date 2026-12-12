import LogicUnity.Lanes.AstraA6.InitFifthRunPart4

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_run_cert_20 : fifthRunCert 20 := by decide +kernel
theorem fifth_run_cert_21 : fifthRunCert 21 := by decide +kernel
theorem fifth_run_cert_22 : fifthRunCert 22 := by decide +kernel

end LogicUnity.Lanes.AstraA6

import LogicUnity.Lanes.AstraA6.InitFifthRunPart1

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_run_cert_8 : fifthRunCert 8 := by decide +kernel
theorem fifth_run_cert_9 : fifthRunCert 9 := by decide +kernel
theorem fifth_run_cert_10 : fifthRunCert 10 := by decide +kernel
theorem fifth_run_cert_11 : fifthRunCert 11 := by decide +kernel

end LogicUnity.Lanes.AstraA6

import LogicUnity.Lanes.AstraA6.InitFifthRunPart3

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_run_cert_16 : fifthRunCert 16 := by decide +kernel
theorem fifth_run_cert_17 : fifthRunCert 17 := by decide +kernel
theorem fifth_run_cert_18 : fifthRunCert 18 := by decide +kernel
theorem fifth_run_cert_19 : fifthRunCert 19 := by decide +kernel

end LogicUnity.Lanes.AstraA6

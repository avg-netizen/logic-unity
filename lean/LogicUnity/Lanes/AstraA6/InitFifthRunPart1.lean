import LogicUnity.Lanes.AstraA6.InitFifthRunPart0

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_run_cert_4 : fifthRunCert 4 := by decide +kernel
theorem fifth_run_cert_5 : fifthRunCert 5 := by decide +kernel
theorem fifth_run_cert_6 : fifthRunCert 6 := by decide +kernel
theorem fifth_run_cert_7 : fifthRunCert 7 := by decide +kernel

end LogicUnity.Lanes.AstraA6

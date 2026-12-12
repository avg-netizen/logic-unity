import LogicUnity.Lanes.AstraA6.InitFifthRunCertificate

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_run_cert_0 : fifthRunCert 0 := by decide +kernel
theorem fifth_run_cert_1 : fifthRunCert 1 := by decide +kernel
theorem fifth_run_cert_2 : fifthRunCert 2 := by decide +kernel
theorem fifth_run_cert_3 : fifthRunCert 3 := by decide +kernel

end LogicUnity.Lanes.AstraA6

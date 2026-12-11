import LogicUnity.Lanes.AstraA6.InitFifthFillCertificate

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_fill_cert_0 : fifthFillCert 0 := by decide +kernel
theorem fifth_fill_cert_1 : fifthFillCert 1 := by decide +kernel
theorem fifth_fill_cert_2 : fifthFillCert 2 := by decide +kernel
theorem fifth_fill_cert_3 : fifthFillCert 3 := by decide +kernel

end LogicUnity.Lanes.AstraA6

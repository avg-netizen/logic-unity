import LogicUnity.Lanes.AstraA6.InitFifthFillPart4

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_fill_cert_20 : fifthFillCert 20 := by decide +kernel
theorem fifth_fill_cert_21 : fifthFillCert 21 := by decide +kernel
theorem fifth_fill_cert_22 : fifthFillCert 22 := by decide +kernel
theorem fifth_fill_cert_23 : fifthFillCert 23 := by decide +kernel

end LogicUnity.Lanes.AstraA6

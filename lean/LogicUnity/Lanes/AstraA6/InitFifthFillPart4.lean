import LogicUnity.Lanes.AstraA6.InitFifthFillPart3

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_fill_cert_16 : fifthFillCert 16 := by decide +kernel
theorem fifth_fill_cert_17 : fifthFillCert 17 := by decide +kernel
theorem fifth_fill_cert_18 : fifthFillCert 18 := by decide +kernel
theorem fifth_fill_cert_19 : fifthFillCert 19 := by decide +kernel

end LogicUnity.Lanes.AstraA6

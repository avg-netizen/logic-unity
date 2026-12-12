import LogicUnity.Lanes.AstraA6.InitFifthFillPart2

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_fill_cert_12 : fifthFillCert 12 := by decide +kernel
theorem fifth_fill_cert_13 : fifthFillCert 13 := by decide +kernel
theorem fifth_fill_cert_14 : fifthFillCert 14 := by decide +kernel
theorem fifth_fill_cert_15 : fifthFillCert 15 := by decide +kernel

end LogicUnity.Lanes.AstraA6

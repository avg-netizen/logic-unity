import LogicUnity.Lanes.AstraA6.InitFifthFillPart1

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_fill_cert_8 : fifthFillCert 8 := by decide +kernel
theorem fifth_fill_cert_9 : fifthFillCert 9 := by decide +kernel
theorem fifth_fill_cert_10 : fifthFillCert 10 := by decide +kernel
theorem fifth_fill_cert_11 : fifthFillCert 11 := by decide +kernel

end LogicUnity.Lanes.AstraA6

import LogicUnity.Lanes.AstraA6.InitFifthFillPart0

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_fill_cert_4 : fifthFillCert 4 := by decide +kernel
theorem fifth_fill_cert_5 : fifthFillCert 5 := by decide +kernel
theorem fifth_fill_cert_6 : fifthFillCert 6 := by decide +kernel
theorem fifth_fill_cert_7 : fifthFillCert 7 := by decide +kernel

end LogicUnity.Lanes.AstraA6

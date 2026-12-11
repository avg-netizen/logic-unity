import LogicUnity.Lanes.AstraA6.InitFifthFillPart5

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_fill_cert_24 : fifthFillCert 24 := by decide +kernel
theorem fifth_fill_cert_25 : fifthFillCert 25 := by decide +kernel
theorem fifth_fill_cert_26 : fifthFillCert 26 := by decide +kernel
theorem fifth_fill_cert_27 : fifthFillCert 27 := by decide +kernel

end LogicUnity.Lanes.AstraA6

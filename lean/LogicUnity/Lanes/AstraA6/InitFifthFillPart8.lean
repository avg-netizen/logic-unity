import LogicUnity.Lanes.AstraA6.InitFifthFillPart7

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_fill_cert_32 : fifthFillCert 32 := by decide +kernel
theorem fifth_fill_cert_33 : fifthFillCert 33 := by decide +kernel
theorem fifth_fill_cert_34 : fifthFillCert 34 := by decide +kernel
theorem fifth_fill_cert_35 : fifthFillCert 35 := by decide +kernel

end LogicUnity.Lanes.AstraA6

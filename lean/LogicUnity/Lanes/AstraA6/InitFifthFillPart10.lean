import LogicUnity.Lanes.AstraA6.InitFifthFillPart9

namespace LogicUnity.Lanes.AstraA6

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem fifth_fill_cert_40 : fifthFillCert 40 := by decide +kernel
theorem fifth_fill_cert_41 : fifthFillCert 41 := by decide +kernel
theorem fifth_fill_cert_42 : fifthFillCert 42 := by decide +kernel
theorem fifth_fill_cert_43 : fifthFillCert 43 := by decide +kernel

end LogicUnity.Lanes.AstraA6

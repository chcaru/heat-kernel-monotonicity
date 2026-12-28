/-
Check the endpoints and the two higher spatial derivatives in the kernel.
-/
import ClassicalGroups.Endpoints09

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 80000000

namespace Degree10

def dataset : Bounds.Input :=
  ⟨9,1708914965625,281970969328125,3665622601265625,
    jet0,jet3,jet4⟩

theorem endpoints : Bounds.test dataset 4713201711 4713221711 = true := by decide +kernel

end Degree10

namespace Degree11

def dataset : Bounds.Input :=
  ⟨10,24223869637734375,10392040074588046875,72744280522116328125,
    jet0,jet3,jet4⟩

theorem endpoints : Bounds.test dataset 5752579761 5752599761 = true := by decide +kernel

end Degree11

namespace Degree12

def dataset : Bounds.Input :=
  ⟨11,3777106873263732421875,1031150176400998951171875,15467252646014984267578125,
    jet0,jet3,jet4⟩

theorem endpoints : Bounds.test dataset 6891054026 6891074026 = true := by decide +kernel

end Degree12

namespace Degree13

def dataset : Bounds.Input :=
  ⟨12,1766836167640942433642578125,2411731368829886421922119140625,2411731368829886421922119140625,
    jet0,jet3,jet4⟩

theorem endpoints : Bounds.test dataset 8128910250 8128930250 = true := by decide +kernel

end Degree13
end
end HeatKernel.FirstFoot.CentralCheck

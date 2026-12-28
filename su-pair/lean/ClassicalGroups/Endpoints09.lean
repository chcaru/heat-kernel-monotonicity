/-
Check the endpoints and the two higher spatial derivatives in the kernel.
-/
import ClassicalGroups.IntervalInstructions
import ClassicalGroups.Sign13

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 80000000

namespace Degree5

def dataset : Bounds.Input :=
  ⟨4,9,945,945,
    jet0,jet3,jet4⟩

theorem endpoints : Bounds.test dataset 935579290 935599290 = true := by decide +kernel

end Degree5

namespace Degree6

def dataset : Bounds.Input :=
  ⟨5,135,2835,25515,
    jet0,jet3,jet4⟩

theorem endpoints : Bounds.test dataset 1523846536 1523866536 = true := by decide +kernel

end Degree6

namespace Degree7

def dataset : Bounds.Input :=
  ⟨6,6075,382725,1913625,
    jet0,jet3,jet4⟩

theorem endpoints : Bounds.test dataset 2181668808 2181688808 = true := by decide +kernel

end Degree7

namespace Degree8

def dataset : Bounds.Input :=
  ⟨7,1913625,86113125,947244375,
    jet0,jet3,jet4⟩

theorem endpoints : Bounds.test dataset 2929282873 2929302873 = true := by decide +kernel

end Degree8

namespace Degree9

def dataset : Bounds.Input :=
  ⟨8,602791875,298381978125,895145934375,
    jet0,jet3,jet4⟩

theorem endpoints : Bounds.test dataset 3772421826 3772441826 = true := by decide +kernel

end Degree9
end
end HeatKernel.FirstFoot.CentralCheck

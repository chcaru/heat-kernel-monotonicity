/-
Whole half-line differential sign certificates. All reductions take place in the kernel.
-/
import ClassicalGroups.GradientInstructions
import ClassicalGroups.Degree13

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 80000000

namespace Degree5

def q : ℤ := 4539992976248485153559151556055

theorem uniform : signTest 4 9 q jet0 = true := by decide +kernel

end Degree5

namespace Degree6

def q : ℤ := 614421235332820975868230817880

theorem uniform : signTest 5 135 q jet0 = true := by decide +kernel

end Degree6

namespace Degree7

def q : ℤ := 83152871910356788406398514256

theorem uniform : signTest 6 6075 q jet0 = true := by decide +kernel

end Degree7

namespace Degree8

def q : ℤ := 11253517471925911451377517906

theorem uniform : signTest 7 1913625 q jet0 = true := by decide +kernel

end Degree8

namespace Degree9

def q : ℤ := 1522997974471262843613662923

theorem uniform : signTest 8 602791875 q jet0 = true := by decide +kernel

end Degree9
end
end HeatKernel.FirstFoot.CentralCheck

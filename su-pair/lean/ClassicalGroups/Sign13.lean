/-
Whole half-line differential sign certificates. All reductions take place in the kernel.
-/
import ClassicalGroups.Sign09

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 80000000

namespace Degree10

def q : ℤ := 206115362243855782796594038

theorem uniform : signTest 9 1708914965625 q jet0 = true := by decide +kernel

end Degree10

namespace Degree11

def q : ℤ := 27894680928689248077189130

theorem uniform : signTest 10 24223869637734375 q jet0 = true := by decide +kernel

end Degree11

namespace Degree12

def q : ℤ := 3775134544279097751644969

theorem uniform : signTest 11 3777106873263732421875 q jet0 = true := by decide +kernel

end Degree12

namespace Degree13

def q : ℤ := 510908902806332471987440

theorem uniform : signTest 12 1766836167640942433642578125 q jet0 = true := by decide +kernel

end Degree13
end
end HeatKernel.FirstFoot.CentralCheck

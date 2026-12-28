/-
Combine the exact polynomial, half-line and endpoint computations in degrees five to thirteen.
-/
import ClassicalGroups.CheckedChain
import ClassicalGroups.Sign13
import ClassicalGroups.Endpoints13

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section


variable {m : ℕ}

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 14000 in
theorem all_small (hn : 5 ≤ m+1) (hu : m+1 ≤ 13) : Certified m := by
  have h1 : 4 ≤ m := by omega
  have h2 : m ≤ 12 := by omega
  interval_cases m
  · exact chain (p:=Degree5.plan) (Q:=Degree5.q) (i:=935579290) (j:=935599290)
      (by decide +kernel) Degree5.verified Degree5.uniform Degree5.endpoints
  · exact chain (p:=Degree6.plan) (Q:=Degree6.q) (i:=1523846536) (j:=1523866536)
      (by decide +kernel) Degree6.verified Degree6.uniform Degree6.endpoints
  · exact chain (p:=Degree7.plan) (Q:=Degree7.q) (i:=2181668808) (j:=2181688808)
      (by decide +kernel) Degree7.verified Degree7.uniform Degree7.endpoints
  · exact chain (p:=Degree8.plan) (Q:=Degree8.q) (i:=2929282873) (j:=2929302873)
      (by decide +kernel) Degree8.verified Degree8.uniform Degree8.endpoints
  · exact chain (p:=Degree9.plan) (Q:=Degree9.q) (i:=3772421826) (j:=3772441826)
      (by decide +kernel) Degree9.verified Degree9.uniform Degree9.endpoints
  · exact chain (p:=Degree10.plan) (Q:=Degree10.q) (i:=4713201711) (j:=4713221711)
      (by decide +kernel) Degree10.verified Degree10.uniform Degree10.endpoints
  · exact chain (p:=Degree11.plan) (Q:=Degree11.q) (i:=5752579761) (j:=5752599761)
      (by decide +kernel) Degree11.verified Degree11.uniform Degree11.endpoints
  · exact chain (p:=Degree12.plan) (Q:=Degree12.q) (i:=6891054026) (j:=6891074026)
      (by decide +kernel) Degree12.verified Degree12.uniform Degree12.endpoints
  · exact chain (p:=Degree13.plan) (Q:=Degree13.q) (i:=8128910250) (j:=8128930250)
      (by decide +kernel) Degree13.verified Degree13.uniform Degree13.endpoints
end
end HeatKernel.FirstFoot.CentralCheck.Bounds

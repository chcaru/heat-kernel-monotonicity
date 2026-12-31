/-
A rotational frame and a single element of its stabilizer algebra. The distinguished directions are o and b.
-/
import PolarHeat.SixGenerator

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {ι : Type} [DecidableEq ι]

abbrev wheel (f : ι → T) (i j : ι) := ⁅M.P (f i),M.P (f j)⁆

structure RotationSeed (f : ι → T) (o b : ι) (A : H →L[ℝ] H) : Prop where
  distinct : o ≠ b
  regular : ∀ i, f i ≠ 0
  action : ∀ i j k, M.ad (M.wheel f i j) (f k) =
    (if i = k then f j else 0) - (if j = k then f i else 0)
  stabilizer : A ∈ M.k
  north : M.ad A (f o) = 0
  square : ∀ {i}, i ≠ o → M.ad A (M.ad A (f i)) = - f i
  equator : ∀ {i}, i ≠ o → i ≠ b → ⁅M.wheel f b i,A⁆ = 0
  meridian : ⁅M.wheel f o b,⁅M.wheel f o b,A⁆⁆ = -A

end SymmetricPair
end
end PolarHeat

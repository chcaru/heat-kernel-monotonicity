/-
The second spatial derivative of the coefficient after the linear term converges jointly in time and position.
-/
import PolarHeat.InteriorTail
import PolarHeat.SmoothLaplacian

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace InteriorAt
variable (a : InteriorAt R x G)

lemma tail_hessian (u v : V) :
    Tendsto (fun p => second (a.remainder p.1) p.2 u v) (atStart x)
      (𝓝 (second (a.poly.rest 0) x u v)) := by
  have hu := ((spatial_second a.poly.tail u v).continuous.tendsto (0,x)).comp atStart_zero
  have hv := a.package.error.scaled_mixed (l := 2) a.order u v
  have hh := hu.sub hv
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [atStart_pos] with p hp
  have hd := (a.package.error.scaled_twice hp).contDiffAt (x := p.2)
  have he : a.remainder p.1 = a.poly.rest p.1 -
      (p.1^2)⁻¹ • scaled (exponent R) a.package.V p.1 := by
    funext y
    simp [remainder,div_eq_inv_mul]
  rw [he,second_sub (u := a.poly.rest p.1)
    (v := (p.1^2)⁻¹ • scaled (exponent R) a.package.V p.1) ((amplitude_slice a.poly.tail.contDiffAt).of_le (by decide))
    (hd.const_smul (p.1^2)⁻¹),second_scalar hd,div_eq_inv_mul]
  rfl

end InteriorAt
end
end PolarHeat.Riemann

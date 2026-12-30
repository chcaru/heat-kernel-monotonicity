/-
The smooth model respects scalar normalization including on the walls.
-/
import PolarHeat.ExtendEvolution
import PolarHeat.PolynomialOperator

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

omit [Fintype ι] [FiniteDimensional ℝ V] in
lemma Sym.rescale (hf : Sym R q (liftV f)) (c : ℝ) :
    Sym R q (liftV (fun x => f x / c)) :=
  ⟨hf.smooth.div_const c,fun i hi s x => congrArg (· / c) (hf.fixed i hi s x)⟩

theorem Sym.divisor (hf : Sym R q (liftV f)) (h : CentralForm R L) (c : ℝ) (x : V) :
    L₀ R q (fun y => f y / c) x = L₀ R q f x / c := by
  apply tendsto_nhds_unique_of_frequently_eq (f := L₀ R q (fun y => f y / c))
    (g := fun z => L₀ R q f z / c) (l := 𝓝 x) (hf.rescale c).extension.continuous.continuousAt
    (hf.extension.continuous.div_const c).continuousAt
  apply (free_often h x q).mono
  intro y hy
  have hs : ContDiff ℝ 2 f := (slice_smooth hf.smooth 0).of_le (by decide)
  rw [(hf.rescale c).op_free hy,hf.op_free hy,show (fun z => f z / c) =
    (fun z => c⁻¹ * f z) by ext;rw [div_eq_inv_mul],rational_const_mul hs,div_eq_inv_mul]

end
end PolarHeat.Stratum

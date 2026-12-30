/-
Logarithmic derivatives of the full incidence density in free directions.
-/
import PolarHeat.WholeConeWeight
import PolarHeat.ConeDerivative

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

lemma product_slope {κ : Type} (S : Finset κ) (f : κ → ℝ → ℝ) (c : κ → ℝ)
    (h : ∀ i ∈ S, HasDerivAt (f i) (f i 0 * c i) 0) :
    HasDerivAt (fun s => ∏ i ∈ S, f i s)
      ((∏ i ∈ S, f i 0) * ∑ i ∈ S, c i) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; exact hasDerivAt_const _ _
  | @insert i S hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    convert! (h i (mem_insert_self ..)).fun_mul
      (ih fun j hj => h j (mem_insert_of_mem hj)) using 1
    ring

theorem whole_slope (h : StarFlow R G) (hx : Free R q x) (v : V) :
    HasDerivAt (fun s : ℝ => whole R q (x+s • v)) (whole R q x * incidentSlope R q x v) 0 := by
  let F := fun i (s : ℝ) => |⟪(R i).a,x+s • v⟫| ^ mult (R i)
  let c := fun i => (R i).m * ⟪(R i).a,v⟫ / ⟪(R i).a,x⟫
  have hd : ∀ i ∈ incident R q, HasDerivAt (F i) (F i 0 * c i) 0 := by
    intro i hi
    simpa [side,mult_eq h,F,c] using! side_power (hx _ hi) (0:V) v (mult (R i))
  simpa only [F,zero_smul,add_zero] using! product_slope _ F c hd

end
end PolarHeat.Stratum

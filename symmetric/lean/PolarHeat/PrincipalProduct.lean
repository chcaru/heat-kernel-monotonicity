/-
Separate the singular wall factor and the regular factor of the leading interior coefficient.
-/
import PolarHeat.InitialProduct
import PolarHeat.WallGerm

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

variable {ε r : ℝ} (A : ProductGerm R q)

variable (B : WallGerm R q ε)

def stretch (q d : V) (ε : ℝ) (p : ℝ × V) := q+p.1 • d + (1-ε)⁻¹ • p.2

omit [FiniteDimensional ℝ V] in
lemma stretch_limit (q d : V) (ε : ℝ) :
    Tendsto (stretch q d ε) (𝓝 0) (𝓝 q) := by
  have hc : Continuous (stretch q d ε) := by unfold stretch; fun_prop
  simpa [stretch] using hc.tendsto 0

omit [FiniteDimensional ℝ V] in
lemma wall_site (e : Line R q d) (p : ℝ × V) :
    wallLog R q (site q d ε p) = wallLog R q ((-ε) • q + p.2) := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨s,y⟩ := p
  simp only [shift_center,center_eq,inner_add_right,real_inner_smul_right,
    e.tangent i (inc_wall (mem_walls.mp hi)),mul_zero,add_zero]

def factorScale (R : ι → Factor V) (q : V) (ε : ℝ) :=
  exp (wallLog R q ((-ε) • q)) * exp (degreeLog R q (1-ε))

omit [FiniteDimensional ℝ V] in
lemma factorScale_pos (R : ι → Factor V) (q : V) (ε : ℝ) : 0 < factorScale R q ε :=
  mul_pos (exp_pos _) (exp_pos _)

omit [FiniteDimensional ℝ V] in
theorem contracted_product (e : Line R q d) (hl : ε < 1) :
    ∀ᶠ p in 𝓝 (0:ℝ × V), exp (wallLog R q (site q d ε p)) *
      exp (logProduct R q (spot q d (1-ε) p)) =
      factorScale R q ε * B.val p.2 * A.val (stretch q d ε p) := by
  filter_upwards [(continuous_snd.tendsto (0:ℝ × V)).eventually B.germ,
    (stretch_limit q d ε).eventually (A.germ.and (alive_near R q))] with p hb ha
  have he : spot q d (1-ε) p = (1-ε) • stretch q d ε p := by
    rw [stretch,smul_add,smul_inv_smul₀ (sub_pos.mpr hl).ne']
    rfl
  rw [wall_site e,hb,ha.1,he,product_scale (sub_pos.mpr hl).ne' ha.2,exp_add,factorScale]
  ring

namespace LocalData
variable (m : LocalData R G q d) (j : InteriorAt R ((1-ε) • q) G)

theorem principal_eq (he : 0 < ε) (hl : ε < 1)
    (hk : m.a.h =ᶠ[𝓝 ((-ε) • q)] fun z => exp (logWall R q z)) :
    m.principal j =ᶠ[𝓝 0] fun p => factorScale R q ε * B.val p.2 * A.val (stretch q d ε p) := by
  filter_upwards [(site_limit q d ε).eventually (hk.and (weight_amp m.flow m.line he hl)),
    (spot_limit q d (1-ε)).eventually j.base,contracted_product A B m.line hl] with p hp hj ha
  have heq : q + site q d ε p = spot q d (1-ε) p := add_sub_cancel ..
  rw [← heq] at ha
  rw [principal,lead,hj,hp.1,← heq,hp.2,ha]
end LocalData
end
end PolarHeat.Stratum

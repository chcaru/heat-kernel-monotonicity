/-
The regular product on a neighborhood where all nonzero root coordinates persist.
-/
import PolarHeat.StratumLogProduct
import PolarHeat.ExtendSmooth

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

def Alive (R : ι → Factor V) (q z : V) := ∀ i, ⟪(R i).a,q⟫ ≠ 0 → ⟪(R i).a,z⟫ ≠ 0

omit [FiniteDimensional ℝ V] in
lemma alive_near (R : ι → Factor V) (q : V) : ∀ᶠ z in 𝓝 q, Alive R q z := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : ⟪(R i).a,q⟫ = 0
  · simp [hi]
  have hc : Continuous (fun z => ⟪(R i).a,z⟫) := by fun_prop
  exact (hc.continuousAt.eventually_ne hi).mono fun _ hh _ => hh

omit [FiniteDimensional ℝ V] in
lemma logProduct_near (R : ι → Factor V) (q : V) :
    ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ (logProduct R q) z := by
  filter_upwards [alive_near R q] with z hz
  unfold logProduct
  simp only [Real.log_abs]
  apply ContDiffAt.sum
  intro i hi
  exact contDiffAt_const.mul ((innerSL ℝ (R i).a).contDiff.contDiffAt.log
    (hz i (mem_filter.mp hi).2))

structure ProductGerm (R : ι → Factor V) (q : V) where
  val : V → ℝ
  smooth : ContDiff ℝ ∞ val
  pos : ∀ z, 0 < val z
  germ : val =ᶠ[𝓝 q] fun z => exp (logProduct R q z)

theorem product_germ (R : ι → Factor V) (q : V) : Nonempty (ProductGerm R q) := by
  obtain ⟨g,hg,he⟩ := Geometry.extend (logProduct_near R q)
  exact ⟨fun z => exp (g z),hg.exp,fun _ => exp_pos _,he.fun_comp Real.exp⟩

def degreeLog (R : ι → Factor V) (q : V) (b : ℝ) :=
  ∑ i ∈ univ.filter (fun i => ⟪(R i).a,q⟫ ≠ 0), (R i).m / 2 * log b

omit [FiniteDimensional ℝ V] in
lemma product_scale {b : ℝ} (hb : b ≠ 0) (hx : Alive R q x) :
    logProduct R q (b • x) = degreeLog R q b + logProduct R q x := by
  rw [logProduct,degreeLog,logProduct,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [real_inner_smul_right,log_abs,log_mul hb (hx i (mem_filter.mp hi).2),
    log_abs,mul_add]
end
end PolarHeat.Stratum

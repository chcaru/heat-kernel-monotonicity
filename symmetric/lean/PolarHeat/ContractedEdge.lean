/-
Every contracted center lies in the open star. Approach it from regular interiors. The two active roots at the original cut disappear from the tested direction.
-/
import PolarHeat.EdgeTransport

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff


variable (h : Data (n := 2) r 2 0 1 f R L)
include h

lemma Data.center (a : ℝ) :
    entry r f (a • point f 1 2) 0 = a*(2/3) ∧
    entry r f (a • point f 1 2) 1 = a*(1/3) ∧
    entry r f (a • point f 1 2) 2 = a*(1/3) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.edge_line (f 0) (1/3)
  simp only [entry_scale]
  norm_num [point,h₁,h₂,h₃,h.toChart.kronecker,
    show (2:Fin 3) ≠ 0 by decide]

set_option maxHeartbeats 650000 in
lemma Data.approach {a : ℝ} (hp : 0 < a) (ha : a < 1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Inside r f (a • point f 1 2 + s • f 1) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < a/3 by positivity)),mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr ha))] with s hs hs' hs''
  have hs₀ : 0 < s := hs
  obtain ⟨h₁,h₂,h₃⟩ := h.center a
  simp only [Inside,entry_line,h₁,h₂,h₃,h.toChart.kronecker,
    if_true,if_neg (show (0:Fin 3) ≠ 1 by decide),if_neg (show (2:Fin 3) ≠ 1 by decide)]
  constructor <;> unfold active <;> rw [abs_of_pos (by linarith only [hp,ha,hs₀,hs',hs''])] <;>
    constructor <;> linarith only [hp,ha,hs₀,hs',hs'']

omit h in
lemma perturb (x y : V) :
    Tendsto (fun s : ℝ => x+s • y) (𝓝[>] 0) (𝓝 x) := by
  simpa using! ((show Continuous (fun s : ℝ => x+s • y) by fun_prop).continuousWithinAt
    (x := 0) (s := Set.Ioi 0)).tendsto

lemma Data.center_star (hs : Simple R) {a : ℝ} (hp : 0 < a) (ha : a < 1) :
    Star R (a • point f 1 2) := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  intro i
  let φ (x : V) := |⟪(R i).a,x⟫|
  have hu : φ (b • point f 1 2) ≤ 1 := by
    apply le_of_tendsto (((show Continuous φ by unfold φ;fun_prop).tendsto _).comp
      (perturb _ (f 1)))
    exact (h.approach (hp.trans hb) hb').mono fun s h' => ((h.generic hs h' i).2).le
  simp only [φ,real_inner_smul_right,abs_mul,abs_of_pos (hp.trans hb)] at hu
  rw [real_inner_smul_right,abs_mul,abs_of_pos hp]
  rcases (abs_nonneg ⟪(R i).a,point f 1 2⟫).eq_or_lt with he|he
  · rw [← he,mul_zero];exact zero_lt_one
  exact (mul_lt_mul_of_pos_right hb he).trans_le hu
end
end PolarHeat.ClassicalType

/-
Splice rapid decay, an ordinary compact time interval and spectral
decay. At long times subtract the stationary value, which is zero
for the spatial derivatives.
-/
import CommonRay.Large

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

variable {X : Mat n} {F : ℝ → SU n → ℝ} {L : ℝ}

def weight (n k : ℕ) (t : ℝ) := if 1 ≤ t then fast n t else t^k

def offset (L : ℝ) (t : ℝ) := if 1 ≤ t then L else 0

structure Bounds (F : ℝ → SU n → ℝ) (L : ℝ) : Prop where
  joint : ContinuousOn (Function.uncurry F) (Set.Ioi 0 ×ˢ Set.univ)
  early : ∀ k : ℕ, ∀ g : SU n, g ≠ 1 → Tendsto
    (fun p : ℝ × SU n => F p.1 p.2 / p.1^k) ((𝓝[>] 0) ×ˢ 𝓝 g) (𝓝 0)
  large : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 1 ≤ t → ∀ g : SU n, |F t g - L| ≤ C * fast n t

theorem kernel_bounds (hn : 2 ≤ n) : Bounds (density (n := n)) 1 := by
  have hp : 0 < n := by omega
  exact ⟨(equation hp (canonical_frame ⟨0,hp⟩)).joint,rapid hp,density_decay hn⟩

theorem derivative_bounds (hn : 2 ≤ n) (hX : Tangent X) :
    Bounds (velocity (by omega : 0 < n) X) 0 := by
  have hp : 0 < n := by omega
  refine ⟨velocity_cont hp X,gradient_rapid hp hX,?_⟩
  simpa only [sub_zero] using velocity_decay hn hX

theorem Bounds.initial (h : Bounds F L) (k : ℕ) (g : SU n) (hg : g ≠ 1) :
    ∃ U ∈ 𝓝 g, ∃ a ∈ Set.Ioc (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) a, ∀ x ∈ U, |F t x| ≤ t^k := by
  have hh := (h.early k g hg).abs
  rw [abs_zero] at hh
  obtain ⟨S,hS,U,hU,hu⟩ := mem_prod_iff.mp (hh.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨a,ha,has⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hS
  refine ⟨U,hU,min a 1,⟨lt_min ha zero_lt_one,min_le_right _ _⟩,?_⟩
  intro t ht x hx
  have he : |F t x / t^k| < 1 :=
    hu (show (t,x) ∈ S ×ˢ U from ⟨has ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩,hx⟩)
  rw [abs_div,abs_of_pos (pow_pos ht.1 k),div_lt_iff₀ (pow_pos ht.1 k),one_mul] at he
  exact he.le

theorem Bounds.middle (h : Bounds F L) (hn : 0 < n) (k : ℕ)
    {a : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Set.Icc a 1, ∀ x, |F t x| ≤ C * t^k := by
  letI := su_compact hn
  let S : Set (ℝ × SU n) := Set.Icc a 1 ×ˢ Set.univ
  have hs : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hh (z : ℝ × SU n) (hz : z ∈ S) : 0 < z.1 := ha.1.trans_le hz.1.1
  have hc : ContinuousOn (fun z : ℝ × SU n => |F z.1 z.2| / z.1^k) S :=
    (h.joint.mono (fun z hz => ⟨hh z hz,hz.2⟩)).abs.div (continuous_fst.pow _).continuousOn
      (fun z hz => (pow_pos (hh z hz) _).ne')
  obtain ⟨p,hp,he⟩ := hs.exists_isMaxOn
    ⟨(a,1),Set.left_mem_Icc.mpr ha.2,Set.mem_univ _⟩ hc
  exact ⟨_,div_nonneg (abs_nonneg (F p.1 p.2)) (pow_pos (hh p hp) k).le,fun t ht x =>
    (div_le_iff₀ (pow_pos (ha.1.trans_le ht.1) _)).mp
      (he (show (t,x) ∈ S from ⟨ht,Set.mem_univ _⟩))⟩

theorem Bounds.control (h : Bounds F L) (hn : 0 < n) (k : ℕ) (g : SU n) (hg : g ≠ 1) :
    ∃ U ∈ 𝓝 g, ∃ A, 0 ≤ A ∧ ∀ t, 0 < t → ∀ x ∈ U, ‖F t x - offset L t‖ ≤ A * weight n k t := by
  obtain ⟨U,hu,a,ha,h0⟩ := h.initial k g hg
  obtain ⟨B,hb,hm⟩ := h.middle hn k ha
  obtain ⟨C,hc,hl⟩ := h.large
  refine ⟨U,hu,1+B+C,by positivity,?_⟩
  intro t ht x hx
  rw [Real.norm_eq_abs,weight,offset]
  split
  · rename_i h1
    exact (hl t h1 x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
  rename_i h1
  rw [sub_zero]
  rcases lt_or_ge t a with hta|hta
  · exact (h0 t ⟨ht,hta⟩ x hx).trans (le_mul_of_one_le_left (pow_pos ht k).le (by linarith))
  exact (hm t ⟨hta,le_of_not_ge h1⟩ x).trans
    (mul_le_mul_of_nonneg_right (by linarith) (pow_pos ht k).le)

end
end HeatKernel.FirstFoot.CommonRay

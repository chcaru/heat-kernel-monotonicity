/-
A row observable with a fixed increment per period grows at most linearly in the lifted position.
-/
import FirstFoot.FreeWeights
import FirstFoot.SamplePeriod
import FirstFoot.MixedCost

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pinning

open IntegerLaw Laurent RayCount Contour Sampling

variable {n : ℕ} {X w : ℤ → ℝ} {T b : ℝ}

theorem affine_bound (hx : OrderedLift n T X) (ht : 0 < T)
    (hw : ∀ i, w (i+n) = w i+b) (c : ℝ) :
    ∃ C : ℝ, ∀ i, |w i| ≤ C + |b/(2*T)| * |X i-c| := by
  let f := fun i => w i - b/(2*T)*(X i-c)
  have hp : Function.Periodic f (n:ℤ) := by
    intro i
    dsimp [f]
    rw [hw,hx.shift]
    field_simp
    ring
  have hn := hx.degree_pos ht
  obtain ⟨j,_,hj⟩ := exists_max_image (labels n) (fun i => |f i|) ⟨_,mod_mem (k := 0) hn⟩
  refine ⟨|f j|,fun i => ?_⟩
  have he := hp.zsmul (i/n) (i%n)
  rw [zsmul_eq_mul,Int.cast_id,mul_comm (i/(n:ℤ)),
    show i % (n:ℤ)+n*(i/n) = i by rw [Int.emod_def]; ring] at he
  have hu : |f i| ≤ |f j| := by rw [he]; exact hj _ (mod_mem hn)
  refine le_trans ?_ (add_le_add hu (le_refl _))
  rw [← abs_mul]
  exact le_trans (le_of_eq (congrArg abs (show w i = f i + b/(2*T)*(X i-c) by
    simp [f]))) (abs_add_le _ _)

end Pinning

end
end HeatKernel.FirstFoot

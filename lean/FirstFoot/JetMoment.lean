/-
The spatial jet at the normalization point of a Laurent series.
-/
import FirstFoot.Jet

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

def total (f : ℤ → ℝ) : ℝ := ∑' k, f k

def moments (f : ℤ → ℝ) : Jet :=
  ⟨total f, total (D f), total (D (D f)), total (D (D (D f))), total (D (D (D (D f))))⟩

def alternating (p : IntegerLaw) : Jet := moments (twist p.mass)

variable {f g : ℤ → ℝ}

theorem sum_of_rapid (hf : Rapid f) : Summable f := by
  exact (hf 0).congr fun k => by simp [stretch]

theorem total_add (hf : Rapid f) (hg : Rapid g) :
    total (f+g) = total f + total g :=
  (sum_of_rapid hf).hasSum.add (sum_of_rapid hg).hasSum |>.tsum_eq

theorem total_mul (hf : Rapid f) (hg : Rapid g) : total (conv f g) = total f * total g :=
  (conv_total (sum_of_rapid hf).hasSum (sum_of_rapid hg).hasSum).tsum_eq

theorem diff_mul (hf : Rapid f) (hg : Rapid g) :
    D (conv f g) = conv (D f) g + conv f (D g) :=
  D_conv (sum_of_rapid hf) (sum_of_rapid hg) (sum_of_rapid (rapid_D hf))
    (sum_of_rapid (rapid_D hg))

theorem diff_add (f g : ℤ → ℝ) : D (f+g) = D f+D g := by
  funext k
  simp [D,mul_add]

theorem moments_mul (hf : Rapid f) (hg : Rapid g) :
    moments (conv f g) = (moments f).mul (moments g) := by
  simp (disch := repeat' first | assumption | apply rapid_D | apply rapid_add | apply rapid_conv)
    only [moments, Jet.mul, diff_mul, diff_add, total_add, total_mul]
  congr 1 <;> ring

theorem alternating_plus {p q : IntegerLaw} (hp : Rapid p.mass) (hq : Rapid q.mass) :
    alternating (p.plus q) = (alternating p).mul (alternating q) := by
  change moments (twist (conv p.mass q.mass)) = _
  rw [twist_conv, moments_mul (rapid_twist hp) (rapid_twist hq)]
  rfl

end Jets

end
end HeatKernel.FirstFoot

/-
Control the change of the generator by a single test approximating its continuous value.
-/
import PolarHeat.DiscreteVariation

open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

namespace Scheme
variable {l : StrongDual ℝ V} (a : Scheme G l) {m n : ℕ} {s t : ℝ}

theorem modulus (hh : 0 < h) (u : D) (v : V) (i m : ℕ) :
    |a.atStep h i v - a.atStep h m v| ≤
      ‖l‖ * (2 * ‖v-u.val‖ + |(i:ℝ)-m| * h * ‖G u‖) := by
  have b := a.value h i (v-u.val)
  have c := a.value h m (v-u.val)
  rw [map_sub] at b c
  rw [abs_sub_comm] at c
  have d := a.osc hh u m i
  apply (abs_sub_le _ (a.atStep h i u.val) _).trans
  linarith only [b,c,d,abs_sub_le (a.atStep h i u.val) (a.atStep h m u.val) (a.atStep h m v)]

theorem change_bound (hh : 0 < h) (u w : D) {b R : ℝ}
    (e : m ≤ n) (hb : |(n:ℝ)-b| ≤ R) (hc : |(m:ℝ)-b| ≤ R)
    (k : ℕ) (hk : (k:ℝ) = b) :
    |(a.atStep h n u.val - n*h*a.atStep h k (G u)) -
        (a.atStep h m u.val - m*h*a.atStep h k (G u))| ≤
      ((n:ℝ)-m) * (h * (‖l‖ * (2 * ‖G u-w.val‖ + R * h * ‖G w‖))) := by
  apply increments (fun i => a.atStep h i u.val - i*h*a.atStep h k (G u)) _ _ e
  intro i hi hj
  have h₁ : |((i+1:ℕ):ℝ)-k| ≤ R := by
    rw [hk,abs_le]
    rw [abs_le] at hb hc
    have he : (m:ℝ) ≤ i+1 := by exact_mod_cast hi.trans (Nat.le_succ i)
    have hf : (i:ℝ)+1 ≤ n := by exact_mod_cast hj
    push_cast
    constructor <;> linarith
  have he := a.law hh i u
  rw [show a.atStep h (i+1) u.val - ((i+1:ℕ):ℝ)*h*a.atStep h k (G u) -
      (a.atStep h i u.val - i*h*a.atStep h k (G u)) =
      h*(a.atStep h (i+1) (G u)-a.atStep h k (G u)) by push_cast; linarith,
      abs_mul,abs_of_pos hh]
  apply mul_le_mul_of_nonneg_left _ hh.le
  refine (a.modulus hh w (G u) (i+1) k).trans ?_
  gcongr

end Scheme

end
end PolarHeat.Riemann.Diffusion

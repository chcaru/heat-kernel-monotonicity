/-
From the traceless lattice to a normalized class function on SU(n).
No facts about differential geometry or the group heat equation are assumed.
-/
import FirstFoot.UnitarySpectrum
import FirstFoot.RadialInterval
import FirstFoot.LengthIntegral

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Turns
noncomputable section

abbrev SU (n : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin n) ℂ)

variable {n : ℕ} {u : Fin n → ℝ} {T : ℝ}

/-- The scalar in the Poisson formula for Haar probability. -/
def scale (n : ℕ) (T : ℝ) : ℝ :=
  ((∏ i : Fin n, (i.val.factorial:ℝ)) / Real.sqrt n) *
    (Real.sqrt (π/T))^(n-1) * (2*π/T)^(n*(n-1)/2) *
      Real.exp (-π^2*n*((n:ℝ)^2-1)/(12*T))

theorem scale_pos (hn : 0 < n) (ht : 0 < T) : 0 < scale n T := by
  have h : 0 < ∏ i : Fin n, (i.val.factorial:ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos i.val
  unfold scale
  positivity

/-- The witness is chosen only for evaluating the class function.
Theorem value_eq allows *any* traceless list of eigenvalue turns. -/
def value (T : ℝ) (g : SU n) : ℝ :=
  Lattice.wrap T (coordinates g.property).choose / scale n T

theorem value_eq (T : ℝ) (g : SU n) (h : Coordinates g.val u) :
    value T g = Lattice.wrap T u / scale n T := by
  unfold value
  rw [coordinate_value T (coordinates g.property).choose_spec h]

theorem value_conjugate (T : ℝ) (g h : SU n) (U : unitary (Mat n))
    (he : g.val * (U : Mat n) = (U : Mat n) * h.val) : value T g = value T h := by
  obtain ⟨v,hv⟩ := coordinates h.property
  rw [value_eq T h hv]
  apply value_eq
  obtain ⟨hz,V,hV⟩ := hv
  refine ⟨hz,U*V,?_⟩
  change g.val * ((U : Mat n) * (V : Mat n)) = (U : Mat n) * (V : Mat n) * point v
  rw [← mul_assoc,he,mul_assoc,hV,mul_assoc]

def PathInGroup (X : Mat n) : Prop :=
  ∀ s : ℝ, NormedSpace.exp (s • X) ∈ specialUnitaryGroup (Fin n) ℂ

def ray (X : Mat n) (h : PathInGroup X) (s : ℝ) : SU n :=
  ⟨NormedSpace.exp (s • X), h s⟩

theorem velocity (X : Mat n) (h : PathInGroup X) (s : ℝ) :
    HasDerivAt (fun r => (ray X h r).val) ((ray X h s).val * X) s :=
  hasDerivAt_exp_smul_const X s

theorem value_ray (T : ℝ) (hu : (∑ i, u i) = 0) (h : PathInGroup (generator u)) (s : ℝ) :
    value T (ray (generator u) h s) = Lattice.wrap T (s • u) / scale n T := by
  apply value_eq
  refine ⟨by simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hu,mul_zero],1,?_⟩
  change NormedSpace.exp (s • generator u) * 1 = 1 * point (s • u)
  rw [← generator_smul,exponential,mul_one,one_mul]

def Shortest (X : Mat n) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ Y : Mat n, star Y = -Y → Y.trace = 0 →
    NormedSpace.exp Y = NormedSpace.exp (s • X) →
    cost (s • X) ≤ cost Y ∧ (s < 1 → cost Y = cost (s • X) → Y = s • X)

def Rises (K : SU n → ℝ) : Prop :=
  ∃ (X : Mat n) (h : PathInGroup X), star X = -X ∧ X.trace = 0 ∧
    (ray X h 0).val = 1 ∧
    (∀ s r, (ray X h (s+r)).val = (ray X h s).val * (ray X h r).val) ∧
    (∀ s, HasDerivAt (fun r => (ray X h r).val) ((ray X h s).val * X) s) ∧
    Shortest X ∧ 0 < cost X ∧ Minimizing X ∧ ∃ b ∈ Set.Ioo (0:ℝ) 1,
      (∀ s ∈ Set.Ioo b 1, 0 < deriv (fun r => K (ray X h r)) s) ∧
      StrictMonoOn (fun r => K (ray X h r)) (Set.Ioo b 1)

theorem rise_cost {b : ℝ} (hb : b < 1)
    (hi : StrictMonoOn (fun r : ℝ => Lattice.wrap T (r • u)) (Set.Ioo b 1)) :
    0 < cost (generator u) := by
  obtain ⟨p,hp,hp'⟩ := exists_between hb
  obtain ⟨q,hq,hq'⟩ := exists_between hp'
  have hu : u ≠ 0 := by
    intro h
    have he := hi (show p ∈ Set.Ioo b 1 from ⟨hp,hp'⟩) ⟨hp.trans hq,hq'⟩ hq
    simp [h] at he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  rw [square_cost]
  exact mul_pos (by positivity)
    (sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩)

theorem lift_width {d : ℕ} {y : ℝ} (hl : 0 < y) (hh : y < 1) :
    Width (Radial.lift d y) := by
  refine ⟨1/2-Radial.center d y,fun i => ?_⟩
  obtain ⟨h,h'⟩ := Radial.endpoints d hl.le hh.le i
  constructor <;> linarith

theorem rise (hn : 0 < n) (ht : 0 < T) (hu : Radial.minimal u) (hw : Width u)
    {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hd : ∀ s ∈ Set.Ioo b 1, 0 < deriv (fun r : ℝ => Lattice.wrap T (r • u)) s)
    (hi : StrictMonoOn (fun r : ℝ => Lattice.wrap T (r • u)) (Set.Ioo b 1)) :
    Rises (n := n) (value T) := by
  obtain ⟨hz,hs,ha⟩ := one_parameter hu.1
  refine ⟨generator u,hs,skew u,traceless.mpr hu.1,hz,ha,velocity _ hs,
    log_bound hu,rise_cost hb.2 hi,minimizing hu.1 hw,b,hb,?_,?_⟩
  · intro s h
    simp only [value_ray T hu.1 hs,deriv_div_const]
    exact div_pos (hd s h) (scale_pos hn ht)
  · intro x hx y hy he
    simp only [value_ray T hu.1 hs]
    exact div_lt_div_of_pos_right (hi hx hy he) (scale_pos hn ht)

end
end HeatKernel.FirstFoot.Turns

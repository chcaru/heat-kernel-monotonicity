/-
The acceleration derivative at rest vanishes by evenness in the velocity.
-/
import PolarHeat.GeodesicSpray

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma even_deriv {f : E × E → F} {x : E} (hd : DifferentiableAt ℝ f (x,0))
    (hc : ∀ y, f (y,0) = 0) (he : ∀ v, f (x,-v) = f (x,v)) :
    HasFDerivAt f (0 : E × E →L[ℝ] F) (x,0) := by
  let A := fderiv ℝ f (x,0)
  have hu := hd.hasFDerivAt
  have h₁ (u : E) : A (u,0) = 0 := by
    let L := ContinuousLinearMap.inl ℝ E E
    have h : HasFDerivAt (fun y => f (y,0)) (A.comp L) x :=
      hu.comp x L.hasFDerivAt
    simp_rw [hc] at h
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_const _ _)) u
  have h₂ (v : E) : A (0,v) = 0 := by
    let L := ContinuousLinearMap.inr ℝ E E
    have h : HasFDerivAt (fun y => f (x,y)) (A.comp L) 0 := by
      have h' := (hasFDerivAt_const (𝕜 := ℝ) x (0:E)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0:E))
      exact hu.comp 0 h'
    have hn : HasFDerivAt (fun y => f (x,-y)) (-A.comp L) 0 := by
      have h0 : HasFDerivAt (fun y => f (x,y)) (A.comp L) ((-id) (0:E)) := by simpa using h
      have h' := h0.comp (0:E) (hasFDerivAt_id (𝕜 := ℝ) (0:E)).neg
      simpa [Function.comp_def] using h'
    simp_rw [he] at hn
    have hh := DFunLike.congr_fun (h.unique hn) v
    change A (0,v) = -A (0,v) at hh
    have ht : (2 : ℝ) • A (0,v) = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero];exact hh
    exact (smul_eq_zero.mp ht).resolve_left two_ne_zero
  have ha : A = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    change A (u,v) = 0
    rw [show (u,v) = (u,(0:E)) + (0,v) by simp,map_add,h₁,h₂,add_zero]
  exact ha ▸ (show HasFDerivAt f A (x,0) from hu)

end
end PolarHeat.Geometry

/-
Transport the first-order equation along affine time changes, including the inverse change centered at an interior time.
-/
import PolarHeat.CenteredInterval

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

namespace IntervalChart

variable {U : E × E → C(I,E × E)} (H : GeodesicFamily g x U)

variable {f : ℝ → E × E} {a b : ℝ}

variable {h c t : ℝ}

open GeodesicFamily
omit [FiniteDimensional ℝ E]
lemma win_deriv (c h t : ℝ) : HasDerivAt (win c h) (2*h) t := by
  unfold win
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (2*h)).const_add (c-h))

lemma pin_deriv (c h t : ℝ) : HasDerivAt (pin c h) (2*h)⁻¹ t := by
  unfold pin
  simpa only [one_div] using ((((hasDerivAt_id' t).sub_const c).add_const h).div_const (2*h))

lemma reparam {u : ℝ → ℝ} {b : ℝ} (hu : HasDerivAt u b t)
    (hf : HasDerivAt f (spray g (f (u t))) (u t)) :
    HasDerivAt (fun s => slow b (f (u s))) (spray g (slow b (f (u t)))) t := by
  have he := hf.scomp t hu
  exact (scale_spray g _ _) ▸ (slow (E:=E) b).hasFDerivAt.comp_hasDerivAt t he

theorem compress (hf : ∀ᶠ t in 𝓝 c, HasDerivAt f (spray g (f t)) t) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), let u := fun t => slow (2*h) (f (win c h t))
      solves g u ∧ Set.MapsTo u I (ball ((f c).1,0) δ) := by
  have hc := hf.self_of_nhds.continuousAt
  have ht : ContinuousAt (fun p : ℝ × ℝ => ((f p.2).1,(2*p.1) • (f p.2).2)) (0,c) :=
    (hc.comp continuousAt_snd).fst.prodMk ((continuousAt_const.mul continuousAt_fst).smul
      (hc.comp continuousAt_snd).snd)
  have hh := ht.eventually (ball_mem_nhds _ hd)
  simp only [mul_zero,zero_smul] at hh
  have hm := shrink (P:=fun h t => HasDerivAt f (spray g (f t)) t ∧
      slow (2*h) (f t) ∈ ball ((f c).1,0) δ)
    ((continuousAt_snd.eventually hf).and hh)
  filter_upwards [hm] with h h'
  exact ⟨fun t ht => (reparam (win_deriv _ _ _) (h' t ht).1).hasDerivWithinAt,
    fun _ ht => (h' _ ht).2⟩

end IntervalChart
end
end PolarHeat.Geometry

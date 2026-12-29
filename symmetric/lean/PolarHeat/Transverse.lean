/-
The scalar equation extends to every intersection of affine root hyperplanes.
-/
import PolarHeat.PolarEquation

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}


variable {r : Factor V}

def Free (R : ι → Factor V) (x : V) := ∀ i, ¬ (R i).Singular x

omit [FiniteDimensional ℝ V] in
lemma Factor.move (hc : ¬r.Singular c) (x : V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ¬r.Singular (x + t • c) := by
  have hd : HasDerivAt (fun t : ℝ => r.phase (x + t • c)) (π * ⟪r.a,c⟫) 0 := by
    simp only [r.phase_add]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (π * ⟪r.a,c⟫)).const_add (r.phase x)
  by_cases hs : r.Singular x
  · have hn : ⟪r.a,c⟫ ≠ 0 := fun e => hc (by simp [Singular,phase,e])
    have hl : cos (r.phase x) ≠ 0 := by
      intro e
      have h := sin_sq_add_cos_sq (r.phase x)
      rw [show sin (r.phase x) = 0 from hs,e] at h
      norm_num at h
    exact (hd.sin.eventually_ne (by simpa using mul_ne_zero hl (mul_ne_zero pi_ne_zero hn))
      (c := 0)).filter_mono (nhdsGT_le_nhdsNE 0)
  exact (hd.sin.continuousAt.continuousWithinAt (s := Set.Ioi 0)).eventually
    (eventually_ne_nhds (by simpa using (show sin (r.phase x) ≠ 0 from hs)))

omit [FiniteDimensional ℝ V] in
lemma transverse (hc : ¬r.Singular c) (hu : ContDiff ℝ ∞ u) (hn : r.Neumann u) (z : ℝ × V) :
    Tendsto (fun t : ℝ => r.drift u (z + t • spatial c)) (𝓝[>] 0) (𝓝 (r.drift u z)) := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, r.m * π * cot (r.phase (z.2 + t • c)) *
      D (spatial r.a) u (z + t • spatial c) = r.drift u (z + t • spatial c) := by
    filter_upwards [Factor.move hc z.2] with t ht
    rw [Factor.drift, if_neg (show ¬r.Singular (z + t • spatial c).2 from ht)]
    rfl
  refine Tendsto.congr' he ?_
  by_cases hs : r.Singular z.2
  · exact (r.drift_limit hn hu hs (show ⟪r.a,c⟫ ≠ 0 from
      fun e => hc (by simp [Factor.Singular,Factor.phase,e]))).mono_left (nhdsGT_le_nhdsNE 0)
  rw [Factor.drift, if_neg hs]
  simpa only [zero_smul, add_zero] using
    ((r.cot_deriv z.2 c hs).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul (along_cont (smoothD hu (spatial r.a)) z c)

lemma extend_equation (hc : Free R c) (hu : ContDiff ℝ ∞ u) (hn : ∀ i, (R i).Neumann u)
    (h : ∀ z : ℝ × V, 0 < z.1 → Free R z.2 → D clock u z = generator R u z)
    (hz : 0 < z.1) : D clock u z = generator R u z := by
  refine tendsto_nhds_unique_of_eventuallyEq (along_cont (smoothD hu clock) z c)
    (g := fun t : ℝ => generator R u (z + t • spatial c)) ?_ ?_
  · exact (tendsto_finsetSum _ (fun _ _ => along_cont (smoothD (smoothD hu _) _) z c)).add
      (tendsto_finsetSum _ (fun i _ => transverse (hc i) hu (hn i) z))
  filter_upwards [eventually_all.mpr (fun i => Factor.move (hc i) z.2)] with t ht
  exact h _ (by simpa [spatial] using hz) ht
end
end PolarHeat.PDE

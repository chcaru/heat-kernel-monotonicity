/-
Transfer of a strict radial derivative or nonzero edge derivative to a fixed late rise.
-/
import PolarHeat.CyclicDerivatives

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {d k' : ℕ} {l : ℤ}

open Harmonic Spacing

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    {ρ c : ℝ} {F : V → ℝ} (a : Leading D ρ F)
include a

lemma Leading.derivative {v : V} (hd : HasDerivAt (fun u : ℝ => F (x+u • v)) c 0) :
    ∃ b : ℝ, 0 < b ∧ fderiv ℝ (D.layer (rate ρ)) x v = b*c := by
  obtain ⟨_,_,_,t,b,hb,he⟩ := a
  have hn := fixed_line ((D.layer_smooth (rate ρ)).differentiable (by simp) x) v
  simp only [he] at hn
  exact ⟨b,hb,hn.unique ((hd.const_mul b).const_add t)⟩

lemma Leading.radial (hc : 0 < c)
    (hd : HasDerivAt (fun u : ℝ => F (u • x)) c 1) :
    ∀ᶠ t in atTop, 0 < fderiv ℝ (D.profile t) x x := by
  have hu := hd.scomp_of_eq (0:ℝ) (show HasDerivAt (fun u : ℝ => 1+u) 1 0 by
    simpa using (hasDerivAt_id' (0:ℝ)).const_add 1) (by simp)
  have h : HasDerivAt (fun u : ℝ => F (x+u • x)) c 0 := by
    simpa [Function.comp_def,add_smul] using hu
  obtain ⟨b,hb,he⟩ := a.derivative h
  have hm := D.slope_limit a.2.1 x x
  rw [he] at hm
  exact (hm.eventually (lt_mem_nhds (mul_pos hb hc))).mono fun t ht =>
    pos_of_mul_pos_right ht (exp_pos _).le

lemma Leading.edge [DiscreteTopology L] (law : Law L R D) (h : 4 ≤ n)
    (hp : Foot L (point e i j) (direction e j)) (hc : c ≠ 0)
    (hd : HasDerivAt (fun u => F (track e i j u)) c (middlePoint n)) :
    NormalRise L D.profile := by
  have hu := hd.scomp_of_eq (0:ℝ) (show HasDerivAt (fun u : ℝ => middlePoint n+u) 1 0 by
    simpa using (hasDerivAt_id' (0:ℝ)).const_add (middlePoint n)) (by simp)
  have h₀ : HasDerivAt (fun u : ℝ => F (point e i j + u • direction e j)) c 0 := by
    simpa only [Function.comp_def,through _ _ _ _ h,smul_eq_mul,one_mul] using hu
  obtain ⟨b,hb,he⟩ := a.derivative h₀
  exact hp.rise (D.regular law.periodic) (D.leading a.2.1 (by rw [he];exact mul_ne_zero hb.ne' hc))

end
end PolarHeat.TypeA

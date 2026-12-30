/-
Integer transitions in the E tables act by the geometric simple reflections on root vectors.
-/
import PolarHeat.EGram

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n l i j : ℕ} {v : ℕ → V} {ρ : ℝ}

namespace Prong
open Exceptional

omit [Fintype ι] in
theorem opposite {a : Fin n → V} {r : ℝ} (d : Diagram r a) {i : Fin n} (hx : x ∈ Exceptional.support a i) :
    -x ∈ Exceptional.support a i := by
  obtain ⟨k,he,hk⟩ := d.reflection_closed hx x hx
  rw [real_inner_self_eq_norm_sq,d.size hx] at he
  have he' := mul_right_cancel₀ d.pos.ne' he
  rwa [← he',show x - (2:ℝ) • x = -x by module] at hk

omit [Fintype ι] in
theorem conjugate (hp : 0 < ρ) (he : ‖a‖^2 = 2*ρ) (x : V) :
    Exceptional.reflection ρ⁻¹ (ρ⁻¹ • a) (ρ⁻¹ • x) = ρ⁻¹ • reflect a x := by
  rw [Exceptional.reflection,reflect_eq,height_eq,real_inner_comm a,he,real_inner_smul_left,
    real_inner_smul_right,smul_sub,smul_smul,smul_smul]
  congr 2
  field_simp

variable (h : Prong R q 2 l v b) (f : Frame R q)
include h f

theorem rotate (hp : 0 < ρ) (he : ‖v 0‖^2 = 2*ρ) (i : Fin (l+4)) (x : V) :
    Exceptional.reflection ρ⁻¹ (axes ρ v b i) (ρ⁻¹ • x) = ρ⁻¹ • reflect (labeled v b i) x := by
  rw [axes]
  apply conjugate hp
  rw [labeled]
  split
  · exact (h.extra_data f).1.trans he
  exact (h.equal f (slot_le i)).1.trans he

theorem orbit_mem (hp : 0 < ρ) (he : ‖v 0‖^2 = 2*ρ) (i : Fin (l+4))
    (hx : ρ⁻¹ • x ∈ Exceptional.support (axes ρ v b) i) : x ∈ roots R := by
  obtain ⟨u,hu,eu⟩ := hx
  have d := h.diagram f hp he
  have hc : ∃ y ∈ roots R, combine (axes ρ v b) u = ρ⁻¹ • y := by
    clear eu
    induction hu with
    | start => exact ⟨_,(h.labels i).1.1,vertex_value _ _⟩
    | step _ j ih =>
      obtain ⟨y,hy,ey⟩ := ih
      rw [← d.reflect,ey,h.rotate f hp he]
      exact ⟨_,f.closed (h.labels j).1.1 hy,rfl⟩
  obtain ⟨y,hy,ey⟩ := hc
  have ex : y = x := by
    have e := congrArg (fun z : V => ρ • z) (ey.symm.trans eu)
    simpa [smul_inv_smul₀ hp.ne'] using e
  exact ex ▸ hy

end Prong

end
end PolarHeat.Dynkin

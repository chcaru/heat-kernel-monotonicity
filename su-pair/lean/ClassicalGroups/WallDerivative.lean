/-
Directional derivatives on the plane. The affine wall through the far central vertex.
-/
import ClassicalGroups.ClosedBounds

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

theorem linear_derivative {u v : ℝ → ℝ} {s : ℝ} (hu : HasDerivAt u a s)
    (hv : HasDerivAt v b s) (h : DifferentiableAt ℝ (Value F) (t,u s,v s)) :
    HasDerivAt (fun r => F t (u r) (v r))
      (a*dx F t (u s) (v s) + b*dy F t (u s) (v s)) s := by
  have hd := h.hasFDerivAt.comp_hasDerivAt (f := fun r => (t,u r,v r)) s
    ((hasDerivAt_const s t).prodMk (hu.prodMk hv))
  apply hd.congr_deriv
  rw [dx_value h,dy_value h,show ((0,a,b):Variables) =
    a • ((0,1,0):Variables) + b • ((0,0,1):Variables) by simp [Prod.smul_mk,Prod.mk_add_mk],
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem line (ht : 0 < t) (x y a b : ℝ) :
    HasDerivAt (fun r => heat t (x+r*a) (y+r*b))
      (a*dx heat t x y + b*dy heat t x y) 0 := by
  have hd := linear_derivative (F := heat)
    (((hasDerivAt_id' (0:ℝ)).mul_const a).const_add x)
    (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add y)
    ((regular (t,x+0*a,y+0*b) ht).differentiableAt (by norm_num))
  simpa only [one_mul,zero_mul,add_zero] using hd

theorem reflect (ht : 0 < t) (x y : ℝ) :
    heat t x y = heat t ((x+3*y)/2) ((x-y)/2) := by
  have h : triple ((x+3*y)/2) ((x-y)/2) = triple x y ∘ Equiv.swap 1 2 := by
    funext i
    fin_cases i
    · change ((x+3*y)/2+(x-y)/2)/(2*π) = (x+y)/(2*π); ring
    · change (-2*((x-y)/2))/(2*π) = (y-x)/(2*π); ring
    · change ((x-y)/2-(x+3*y)/2)/(2*π) = -2*y/(2*π); ring
  have h' := diag_perm (by decide) ht (triple_zero x y) (Equiv.swap 1 2)
  simp only [heat,kernel,Reduction.group,MatrixHeat.diag,h]
  exact h'.symm

theorem wall (ht : 0 < t) (hw : 3*y=x) : dx heat t x y = dy heat t x y := by
  have h : (fun r : ℝ => heat t (x+r*1) (y+r*0)) =
      fun r : ℝ => heat t (x+r*(1/2)) (y+r*(1/2)) := by
    funext r
    rw [reflect ht]
    congr 1 <;> linarith
  have hd := line ht x y 1 0
  rw [h] at hd
  linarith [hd.unique (line ht x y (1/2) (1/2))]

theorem far (ht : 0 < t) : dy heat t π (π/3) = 0 := by
  rw [← wall ht (by ring : 3*(π/3)=π),dx_pi ht]

def vertex (x y : ℝ) :=
  (x = 0 ∧ y = 0) ∨ (x = π ∧ y = 0) ∨ (x = π ∧ y = π/3)

theorem vertex_zero (ht : 0 < t) (hv : vertex x y) :
    dx heat t x y = 0 ∧ dy heat t x y = 0 := by
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨dx_zero ht _,dy_zero ht _⟩
  · exact ⟨dx_pi ht _,dy_zero ht _⟩
  · exact ⟨dx_pi ht _,far ht⟩

theorem radial_neg (ht : 0 < t) (hc : cell true x y) (hv : ¬vertex x y) :
    x * dx heat t x y + y * dy heat t x y < 0 := by
  obtain ⟨c,hp,h⟩ := strict_closed ht
  obtain ⟨h1,h2⟩ := h x y hc
  rcases (cell_x hc).eq_or_lt with h0|hx
  · exact (hv (.inl ⟨h0.symm,by linarith [hc.1,hc.2.1]⟩)).elim
  rcases hc.2.2.1.eq_or_lt with hπ|hπ
  · have hy := lt_of_le_of_ne hc.1 (fun h => hv (.inr (.inl ⟨hπ,h.symm⟩)))
    have hy' := lt_of_le_of_ne (cell_y hc) (fun h => hv (.inr (.inr ⟨hπ,h⟩)))
    rw [show dx heat t x y = 0 by rw [hπ,dx_pi ht],mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg hy (dy_neg ht hc hy hy')
  have hneg := (mul_nonneg hp.le (k_control hc).1).trans h2
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hx (dx_neg ht hc hx hπ))
    (mul_nonpos_of_nonneg_of_nonpos hc.1 (neg_nonneg.mp hneg))

theorem zero_iff (ht : 0 < t) (hc : cell true x y) :
    x * dx heat t x y + y * dy heat t x y = 0 ↔ vertex x y := by
  constructor
  · exact fun h => by_contra fun hv => (radial_neg ht hc hv).ne h
  intro hv
  rw [(vertex_zero ht hv).1,(vertex_zero ht hv).2,mul_zero,mul_zero,zero_add]
end
end HeatKernel.FirstFoot.Triangle

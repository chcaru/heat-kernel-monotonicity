/-
A bilinear heat equation on two smooth real functions implies all three jet equations.
-/
import FirstFoot.JetExpansion

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

structure Sheet where
  P : ℝ → ℝ → Jet
  K : ℝ → ℝ → Jet
  horizontal : ∀ t, 0 < t → Spatial (P t)
  first : ∀ t, 0 < t → ∀ x, HasDerivAt (fun y => (K t y).a) (K t x).b x
  second : ∀ t, 0 < t → ∀ x, HasDerivAt (fun y => (K t y).b) (K t x).c x
  chain : ∀ {t v : ℝ} {γ : ℝ → ℝ}, 0 < t → HasDerivAt γ v t →
    Along (fun s => P s (γ s)) (K t (γ t)) v t

def heat (σ : ℝ) (p q k l : Jet) :=
  k.a*q.a - p.a*l.a + σ*(p.c*q.a - 2*p.b*q.b + p.a*q.c)

def firstHeat (σ : ℝ) (p q k l : Jet) :=
  k.b*q.a + k.a*q.b - p.b*l.a - p.a*l.b +
    σ*(p.d*q.a - p.c*q.b - p.b*q.c + p.a*q.d)

def secondHeat (σ : ℝ) (p q k l : Jet) :=
  k.c*q.a + 2*k.b*q.b + k.a*q.c - p.c*l.a - 2*p.b*l.b - p.a*l.c +
    σ*(p.e*q.a - 2*p.c*q.c + p.a*q.e)

namespace Sheet

variable (A B : Sheet) (σ : ℝ) {t : ℝ}

theorem heat_d (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => heat σ (A.P t y) (B.P t y) (A.K t y) (B.K t y))
      (firstHeat σ (A.P t x) (B.P t x) (A.K t x) (B.K t x)) x := by
  have p := A.horizontal t ht
  have q := B.horizontal t ht
  refine ((((A.first t ht x).fun_mul (q.a x)).fun_sub
    ((p.a x).fun_mul (B.first t ht x))).fun_add
      (((((p.c x).fun_mul (q.a x)).fun_sub (((p.b x).const_mul 2).fun_mul (q.b x))).fun_add
        ((p.a x).fun_mul (q.c x))).const_mul σ)).congr_deriv ?_
  unfold firstHeat
  ring

theorem heat_dd (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => firstHeat σ (A.P t y) (B.P t y) (A.K t y) (B.K t y))
      (secondHeat σ (A.P t x) (B.P t x) (A.K t x) (B.K t x)) x := by
  have p := A.horizontal t ht
  have q := B.horizontal t ht
  refine ((((((A.second t ht x).fun_mul (q.a x)).fun_add
    ((A.first t ht x).fun_mul (q.b x))).fun_sub
      ((p.b x).fun_mul (B.first t ht x))).fun_sub
        ((p.a x).fun_mul (B.second t ht x))).fun_add
          ((((((p.d x).fun_mul (q.a x)).fun_sub ((p.c x).fun_mul (q.b x))).fun_sub
            ((p.b x).fun_mul (q.c x))).fun_add ((p.a x).fun_mul (q.d x))).const_mul σ)).congr_deriv ?_
  unfold secondHeat
  ring

end Sheet

def Bilinear (σ : ℝ) (A B : Sheet) := ∀ t, 0 < t → ∀ x,
  heat σ (A.P t x) (B.P t x) (A.K t x) (B.K t x) = 0

theorem Bilinear.jets {σ : ℝ} {A B : Sheet} (h : Bilinear σ A B)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Hirota σ (A.P t x) (B.P t x) (A.K t x) (B.K t x) := by
  have he (y : ℝ) := Spatial.same (A.heat_d B σ ht y) (hasDerivAt_const y (0:ℝ)) (h t ht)
  exact ⟨h t ht x,he x,Spatial.same (A.heat_dd B σ ht x) (hasDerivAt_const x (0:ℝ)) he⟩

end Jets

end
end HeatKernel.FirstFoot

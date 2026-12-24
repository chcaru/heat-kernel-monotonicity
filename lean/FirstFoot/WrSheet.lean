/-
A bank of scalar backward heat solutions generates a smooth sheet for every minor.
-/
import FirstFoot.WrMoving

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

open Jets

variable {n m : ℕ}

structure Heat (n : ℕ) where
  p : ℝ → ℝ → Bank n
  space : ∀ {t}, 0 < t → ∀ (x : ℝ) (k : ℕ) (j : Fin n),
    HasDerivAt (fun y => p t y k j) (p t x (k+1) j) x
  path : ∀ {t v : ℝ} {γ : ℝ → ℝ}, 0 < t → HasDerivAt γ v t → ∀ (k : ℕ) (j : Fin n),
    HasDerivAt (fun s => p s (γ s) k j) (-p t (γ t) (k+2) j + v*p t (γ t) (k+1) j) t

def spaceJet (F : Orders n → ℝ) (w : Orders n) : Jet :=
  ⟨F w, step 1 F w, step 1 (step 1 F) w, step 1 (step 1 (step 1 F)) w,
    step 1 (step 1 (step 1 (step 1 F))) w⟩

def timeJet (F : Orders n → ℝ) (w : Orders n) : Jet :=
  ⟨-step 2 F w, -step 2 (step 1 F) w, -step 2 (step 1 (step 1 F)) w, 0, 0⟩

namespace Heat

variable (f : Heat n) {t : ℝ}

def select (e : Fin m → Fin n) : Heat m where
  p t x k := f.p t x k ∘ e
  space ht x k _ := f.space ht x k _
  path ht h k _ := f.path ht h k _

theorem horizontal (ht : 0 < t) (x : ℝ) :
    Horizontal (fun y => minor (f.p t y)) x :=
  minor_x (fun k => hasDerivAt_pi.mpr (f.space ht x k))

theorem moving (ht : 0 < t) {γ : ℝ → ℝ} {v : ℝ} (h : HasDerivAt γ v t) :
    Moving (fun s => minor (f.p s (γ s))) t v :=
  minor_t (fun k => hasDerivAt_pi.mpr (f.path ht h k))

def sheet (w : Orders n) : Sheet where
  P t x := spaceJet (minor (f.p t x)) w
  K t x := timeJet (minor (f.p t x)) w
  horizontal _ ht := by
    have h := f.horizontal ht
    exact ⟨fun x => h x w,fun x => (h x).more 1 w,fun x => ((h x).more 1).more 1 w,
      fun x => (((h x).more 1).more 1).more 1 w⟩
  first _ ht x := by
    have h := ((f.horizontal ht x).more 2 w).neg
    rw [step_comm 1 2] at h
    exact h
  second _ ht x := by
    have h := (((f.horizontal ht x).more 1).more 2 w).neg
    rw [step_comm 1 2] at h
    exact h
  chain ht h := by
    have k := f.moving ht h
    exact ⟨k w,k.more w,k.more.more w⟩

end Heat

end Wronskians

end
end HeatKernel.FirstFoot

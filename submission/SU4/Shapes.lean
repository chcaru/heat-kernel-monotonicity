/-
Collect the first two nonconstant widths by frequency.
-/
import SU4.Series

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay

set_option maxHeartbeats 500000

lemma shape000 (f : ℕ → ℝ) :
    Label.eval ⟨0,0,0⟩ f = f 0 := by
  norm_num [Label.eval,basis4,basis3,basis2,Label.A,Label.B,Label.C,
    Finset.sum_range_succ,freqN,row,col]

lemma shape100 (f : ℕ → ℝ) :
    Label.eval ⟨1,0,0⟩ f = f 1 + 2*f 5 + f 11 := by
  norm_num [Label.eval,basis4,basis3,basis2,Label.A,Label.B,Label.C,
    Finset.sum_range_succ,freqN,row,col]
  ring

lemma shape010 (f : ℕ → ℝ) :
    Label.eval ⟨0,1,0⟩ f = 4*f 6 + 2*f 10 := by
  norm_num [Label.eval,basis4,basis3,basis2,Label.A,Label.B,Label.C,
    Finset.sum_range_succ,freqN,row,col]
  ring

lemma shape001 (f : ℕ → ℝ) :
    Label.eval ⟨0,0,1⟩ f = f 1 + 2*f 5 + f 11 := by
  norm_num [Label.eval,basis4,basis3,basis2,Label.A,Label.B,Label.C,
    Finset.sum_range_succ,freqN,row,col]
  ring

lemma shape200 (f : ℕ → ℝ) :
    Label.eval ⟨2,0,0⟩ f = f 2 + 4*f 6 + 4*f 10 + f 22 := by
  norm_num [Label.eval,basis4,basis3,basis2,Label.A,Label.B,Label.C,
    Finset.sum_range_succ,freqN,row,col]
  ring

lemma shape110 (f : ℕ → ℝ) :
    Label.eval ⟨1,1,0⟩ f = 4*f 1 + 4*f 5 + 2*f 7 + f 9 + 4*f 11 + 2*f 15 + 2*f 17 + f 21 := by
  norm_num [Label.eval,basis4,basis3,basis2,Label.A,Label.B,Label.C,
    Finset.sum_range_succ,freqN,row,col]
  ring

lemma shape101 (f : ℕ → ℝ) :
    Label.eval ⟨1,0,1⟩ f = 5*f 0 + 4*f 4 + 2*f 12 + 4*f 16 := by
  norm_num [Label.eval,basis4,basis3,basis2,Label.A,Label.B,Label.C,
    Finset.sum_range_succ,freqN,row,col]
  ring

lemma shape020 (f : ℕ → ℝ) :
    Label.eval ⟨0,2,0⟩ f = 4*f 0 + 4*f 4 + 6*f 12 + 4*f 16 + 2*f 20 := by
  norm_num [Label.eval,basis4,basis3,basis2,Label.A,Label.B,Label.C,
    Finset.sum_range_succ,freqN,row,col]
  ring

lemma shape011 (f : ℕ → ℝ) :
    Label.eval ⟨0,1,1⟩ f = 4*f 1 + 4*f 5 + 2*f 7 + f 9 + 4*f 11 + 2*f 15 + 2*f 17 + f 21 := by
  norm_num [Label.eval,basis4,basis3,basis2,Label.A,Label.B,Label.C,
    Finset.sum_range_succ,freqN,row,col]
  ring

lemma shape002 (f : ℕ → ℝ) :
    Label.eval ⟨0,0,2⟩ f = f 2 + 4*f 6 + 4*f 10 + f 22 := by
  norm_num [Label.eval,basis4,basis3,basis2,Label.A,Label.B,Label.C,
    Finset.sum_range_succ,freqN,row,col]
  ring

end
end HeatKernel.FirstFoot.Witness

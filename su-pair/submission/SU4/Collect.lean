/-
Sum the ten small characters by Casimir exponent. The letters v and q
are the two positive factors exp(-(t - 3/2)/4) and exp(-3/8).
-/
import SU4.Shapes

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay

def block15 (f : ℕ → ℝ) : ℝ := 8*f 1 + 16*f 5 + 8*f 11
def block20 (f : ℕ → ℝ) : ℝ := 24*f 6 + 12*f 10
def block32 (f : ℕ → ℝ) : ℝ := 75*f 0 + 60*f 4 + 30*f 12 + 60*f 16
def block36 (f : ℕ → ℝ) : ℝ := 20*f 2 + 80*f 6 + 80*f 10 + 20*f 22
def block39 (f : ℕ → ℝ) : ℝ := 160*f 1 + 160*f 5 + 80*f 7 + 40*f 9 + 160*f 11 + 80*f 15 + 80*f 17 + 40*f 21
def block48 (f : ℕ → ℝ) : ℝ := 80*f 0 + 80*f 4 + 120*f 12 + 80*f 16 + 40*f 20

def small (f : ℕ → ℝ) (v : ℝ) :=
  q^15 * block15 f +
  q^20 * block20 f * v^5 +
  q^32 * block32 f * v^17 +
  q^36 * block36 f * v^21 +
  q^39 * block39 f * v^24 +
  q^48 * block48 f * v^33

set_option maxHeartbeats 500000 in
theorem collect (t s : ℝ) :
    initial t s = small (rate s) (amp t) * amp t^15 := by
  have hz : rate s 0 = 0 := by simp [rate,freqR]
  norm_num [initial,Finset.sum_range_succ,velocity,shell0,shell1,shell2,Label.slope,
    shape000,shape100,shape010,shape001,shape200,
    shape110,shape101,shape020,shape011,shape002,hz,
    Label.weight,Label.D,Label.P,small,block15,block20,block32,block36,block39,block48]
  ring

end
end HeatKernel.FirstFoot.Witness

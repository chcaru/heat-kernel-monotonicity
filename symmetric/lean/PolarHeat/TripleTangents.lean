/-
Radial drifts of the four elementary symmetric modes.
-/
import PolarHeat.PairTangents

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section


variable {x y z : ℝ} {u v u' v' m s : ℝ}


def sig (x y z : ℝ) := Z x + Z y + Z z
def tau (x y z : ℝ) := Z x*Z y + Z x*Z z + Z y*Z z
def top (x y z : ℝ) := Z x*Z y*Z z
def spin (x y z : ℝ) := cos x*cos y*cos z

lemma spin_drift (h : Safe x y z) :
    drift m s x y z (sin x*cos y*cos z) (sin y*cos x*cos z) (sin z*cos x*cos y) =
      (3*s+6*m)*spin x y z := by
  rw [drift,times,spin_pair h.ab,
    mul_right_comm (sin x) (cos y) (cos z),times,spin_pair h.ac,
    mul_right_comm (sin y) (cos x) (cos z),mul_right_comm (sin z) (cos x) (cos y),
    times,spin_pair h.bc]
  simp only [← mul_assoc,cot_sin h.a,cot_sin h.b,cot_sin h.c,spin]
  ring

lemma one_drift (h : Safe x y z) : drift m s x y z (Y x) (Y y) (Y z) =
    (2*s+8*m)*sig x y z + 6*s := by
  rw [drift,short h.a,short h.b,short h.c,first_pair h.ab,first_pair h.ac,first_pair h.bc,sig]
  ring

lemma two_drift (h : Safe x y z) :
    drift m s x y z (Y x*Z y+Y x*Z z) (Y y*Z x+Y y*Z z) (Y z*Z x+Y z*Z y) =
      (4*s+12*m)*tau x y z + 4*s*sig x y z + 12*m := by
  have he (a b c : ℝ) (h : sin (a-b) ≠ 0 ∧ sin (a+b) ≠ 0) :
      mix a b (Y a*Z b+Y a*Z c) (Y b*Z a+Y b*Z c) =
        4*(1+Z a*Z b)+4*(Z a+Z b)*Z c := by
    rw [add_mix,times,second_pair h,first_pair h]
  rw [drift,he x y z h.ab,add_comm (Y x*Z y),he x z y h.ac,
    add_comm (Y y*Z x),add_comm (Y z*Z x),he y z x h.bc]
  simp only [mul_add,← mul_assoc,short h.a,short h.b,short h.c,tau,sig]
  ring

lemma three_drift (h : Safe x y z) :
    drift m s x y z (Y x*Z y*Z z) (Y y*Z x*Z z) (Y z*Z x*Z y) =
      (6*s+12*m)*top x y z + 2*s*tau x y z + 4*m*sig x y z := by
  rw [drift,times,second_pair h.ab,
    mul_right_comm (Y x) (Z y) (Z z),times,second_pair h.ac,
    mul_right_comm (Y y) (Z x) (Z z),mul_right_comm (Y z) (Z x) (Z y),times,second_pair h.bc]
  simp only [← mul_assoc,short h.a,short h.b,short h.c,tau,sig,top]
  ring

lemma linear (x y z u v w i j k a b : ℝ) :
    drift m s x y z (u*a+i*b) (v*a+j*b) (w*a+k*b) =
      drift m s x y z u v w * a + drift m s x y z i j k * b := by
  unfold drift mix;ring
end
end PolarHeat.ClassicalType.Band

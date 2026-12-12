module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace BN

/-- The affine Jacobian equations of the quartic have only the origin as a
solution over any field of characteristic different from 2, 3 and 5.  In
particular the test works over arbitrary extensions of the ground field. -/
theorem smooth_of_char {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (w x y z : K)
    (hf : w*x^3-z*y^3+(w^2-z^2)*(w*z-2*x*y)=0)
    (hw : x^3+3*w^2*z-z^3-4*w*x*y=0)
    (hx : 3*w*x^2-2*y*(w^2-z^2)=0)
    (hy : -3*z*y^2-2*x*(w^2-z^2)=0)
    (hz : -y^3+w^3-3*w*z^2+4*z*x*y=0) :
    w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  -- First eliminate the locus on which the difference of squares is invertible.
  have hd : w^2 - z^2 = 0 := by
    by_contra hd
    have hr : 3*(w*z) - 2*(x*y) = 0 := by
      apply (mul_eq_zero_iff_left hd).mp
      linear_combination 3*hf - x*hx - y*hy
    by_cases hv : x*y = 0
    · have hu : w*z = 0 := by
        apply (mul_eq_zero_iff_left h3).mp
        linear_combination hr + 2*hv
      have hxy : x = 0 ∧ y = 0 := by
        rcases mul_eq_zero.mp hv with hx0 | hy0
        · refine ⟨hx0, ?_⟩
          apply (mul_eq_zero_iff_left (mul_ne_zero h2 hd)).mp
          linear_combination 3*w*x*hx0 - hx
        · refine ⟨?_, hy0⟩
          apply (mul_eq_zero_iff_left (mul_ne_zero h2 hd)).mp
          linear_combination -3*z*y*hy0 - hy
      obtain ⟨hx0, hy0⟩ := hxy
      rcases mul_eq_zero.mp hu with hw0 | hz0
      · have hz0 : z = 0 := by
          apply eq_zero_of_pow_eq_zero (n := 3)
          simpa [hw0, hx0] using hw
        exact hd (by simp [hw0, hz0])
      · have hw0 : w = 0 := by
          apply eq_zero_of_pow_eq_zero (n := 3)
          simpa [hz0, hy0] using hz
        exact hd (by simp [hw0, hz0])
    · have hu : w*z ≠ 0 := by
        intro hu
        apply mul_ne_zero h2 hv
        linear_combination 3*hu - hr
      have hs : w^2 + z^2 = 0 := by
        apply (mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero h2 h3) hu)).mp
        linear_combination (5*w^2+z^2)*hr - 3*w*hw + x*hx
      have hp : 4*(w^2-z^2)^2 + 9*(w*z)*(x*y) = 0 := by
        apply (mul_eq_zero_iff_left hv).mp
        linear_combination 3*z*y^2*hx - 2*y*(w^2-z^2)*hy
      apply mul_ne_zero h5 (pow_ne_zero 2 hu)
      linear_combination -2*hp - 9*(w*z)*hr + 8*(w^2+z^2)*hs
  -- On the two diagonals the partial derivatives collapse to monomials.
  have hw0 : w = 0 := by
    by_contra h
    have hx0 : x = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      apply (mul_eq_zero_iff_left (mul_ne_zero h3 h)).mp
      linear_combination hx + 2*y*hd
    have hz0 : z = 0 := by
      apply (mul_eq_zero_iff_left (mul_ne_zero h2 (pow_ne_zero 2 h))).mp
      linear_combination hw - z*hd + (4*w*y-x^2)*hx0
    apply pow_ne_zero 2 h
    simpa [hz0] using hd
  have hz0 : z = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    simpa [hw0] using hd
  refine ⟨hw0, ?_, ?_, hz0⟩
  · apply eq_zero_of_pow_eq_zero (n := 3)
    simpa [hw0, hz0] using hw
  · apply eq_zero_of_pow_eq_zero (n := 3)
    simpa [hw0, hz0] using hz

/-- Geometric Jacobian test in characteristic seven. -/
theorem smooth {K : Type*} [Field K] [CharP K 7] (w x y z : K)
    (hf : w*x^3-z*y^3+(w^2-z^2)*(w*z-2*x*y)=0)
    (hw : x^3+3*w^2*z-z^3-4*w*x*y=0)
    (hx : 3*w*x^2-2*y*(w^2-z^2)=0)
    (hy : -3*z*y^2-2*x*(w^2-z^2)=0)
    (hz : -y^3+w^3-3*w*z^2+4*z*x*y=0) :
    w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  have h7 : (7 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 7
  refine smooth_of_char ?_ ?_ ?_ w x y z hf hw hx hy hz
  · intro h
    apply one_ne_zero (α := K)
    linear_combination 4*h - h7
  · intro h
    apply one_ne_zero (α := K)
    linear_combination h7 - 2*h
  · intro h
    apply one_ne_zero (α := K)
    linear_combination 3*h - 2*h7

end BN

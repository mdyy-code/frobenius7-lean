module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import BN.Smooth

@[expose] public section

namespace BN
open MvPolynomial

/-- The defining quartic in the order W, X, Y, Z. -/
noncomputable def quarticPoly (K : Type*) [Field K] : MvPolynomial (Fin 4) K :=
  X 0 * X 1 ^ 3 - X 3 * X 2 ^ 3 +
    (X 0 ^ 2 - X 3 ^ 2) * (X 0 * X 3 - C (2 : K) * X 1 * X 2)

theorem quartic_homogeneous {K : Type*} [Field K] :
    (quarticPoly K).IsHomogeneous 4 := by
  have h (i : Fin 4) : (X i : MvPolynomial (Fin 4) K).IsHomogeneous 1 :=
    isHomogeneous_X K i
  exact (((h 0).mul ((h 1).pow 3)).sub ((h 3).mul ((h 2).pow 3))).add
    ((((h 0).pow 2).sub ((h 3).pow 2)).mul
      (((h 0).mul (h 3)).sub (((h 1).C_mul 2).mul (h 2))))

/-- Evaluate the polynomial and its four formal partial derivatives. -/
theorem quartic_values {K : Type*} [Field K] (w x y z : K) :
    eval ![w,x,y,z] (quarticPoly K) = w*x^3-z*y^3+(w^2-z^2)*(w*z-2*x*y) ∧
    eval ![w,x,y,z] (pderiv 0 (quarticPoly K)) = x^3+3*w^2*z-z^3-4*w*x*y ∧
    eval ![w,x,y,z] (pderiv 1 (quarticPoly K)) = 3*w*x^2-2*y*(w^2-z^2) ∧
    eval ![w,x,y,z] (pderiv 2 (quarticPoly K)) = -3*z*y^2-2*x*(w^2-z^2) ∧
    eval ![w,x,y,z] (pderiv 3 (quarticPoly K)) = -y^3+w^3-3*w*z^2+4*z*x*y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [quarticPoly]
  all_goals
    simp +decide [quarticPoly]
    ring

theorem quartic_ne_zero {K : Type*} [Field K] : quarticPoly K ≠ 0 := by
  intro h
  have he := (quartic_values (1 : K) 1 0 0).1
  simp [h] at he

theorem quartic_degree {K : Type*} [Field K] :
    (quarticPoly K).totalDegree = 4 :=
  quartic_homogeneous.totalDegree quartic_ne_zero

/-- Over every field of characteristic seven, no nonzero vector is a
common zero of the quartic and its four formal partial derivatives. -/
theorem quartic_jacobian {K : Type*} [Field K] [CharP K 7] (u : Fin 4 → K)
    (hf : eval u (quarticPoly K) = 0)
    (hp : ∀ i : Fin 4, eval u (pderiv i (quarticPoly K)) = 0) :
    u = 0 := by
  have he : ![u 0, u 1, u 2, u 3] = u := by
    funext i
    fin_cases i <;> rfl
  have h := quartic_values (u 0) (u 1) (u 2) (u 3)
  rw [he] at h
  obtain ⟨h0, hw, hx, hy, hz⟩ := h
  obtain ⟨hw0, hx0, hy0, hz0⟩ := smooth (u 0) (u 1) (u 2) (u 3)
    (h0.symm.trans hf) (hw.symm.trans (hp 0)) (hx.symm.trans (hp 1))
    (hy.symm.trans (hp 2)) (hz.symm.trans (hp 3))
  funext i
  fin_cases i
  · exact hw0
  · exact hx0
  · exact hy0
  · exact hz0

/-- Extending the coefficient field preserves this defining equation. -/
theorem quartic_map {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    MvPolynomial.map f (quarticPoly K) = quarticPoly L := by
  simp [quarticPoly, map_ofNat]

/-- The seventh-power Frobenius polar of the quartic. -/
noncomputable def polarPoly (K : Type*) [Field K] : MvPolynomial (Fin 4) K :=
  ∑ i : Fin 4, X i ^ 7 * pderiv i (quarticPoly K)

theorem polar_homogeneous {K : Type*} [Field K] :
    (polarPoly K).IsHomogeneous 10 := by
  unfold polarPoly
  apply IsHomogeneous.sum
  intro i _
  exact ((isHomogeneous_X K i).pow 7).mul (quartic_homogeneous.pderiv)

theorem polar_values {K : Type*} [Field K] (w x y z : K) :
    eval ![w,x,y,z] (polarPoly K) =
      w^7*(x^3+3*w^2*z-z^3-4*w*x*y) + x^7*(3*w*x^2-2*y*(w^2-z^2)) +
      y^7*(-3*z*y^2-2*x*(w^2-z^2)) + z^7*(-y^3+w^3-3*w*z^2+4*z*x*y) := by
  obtain ⟨_, hw, hx, hy, hz⟩ := quartic_values w x y z
  rw [polarPoly, Fin.sum_univ_four]
  simp only [map_add, map_mul, map_pow, eval_X, hw, hx, hy, hz]
  rfl

end BN

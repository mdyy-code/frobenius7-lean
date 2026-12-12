module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A smooth quartic over the field with seven elements

Standalone edition. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The main result and its axiom audit are at the end of this file.
-/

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

/-!
The affine cone of the twisted cubic. We work over any algebraically closed
field, so the irreducibility statement is geometric. Polynomial maps are
generated by the coordinate projections, constants, addition and multiplication.
-/

namespace BN
variable {K : Type*} [Field K]

def cubic (w x y z : K) : Prop := w*y=x^2 ∧ w*z=x*y ∧ x*z=y^2

inductive Poly4 (K : Type*) [Field K] : (K → K → K → K → K) → Prop
 | const (a : K) : Poly4 K (fun _ _ _ _ => a)
 | W : Poly4 K (fun w _ _ _ => w)
 | X : Poly4 K (fun _ x _ _ => x)
 | Y : Poly4 K (fun _ _ y _ => y)
 | Z : Poly4 K (fun _ _ _ z => z)
 | add {f g} : Poly4 K f → Poly4 K g → Poly4 K (fun w x y z => f w x y z + g w x y z)
 | mul {f g} : Poly4 K f → Poly4 K g → Poly4 K (fun w x y z => f w x y z * g w x y z)

def Vanishes (D : K → K → K → K → Prop) (f : K → K → K → K → K) :=
  ∀ w x y z, D w x y z → f w x y z = 0

/-- The polynomial product criterion for irreducibility. Nonemptiness is
supplied separately by the parametrization. -/
def Irred (D : K → K → K → K → Prop) :=
  ∀ f g, Poly4 K f → Poly4 K g →
    Vanishes D (fun w x y z => f w x y z * g w x y z) → Vanishes D f ∨ Vanishes D g

theorem cubic_point (s t : K) : cubic (s^3) (s^2*t) (s*t^2) (t^3) := by
  unfold cubic
  constructor
  · ring
  constructor <;> ring

theorem cubic_param [IsAlgClosed K] (w x y z : K) :
    cubic w x y z ↔ ∃ s t : K, w=s^3 ∧ x=s^2*t ∧ y=s*t^2 ∧ z=t^3 := by
  constructor
  · rintro ⟨hy, hz, hxy⟩
    by_cases hw : w = 0
    · subst w
      have hx : x = 0 := by simpa using hy.symm
      subst x
      have h : y = 0 := by simpa using hxy.symm
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 3) (by decide)
      exact ⟨0, t, by simp [h, ht]⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 3) (by decide)
    subst w
    have hsn : s ≠ 0 := fun he => hw (by simp [he])
    let t := x / s^2
    have hx : x = s^2*t := by unfold t; field_simp
    have hyt : y = s*t^2 := by
      apply mul_left_cancel₀ hw
      rw [hy, hx]
      ring
    refine ⟨s, t, rfl, hx, hyt, ?_⟩
    apply mul_left_cancel₀ hw
    rw [hz, hx, hyt]
    ring
  · rintro ⟨s, t, rfl, rfl, rfl, rfl⟩
    exact cubic_point s t

open MvPolynomial in
/-- Pull back a polynomial function on the cone to a genuine polynomial
on the parameter plane. The variables indexed by false and true are s,t. -/
theorem Poly4.pullback {f : K → K → K → K → K} (hf : Poly4 K f) :
    ∃ p : MvPolynomial Bool K, ∀ v : Bool → K, eval v p =
      f (v false ^ 3) (v false ^ 2 * v true) (v false * v true ^ 2) (v true ^ 3) := by
  induction hf with
  | const a => exact ⟨C a, by simp⟩
  | W => exact ⟨MvPolynomial.X false ^ 3, by simp⟩
  | X => exact ⟨MvPolynomial.X false ^ 2 * MvPolynomial.X true, by simp⟩
  | Y => exact ⟨MvPolynomial.X false * MvPolynomial.X true ^ 2, by simp⟩
  | Z => exact ⟨MvPolynomial.X true ^ 3, by simp⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    exact ⟨p + q, fun v => by rw [map_add, hp, hq]⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    exact ⟨p * q, fun v => by rw [map_mul, hp, hq]⟩

open MvPolynomial in
theorem cubic_irred [Infinite K] [IsAlgClosed K] : Irred (K := K) cubic := by
  intro f g hf hg hfg
  obtain ⟨p, hp⟩ := hf.pullback
  obtain ⟨q, hq⟩ := hg.pullback
  have h : p*q = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul, hp, hq, map_zero]
    exact hfg _ _ _ _ (cubic_point (v false) (v true))
  rcases mul_eq_zero.mp h with h | h
  · left
    intro w x y z hc
    obtain ⟨s, t, rfl, rfl, rfl, rfl⟩ := (cubic_param w x y z).mp hc
    have e := hp (fun b => if b then t else s)
    rw [h, map_zero] at e
    exact e.symm
  · right
    intro w x y z hc
    obtain ⟨s, t, rfl, rfl, rfl, rfl⟩ := (cubic_param w x y z).mp hc
    have e := hq (fun b => if b then t else s)
    rw [h, map_zero] at e
    exact e.symm

end BN

/-!
Homogeneous-coordinate verification that the parametrization descends to
the projective line and admits regular inverses on the two standard charts.
-/

namespace BN

variable {K : Type*} [Field K]

theorem param_nonzero (s t : K) (h : s ≠ 0 ∨ t ≠ 0) :
    s^3 ≠ 0 ∨ s^2*t ≠ 0 ∨ s*t^2 ≠ 0 ∨ t^3 ≠ 0 := by
  rcases h with hs | ht
  · exact Or.inl (pow_ne_zero _ hs)
  · exact Or.inr (Or.inr (Or.inr (pow_ne_zero _ ht)))

theorem param_injective (s t u v : K) (h : s ≠ 0 ∨ t ≠ 0) (h' : u ≠ 0 ∨ v ≠ 0) :
    (∃ a : K, a ≠ 0 ∧ s^3 = a*u^3 ∧ s^2*t = a*(u^2*v) ∧
      s*t^2 = a*(u*v^2) ∧ t^3 = a*v^3) ↔ s*v = t*u := by
  constructor
  · rintro ⟨a, _, e₀, e₁, e₂, e₃⟩
    rcases h with hs | ht
    · apply mul_left_cancel₀ (pow_ne_zero 2 hs)
      linear_combination v*e₀ - u*e₁
    · apply mul_left_cancel₀ (pow_ne_zero 2 ht)
      linear_combination v*e₂ - u*e₃
  · intro e
    have proportional : ∃ b : K, b ≠ 0 ∧ s = b*u ∧ t = b*v := by
      rcases h' with hu | hv
      · have hs : s ≠ 0 := by
          intro hs
          have ht : t = 0 := by
            apply mul_right_cancel₀ hu
            rw [← e, hs, zero_mul, zero_mul]
          exact h.elim (· hs) (· ht)
        refine ⟨s/u, div_ne_zero hs hu, (div_mul_cancel₀ s hu).symm, ?_⟩
        rw [div_mul_eq_mul_div, e, mul_div_cancel_right₀ _ hu]
      · have ht : t ≠ 0 := by
          intro ht
          have hs : s = 0 := by
            apply mul_right_cancel₀ hv
            rw [e, ht, zero_mul, zero_mul]
          exact h.elim (· hs) (· ht)
        refine ⟨t/v, div_ne_zero ht hv, ?_, (div_mul_cancel₀ t hv).symm⟩
        rw [div_mul_eq_mul_div, ← e, mul_div_cancel_right₀ _ hv]
    obtain ⟨b, hb, rfl, rfl⟩ := proportional
    refine ⟨b^3, pow_ne_zero _ hb, ?_, ?_, ?_, ?_⟩ <;> ring

theorem chart_w (w x y z : K) (hw : w ≠ 0) :
    cubic w x y z ↔ x = w*(x/w) ∧ y = w*(x/w)^2 ∧ z = w*(x/w)^3 := by
  have hx : x = w*(x/w) := by field_simp
  constructor
  · rintro ⟨hy, hz, _⟩
    have hy' : y = w*(x/w)^2 := by
      apply mul_left_cancel₀ hw
      rw [hy]
      field_simp
    refine ⟨hx, hy', ?_⟩
    apply mul_left_cancel₀ hw
    rw [hz, hy']
    field_simp
  · rintro ⟨_, rfl, rfl⟩
    unfold cubic
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

theorem chart_z (w x y z : K) (hz : z ≠ 0) :
    cubic w x y z ↔ y = z*(y/z) ∧ x = z*(y/z)^2 ∧ w = z*(y/z)^3 := by
  rw [← chart_w z y x w hz]
  unfold cubic
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;>
    exact ⟨by rw [mul_comm, h₃], by rw [mul_comm, h₂, mul_comm], by rw [mul_comm, h₁]⟩

theorem chart_cover (w x y z : K) (hc : cubic w x y z)
    (h : w ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : w ≠ 0 ∨ z ≠ 0 := by
  by_cases hw : w = 0
  · subst w
    have hx : x = 0 := by simpa using hc.1.symm
    subst x
    have hy : y = 0 := by simpa using hc.2.2.symm
    exact Or.inr (by simpa [hy] using h)
  · exact Or.inl hw

theorem inverse_w (s t : K) (hs : s ≠ 0) : s^2*t/s^3 = t/s := by field_simp
theorem inverse_z (s t : K) (ht : t ≠ 0) : s*t^2/t^3 = s/t := by field_simp

end BN

/-!
# Hyperplane sections and Frobenius orders of the twisted cubic

The parametrization is [s:t] ↦ [s³:s²t:st²:t³]. We count a hyperplane
section on the chart s = 1, then add all multiplicity at [0:1] using
the other chart. The Frobenius test uses the actual Hasse derivatives
of the four coordinate polynomials on the first chart.
-/

noncomputable section
namespace BN
open Polynomial
variable {K : Type*} [Field K]

/-- A hyperplane cuts out this polynomial on the chart s = 1. -/
def sectionPoly (a b c d : K) : K[X] :=
  C a * X ^ 0 + C b * X ^ 1 + C c * X ^ 2 + C d * X ^ 3

def NonPlanarCubic (K : Type*) [Field K] : Prop :=
  ∀ a b c d : K, (∀ s t : K, a*s^3 + b*(s^2*t) + c*(s*t^2) + d*t^3 = 0) →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

def CubicDegree (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ a b c d : K, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) →
    (sectionPoly a b c d).roots.card + rootMultiplicity 0 (sectionPoly d c b a) = n

theorem section_eval (a b c d t : K) :
    (sectionPoly a b c d).eval t = a + b*t + c*t^2 + d*t^3 := by
  simp [sectionPoly]

theorem other_chart_eval (a b c d s : K) :
    (sectionPoly d c b a).eval s = a*s^3 + b*s^2 + c*s + d := by
  rw [section_eval]
  ring

theorem section_zero (a b c d : K) (h : sectionPoly a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hc (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) h
  exact ⟨by simpa [sectionPoly, coeff_C_mul_X_pow, coeff_C_mul_X] using hc 0,
    by simpa [sectionPoly, coeff_C_mul_X_pow, coeff_C_mul_X] using hc 1,
    by simpa [sectionPoly, coeff_C_mul_X_pow, coeff_C_mul_X] using hc 2,
    by simpa [sectionPoly, coeff_C_mul_X_pow, coeff_C_mul_X] using hc 3⟩

theorem cubic_nonplanar [Infinite K] : NonPlanarCubic K := by
  intro a b c d h
  apply section_zero
  apply Polynomial.funext
  intro t
  simpa [section_eval] using h 1 t

private theorem section_degree_le (a b c d : K) :
    (sectionPoly a b c d).natDegree ≤ 3 := by
  unfold sectionPoly
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ _))
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_X_pow_le _ _).trans (by decide)))
  refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_X_pow_le _ _).trans (by decide))
    ((natDegree_C_mul_X_pow_le _ _).trans (by decide)))

private theorem section_reverse (a b c d : K) :
    reflect 3 (sectionPoly a b c d) = sectionPoly d c b a := by
  simp only [sectionPoly, reflect_add, reflect_C_mul_X_pow]
  change C a * X^3 + C b * X^2 + C c * X^1 + C d * X^0 = _
  ring

/-- At infinity the vanishing order recovers the missing degree. -/
theorem projective_root_count [IsAlgClosed K] (p : K[X]) (n : ℕ)
    (hp : p ≠ 0) (hn : p.natDegree ≤ n) :
    p.roots.card + rootMultiplicity 0 (reflect n p) = n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, rootMultiplicity_eq_natTrailingDegree']
  have h : (reflect n p).natTrailingDegree = n - p.natDegree := by
    apply le_antisymm
    · apply natTrailingDegree_le_of_ne_zero
      rw [coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hp
    · refine le_natTrailingDegree (mt reflect_eq_zero_iff.mp hp) ?_
      intro i hi
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  omega

theorem cubic_degree [IsAlgClosed K] : CubicDegree K 3 := by
  intro a b c d h
  rw [← section_reverse a b c d]
  exact projective_root_count _ _ (mt (section_zero a b c d) h) (section_degree_le a b c d)

/-- Rows are the parametrization, its first two Hasse derivatives, and the
    coordinatewise q-th powers. Moving the last row first changes the sign. -/
def frobJet (t : K) (q : ℕ) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![fun j : Fin 4 => t^j.val,
    fun j : Fin 4 => (hasseDeriv 1 (X^j.val : K[X])).eval t,
    fun j : Fin 4 => (hasseDeriv 2 (X^j.val : K[X])).eval t,
    fun j : Fin 4 => (t^j.val)^q]

def CubicFrobeniusClassical (K : Type*) [Field K] (q : ℕ) : Prop :=
  ∃ t : K, (frobJet t q).det ≠ 0

theorem hasse_power_eval (t : K) (i k : ℕ) :
    (hasseDeriv k (X^i : K[X])).eval t = (i.choose k : K) * t^(i-k) := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial, eval_monomial, mul_one]

theorem frobJet_det (t : K) (q : ℕ) :
    (frobJet t q).det = (t^q - t)^3 := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Matrix.det_fin_three,
    Matrix.submatrix_apply, frobJet, Matrix.of_apply, Fin.zero_succAbove, Fin.succ_succAbove_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ, hasse_power_eval]
  norm_num [Nat.choose, ← pow_mul, Nat.mul_comm]
  rw [show (3 : Fin 4).succAbove (1 : Fin 3) = 1 by decide,
    show (3 : Fin 4).succAbove (2 : Fin 3) = 2 by decide]
  simp
  ring

theorem cubic_frobenius_classical [Infinite K] : CubicFrobeniusClassical K 7 := by
  have h : ∃ t : K, t^7 - t ≠ 0 := by
    by_contra! h
    apply X_pow_sub_X_ne_zero (R := K) (n := 7) (by decide)
    apply Polynomial.funext
    intro t
    simpa using h t
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by rw [frobJet_det]; exact pow_ne_zero _ ht⟩

end BN
end

/-!
# Geometric irreducibility of the quartic

If F = AB then the factors cannot vanish together away from the origin
by the Jacobian criterion. On W = Z = 0 we have AB = 0, so A+B does
not vanish on the punctured affine plane. Hence A+B is nonzero at the
origin too. A factor with nonzero constant term must be a unit, by
restriction to rays. No prior homogeneity assumption on A or B is used.
-/
noncomputable section
namespace BN
open MvPolynomial
variable {K : Type*} [Field K]

private def along (p : MvPolynomial (Fin 4) K) (u v : Fin 4 → K) : Polynomial K :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (u i) +
    Polynomial.X * Polynomial.C (v i)) p

private theorem along_eval (p : MvPolynomial (Fin 4) K) (u v : Fin 4 → K) (t : K) :
    (along p u v).eval t = eval (u + t • v) p := by
  have he : (Polynomial.evalRingHom t).comp
      (eval₂Hom Polynomial.C (fun i => Polynomial.C (u i) +
        Polynomial.X * Polynomial.C (v i))) = eval (u + t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp; exact mul_comm _ _
  exact DFunLike.congr_fun he p

variable [IsAlgClosed K]

private theorem constant_of_no_roots (p : Polynomial K)
    (h : ∀ t : K, p.eval t ≠ 0) (u v : K) : p.eval u = p.eval v := by
  have hd : p.degree = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hne
    exact h x hx
  rw [Polynomial.eq_C_of_degree_le_zero hd.le]
  simp

private theorem punctured_plane (p : MvPolynomial (Fin 4) K)
    (hp : ∀ x y : K, x ≠ 0 ∨ y ≠ 0 → eval ![0,x,y,0] p ≠ 0) :
    eval (0 : Fin 4 → K) p ≠ 0 := by
  let g (x : K) := along p ![0,x,0,0] ![0,0,1,0]
  let f (y : K) := along p ![0,0,y,0] ![0,1,0,0]
  have hg (x y : K) : (g x).eval y = eval ![0,x,y,0] p := by
    unfold g
    rw [along_eval]
    congr 2
    funext i; fin_cases i <;> simp
  have hf (x y : K) : (f y).eval x = eval ![0,x,y,0] p := by
    unfold f
    rw [along_eval]
    congr 2
    funext i; fin_cases i <;> simp
  have h : Polynomial.X * f 0 = Polynomial.X * f 1 := by
    apply Polynomial.funext
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hg' (y : K) : (g x).eval y ≠ 0 := by
        rw [hg]
        exact hp x y (.inl hx)
      rw [Polynomial.eval_mul, Polynomial.eval_mul, hf, hf, ← hg, ← hg,
          constant_of_no_roots (g x) hg' 0 1]
  have hf' : f 0 = f 1 := mul_left_cancel₀ Polynomial.X_ne_zero h
  have h0 : (0 : Fin 4 → K) = ![0,0,0,0] := by funext i; fin_cases i <;> rfl
  rw [h0, ← hf, hf', hf]
  exact hp _ _ (.inr one_ne_zero)

private theorem unit_of_factor (a b : MvPolynomial (Fin 4) K)
    (hab : quarticPoly K = a*b) (h : eval (0 : Fin 4 → K) a ≠ 0) : IsUnit a := by
  let c := eval (0 : Fin 4 → K) a
  have hvan : quarticPoly K * (a - C c) = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [map_mul, map_sub, eval_C, map_zero]
    by_cases hu : eval u (quarticPoly K) = 0
    · rw [hu, zero_mul]
    · have hz (t : K) : (along a 0 u).eval t ≠ 0 := by
        rw [along_eval, zero_add]
        by_cases ht : t = 0
        · simpa only [ht, zero_smul] using h
        have hn : eval (t • u) (quarticPoly K) ≠ 0 := by
          rw [quartic_homogeneous.eval_smul]
          exact mul_ne_zero (pow_ne_zero _ ht) hu
        rw [hab, map_mul] at hn
        exact left_ne_zero_of_mul hn
      have he := constant_of_no_roots (along a 0 u) hz 1 0
      have he' : eval u a = c := by simpa only [along_eval, one_smul, zero_add, zero_smul] using he
      rw [he', sub_self, mul_zero]
  have ha : a = C c := sub_eq_zero.mp ((mul_eq_zero.mp hvan).resolve_left quartic_ne_zero)
  rw [ha]
  exact (isUnit_iff_ne_zero.mpr h).map C

theorem quartic_irreducible [CharP K 7] : Irreducible (quarticPoly K) := by
  constructor
  · intro h
    have hu := (h.map (eval (0 : Fin 4 → K))).ne_zero
    simp [quarticPoly] at hu
  · intro a b hab
    have h : eval (0 : Fin 4 → K) (a+b) ≠ 0 := by
      apply punctured_plane
      intro x y hxy h0
      let u : Fin 4 → K := ![0,x,y,0]
      have hz : eval u (quarticPoly K) = 0 := by simp [u, quarticPoly]
      have hm : eval u a * eval u b = 0 := by rw [← map_mul, ← hab, hz]
      change eval u (a+b) = 0 at h0
      rw [map_add] at h0
      have hab0 : eval u a = 0 ∧ eval u b = 0 := by
        rcases mul_eq_zero.mp hm with ha | hb
        · exact ⟨ha, by simpa [ha] using h0⟩
        · exact ⟨by simpa [hb] using h0, hb⟩
      have hj (i : Fin 4) : eval u (pderiv i (quarticPoly K)) = 0 := by
        rw [hab, pderiv_mul]
        simp [hab0.1, hab0.2]
      have he := quartic_jacobian u hz hj
      rcases hxy with hx | hy
      · exact hx (congrFun he 1)
      · exact hy (congrFun he 2)
    rw [map_add] at h
    by_cases ha : eval (0 : Fin 4 → K) a = 0
    · right
      apply unit_of_factor b a (hab.trans (mul_comm a b))
      rwa [ha, zero_add] at h
    · exact .inl (unit_of_factor a b hab ha)

end BN
end

/-!
# A component certificate for the Frobenius polar of a quartic

All sets here are sets on affine cones. Maximality is tested against *all*
irreducible subsets, even those which need not be closed or conical.
-/
namespace BN
variable {K : Type*} [Field K]

def F (w x y z : K) : K := w*x^3-z*y^3+(w^2-z^2)*(w*z-2*x*y)

def H (w x y z : K) : K :=
  w^7*(x^3+3*w^2*z-z^3-4*w*x*y) + x^7*(3*w*x^2-2*y*(w^2-z^2)) +
  y^7*(-3*z*y^2-2*x*(w^2-z^2)) + z^7*(-y^3+w^3-3*w*z^2+4*z*x*y)

def locus (w x y z : K) : Prop := F w x y z = 0 ∧ H w x y z = 0

theorem lies (s t : K) : locus (s^3) (s^2*t) (s*t^2) (t^3) := by
  constructor
  · unfold F; ring
  · unfold H; ring

theorem scale_locus {w x y z : K} (h : locus w x y z) (r : K) :
    locus (r*w) (r*x) (r*y) (r*z) := by
  constructor
  · calc
      _ = r^4 * F w x y z := by unfold F; ring
      _ = 0 := by rw [h.1, mul_zero]
  · calc
      _ = r^10 * H w x y z := by unfold H; ring
      _ = 0 := by rw [h.2, mul_zero]

/- Write f(w,x,y,z)-f(w,x,u,v)=a*(y-u)+b*(z-v); similarly for H.
For seventh powers, the divided difference is (y-u)^6 in characteristic 7. -/
def aF (w x y z u _v : K) : K :=
  -z*(y^2+y*u+u^2)-2*x*(w^2-z^2)
def bF (w x _y z u v : K) : K :=
  -u^3+w^3-w*(z^2+z*v+v^2)+2*x*u*(z+v)
def aH (w x y z u _v : K) : K :=
  w^7*(-4*w*x)+x^7*(-2*(w^2-z^2))+
  (y-u)^6*(-3*z*y^2-2*x*(w^2-z^2))+u^7*(-3*z*(y+u))+
  z^7*(-(y^2+y*u+u^2)+4*z*x)
def bH (w x _y z u v : K) : K :=
  w^7*(3*w^2-(z^2+z*v+v^2))+x^7*(2*u*(z+v))+
  u^7*(-3*u^2+2*x*(z+v))+
  (z-v)^6*(-u^3+w^3-3*w*z^2+4*z*x*u)+v^7*(-3*w*(z+v)+4*x*u)

theorem diff_F (w x y z u v : K) :
    F w x y z - F w x u v =
    aF w x y z u v * (y-u) + bF w x y z u v * (z-v) := by
  unfold F aF bF
  ring

variable [CharP K 7]

lemma seventh (x y : K) : (x-y)^6 * (x-y) = x^7-y^7 := by
  rw [← pow_succ]
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact sub_pow_char x y

set_option maxHeartbeats 1200000 in
theorem diff_H (w x y z u v : K) :
    H w x y z - H w x u v =
    aH w x y z u v * (y-u) + bH w x y z u v * (z-v) := by
  unfold H aH bH
  linear_combination
    -(-3*z*y^2-2*x*(w^2-z^2)) * seventh y u -
    (-u^3+w^3-3*w*z^2+4*z*x*u) * seventh z v

/- At a point on the cubic, this is the two-column Jacobian minor. -/
def minor (w x y z u v : K) :=
  aF w x y z u v * bH w x y z u v - bF w x y z u v * aH w x y z u v

def delta (w x y z : K) :=
  minor (w^3) (w^2*x) (w^2*y) (w^2*z) (w*x^2) (x^3)

omit [CharP K 7] in
lemma minor_on_curve (t : K) :
    delta 1 t (t^2) (t^3) =
      -2*t + 5*t^7 - 7*t^13 + 2*t^25 + 2*t^31 := by
  unfold delta minor aF aH bF bH
  simp only [one_pow, one_mul, sub_self, zero_pow (by decide : (6:ℕ) ≠ 0)]
  ring


lemma seven : (7:K) = 0 := by
  simpa using (CharP.cast_eq_zero K 7)
lemma two : (2:K) ≠ 0 := by
  simpa using ((CharP.cast_eq_zero_iff K 7 2).not.mpr (by decide))

theorem minor_witness [IsAlgClosed K] :
    ∃ t : K, delta 1 t (t^2) (t^3) ≠ 0 := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (2:K) (by decide : 0 < 3)
  have hne : t ≠ 0 := by
    intro h
    apply (two (K := K))
    rw [← ht, h]; norm_num
  refine ⟨t, ?_⟩
  have e : delta 1 t (t^2) (t^3) = 2*t := by
    rw [minor_on_curve, show t^7 = (t^3)^2*t by ring,
      show t^13 = (t^3)^4*t by ring, show t^25 = (t^3)^8*t by ring,
      show t^31 = (t^3)^10*t by ring, ht]
    linear_combination 352*t * seven (K := K)
  rw [e]
  exact mul_ne_zero two hne

theorem surface_witness [IsAlgClosed K] :
    ∃ x : K, F 1 x 0 3 = 0 ∧ H 1 x 0 3 ≠ 0 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (3:K) (by decide : 0 < 3)
  refine ⟨x, ?_, ?_⟩
  · unfold F
    rw [hx]
    linear_combination -3 * seven (K := K)
  · have e : H 1 x 0 3 = 2 := by
      calc
        _ = x^3 + 3*(x^3)^3 - 56880 := by unfold H; ring
        _ = 2 := by rw [hx]; linear_combination -8114 * seven (K := K)
    rw [e]
    exact two

omit [CharP K 7] in
theorem Poly4.neg {f : K → K → K → K → K} (h : Poly4 K f) :
    Poly4 K (fun w x y z => -f w x y z) := by
  simpa only [neg_one_mul] using (Poly4.mul (Poly4.const (-1 : K)) h)

omit [CharP K 7] in
theorem Poly4.sub {f g : K → K → K → K → K} (h : Poly4 K f) (i : Poly4 K g) :
    Poly4 K (fun w x y z => f w x y z - g w x y z) := by
  simpa only [sub_eq_add_neg] using h.add i.neg

omit [CharP K 7] in
theorem Poly4.pow {f : K → K → K → K → K} {n : ℕ} (h : Poly4 K f) :
    Poly4 K (fun w x y z => (f w x y z)^n) := by
  induction n with
  | zero => simpa using Poly4.const (1:K)
  | succ n ih => simpa only [pow_succ] using ih.mul h

local macro "poly4" : tactic =>
  `(tactic| repeat' first | exact Poly4.W | exact Poly4.X | exact Poly4.Y | exact Poly4.Z | apply Poly4.const | apply Poly4.add | apply Poly4.mul | apply Poly4.sub | apply Poly4.neg | apply Poly4.pow)

set_option maxHeartbeats 2000000 in
omit [CharP K 7] in
theorem poly_delta : Poly4 K delta := by
  unfold delta minor aF aH bF bH
  poly4


/-- Elimination on the open set where the two equations have an invertible
divided-difference matrix. -/
theorem solve_pair {w x y z u v : K} (h : locus w x y z) (k : locus w x u v)
    (hm : minor w x y z u v ≠ 0) : y = u ∧ z = v := by
  have h₁ := (diff_F w x y z u v).symm
  have h₂ := (diff_H w x y z u v).symm
  rw [h.1, k.1, sub_zero] at h₁
  rw [h.2, k.2, sub_zero] at h₂
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show minor w x y z u v * (y-u) = 0 from ?_)).resolve_left hm
    unfold minor
    linear_combination bH w x y z u v * h₁ - bF w x y z u v * h₂
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show minor w x y z u v * (z-v) = 0 from ?_)).resolve_left hm
    unfold minor
    linear_combination aF w x y z u v * h₂ - aH w x y z u v * h₁

theorem open_eq {w x y z : K} (h : locus w x y z) (hδ : w * delta w x y z ≠ 0) :
    cubic w x y z := by
  have hw : w ≠ 0 := left_ne_zero_of_mul hδ
  have hscaled := scale_locus h (w^2)
  rw [← pow_succ] at hscaled
  obtain ⟨u,v⟩ := solve_pair hscaled (lies w x) (right_ne_zero_of_mul hδ)
  have e : w*y=x^2 := by
    apply mul_left_cancel₀ hw
    linear_combination u
  have f : w*z=x*y := by
    apply mul_left_cancel₀ hw
    linear_combination v - x * e
  refine ⟨e, f, ?_⟩
  apply mul_left_cancel₀ hw
  linear_combination x * f - y * e

/-- The maximal irreducible subset definition of component on the affine cone.
The explicit cubic equations give closedness, and the parametrization supplies
nonzero points. -/
def Component (C V : K → K → K → K → Prop) : Prop :=
  (∃ w x y z, C w x y z ∧ (w ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)) ∧
  Irred C ∧ (∀ w x y z, C w x y z → V w x y z) ∧
  ∀ D, Irred D → (∀ w x y z, C w x y z → D w x y z) →
    (∀ w x y z, D w x y z → V w x y z) → ∀ w x y z, D w x y z → C w x y z

theorem component [IsAlgClosed K] [Infinite K] :
    Component (K := K) cubic locus := by
  refine ⟨⟨1,0,0,0, by unfold cubic; simp, Or.inl one_ne_zero⟩,
    cubic_irred, ?_, ?_⟩
  · intro w x y z h
    obtain ⟨s,t,rfl,rfl,rfl,rfl⟩ := (cubic_param w x y z).mp h
    exact lies s t
  intro D hD hc hv
  have push (g : K → K → K → K → K) (hg : Poly4 K g) (hg' : Vanishes cubic g) :
      Vanishes D g := by
    have hzero : Vanishes D (fun w x y z => (w * delta w x y z) * g w x y z) := by
      intro w x y z hd
      by_cases he : w * delta w x y z = 0
      · exact mul_eq_zero_of_left he _
      exact mul_eq_zero_of_right _ (hg' w x y z (open_eq (hv w x y z hd) he))
    refine (hD _ _ (Poly4.W.mul poly_delta) hg hzero).resolve_left ?_
    obtain ⟨t, ht⟩ := minor_witness (K := K)
    intro h
    have hp : cubic 1 t (t^2) (t^3) := by simpa using cubic_point (1:K) t
    exact ht (by simpa using h 1 t (t^2) (t^3) (hc _ _ _ _ hp))
  intro w x y z hd
  exact ⟨sub_eq_zero.mp (push (fun a b c _ => a*c-b^2) (by poly4)
      (fun _ _ _ _ h => sub_eq_zero.mpr h.1) w x y z hd),
    sub_eq_zero.mp (push (fun a b c d => a*d-b*c) (by poly4)
      (fun _ _ _ _ h => sub_eq_zero.mpr h.2.1) w x y z hd),
    sub_eq_zero.mp (push (fun _ b c d => b*d-c^2) (by poly4)
      (fun _ _ _ _ h => sub_eq_zero.mpr h.2.2) w x y z hd)⟩
end BN

/-!
# The smooth quartic counterexample, in projective coordinates

The final statement refutes a necessary special case of Berardini--Nardi,
Conjecture 1 (arXiv:2111.09578v2, p. 12). The base field is F₇. Geometric
properties are checked on affine cones over the actual algebraic closure.
Smoothness is stated by the projective Jacobian test. No use of the general
scheme-theoretic implication "smooth implies normal" is needed in this
coordinate formulation.
-/

noncomputable section
namespace BN
open MvPolynomial
variable {K : Type*} [Field K]

def polar (q : ℕ) (f : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  ∑ i : Fin 4, X i ^ q * pderiv i f

def polarIntersection (q : ℕ) (f : MvPolynomial (Fin 4) K) (w x y z : K) : Prop :=
  eval ![w,x,y,z] f = 0 ∧ eval ![w,x,y,z] (polar q f) = 0

def ProjectiveJacobian (f : MvPolynomial (Fin 4) K) : Prop :=
  ∀ u : Fin 4 → K, eval u f = 0 → (∀ i : Fin 4, eval u (pderiv i f) = 0) → u = 0

theorem intersection_eq :
    polarIntersection 7 (quarticPoly K) = locus := by
  funext w x y z
  unfold polarIntersection
  change (eval ![w,x,y,z] (quarticPoly K) = 0 ∧
    eval ![w,x,y,z] (polarPoly K) = 0) = _
  rw [(quartic_values w x y z).1, polar_values]
  rfl

theorem quartic_not_dvd_polar [CharP K 7] [IsAlgClosed K] :
    ¬ quarticPoly K ∣ polar 7 (quarticPoly K) := by
  obtain ⟨x, hx, hne⟩ := surface_witness (K := K)
  rintro ⟨r, hr⟩
  apply hne
  have he : eval ![1,x,0,3] (quarticPoly K) = 0 :=
    (quartic_values _ _ _ _).1.trans hx
  have hh : polarPoly K = quarticPoly K * r := hr
  calc
    _ = eval ![1,x,0,3] (polarPoly K) := (polar_values _ _ _ _).symm
    _ = 0 := by rw [hh, map_mul, he, zero_mul]

/-- All geometric conditions in the special case of the twisted cubic and
a smooth quartic. The condition f ∤ polar expresses Frobenius classicality
for an irreducible hypersurface. -/
structure QuarticCase (f : MvPolynomial (Fin 4) K) (n : ℕ) : Prop where
  homogeneous : f.IsHomogeneous 4
  degree : f.totalDegree = 4
  integral : Irreducible f
  smooth : ProjectiveJacobian f
  classicalSurface : ¬ f ∣ polar 7 f
  isComponent : Component cubic (polarIntersection 7 f)
  parametrized : ∀ w x y z : K, cubic w x y z ↔
    ∃ s t : K, w=s^3 ∧ x=s^2*t ∧ y=s*t^2 ∧ z=t^3
  cover : ∀ w x y z : K, cubic w x y z →
    (w ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → w ≠ 0 ∨ z ≠ 0
  chartW : ∀ w x y z : K, w ≠ 0 →
    (cubic w x y z ↔ x = w*(x/w) ∧ y = w*(x/w)^2 ∧ z = w*(x/w)^3)
  chartZ : ∀ w x y z : K, z ≠ 0 →
    (cubic w x y z ↔ y = z*(y/z) ∧ x = z*(y/z)^2 ∧ w = z*(y/z)^3)
  nonplanar : NonPlanarCubic K
  sectionDegree : CubicDegree K n
  classicalCurve : CubicFrobeniusClassical K 7

theorem geometric_example [IsAlgClosed K] [CharP K 7] :
    QuarticCase (quarticPoly K) 3 where
  homogeneous := quartic_homogeneous
  degree := quartic_degree
  integral := quartic_irreducible
  smooth := quartic_jacobian
  classicalSurface := quartic_not_dvd_polar
  isComponent := by rw [intersection_eq]; exact component
  parametrized := cubic_param
  cover := chart_cover
  chartW := chart_w
  chartZ := chart_z
  nonplanar := cubic_nonplanar
  sectionDegree := cubic_degree
  classicalCurve := cubic_frobenius_classical

local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev Ground := ZMod 7
abbrev Geometric := AlgebraicClosure Ground

def extend (f : MvPolynomial (Fin 4) Ground) : MvPolynomial (Fin 4) Geometric :=
  MvPolynomial.map (algebraMap Ground Geometric) f

theorem example_over_F7 : QuarticCase (extend (quarticPoly Ground)) 3 := by
  unfold extend
  rw [quartic_map]
  exact geometric_example

/-- The prediction restricted to smooth quartics over F₇ and the standard
twisted cubic. A universal lower bound would imply this special case. -/
def DegreePrediction7 : Prop :=
  ∀ (f : MvPolynomial (Fin 4) Ground) (n : ℕ), QuarticCase (extend f) n → 7 < n

theorem counterexample : ¬ DegreePrediction7 := by
  intro h
  exact (by decide : ¬ (7 < (3 : ℕ))) (h (quarticPoly Ground) 3 example_over_F7)

end BN
#print axioms BN.counterexample
#print axioms BN.example_over_F7
#print axioms BN.param_injective
#print axioms BN.component
#print axioms BN.quartic_irreducible
#print axioms BN.quartic_jacobian
#print axioms BN.frobJet_det
#print axioms BN.cubic_degree
end

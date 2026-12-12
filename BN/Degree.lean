module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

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

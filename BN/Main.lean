module

public import BN.Component
public import BN.Param
public import BN.Degree
public import BN.Integral
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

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

module

public import BN.Cubic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.CharP.Basic

@[expose] public section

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

module

public import BN.Cubic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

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

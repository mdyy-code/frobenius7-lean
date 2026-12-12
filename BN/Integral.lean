module

public import BN.Quartic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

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

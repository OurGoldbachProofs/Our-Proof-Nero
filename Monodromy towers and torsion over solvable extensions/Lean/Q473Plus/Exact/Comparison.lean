import Q473Plus.Exact.Minimum
import Q473Plus.Exact.Expansion

namespace Q473Plus.Exact
open Matrix

variable {p : ℕ} [Fact p.Prime] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem valuationBound (x y : ℚ_[p]) (hx : x ≠ 0) (hy : y ≠ 0) (m : ℕ)
    (h : ‖x‖ ≤ (p : ℝ)^m * ‖y‖) :
    (y.valuation : ℚ) ≤ x.valuation + (m : ℚ) := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx,Padic.norm_eq_zpow_neg_valuation hy,
    ← zpow_natCast,← zpow_add₀ (by positivity : (p : ℝ) ≠ 0),
    zpow_le_zpow_iff_right₀ hp] at h
  exact_mod_cast (show y.valuation ≤ x.valuation + (m : ℤ) by omega)

theorem normBoundByMinimum {I : Type*} (f : I → ℚ_[p]) (d : ℚ)
    (best : realizesMinimum f d) (y : ℚ_[p]) (hy : y ≠ 0) (val : (y.valuation : ℚ) = d)
    (i : I) : ‖f i‖ ≤ ‖y‖ := by
  by_cases hi : f i = 0
  · rw [hi,norm_zero]; exact norm_nonneg _
  have le : y.valuation ≤ (f i).valuation := by exact_mod_cast val.trans_le (best.2 i hi)
  rw [Padic.norm_eq_zpow_neg_valuation hi,Padic.norm_eq_zpow_neg_valuation hy,
    zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt :
      (1:ℝ) < p)]
  exact neg_le_neg le

def minorMinimum (κ : Type*) [Fintype κ] [DecidableEq κ]
    (D : Matrix ι ι ℚ_[p]) (d : ℚ) : Prop :=
  realizesMinimum (fun q : (κ → ι) × (κ → ι) => (D.submatrix q.1 q.2).det) d

theorem oneSideComparison (A D B : Matrix ι ι ℚ_[p])
    (C : ℝ) (hC : 0 ≤ C) (left : ∀ i j, ‖A i j‖ ≤ C) (right : ∀ i j, ‖B i j‖ ≤ C)
    (m : ℕ) (hm : C ^ Fintype.card κ * C ^ Fintype.card κ ≤ (p : ℝ)^m)
    {d e : ℚ} (hd : minorMinimum κ D d) (he : minorMinimum κ (A*D*B) e) :
    d ≤ e + (m : ℚ) := by
  obtain ⟨q,hq,hv⟩ := hd.1
  obtain ⟨r,hr,hw⟩ := he.1
  let y := (D.submatrix q.1 q.2).det
  have bound : ∀ f g : κ → ι, Function.Injective f → Function.Injective g →
      ‖(D.submatrix f g).det‖ ≤ ‖y‖ :=
    fun f g _ _ => normBoundByMinimum _ d hd y hq hv (f,g)
  have h := minorBoundBoth A D B r.1 r.2 C ‖y‖ hC (norm_nonneg _) left right bound
  rw [← mul_assoc] at h
  have le := valuationBound _ y hr hq m (h.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
  exact hv.symm.trans_le (le.trans_eq (congrArg (fun u : ℚ => u + (m : ℚ)) hw))

theorem twoSideComparison (κ : Type*) [Fintype κ] [DecidableEq κ]
    (A B U V : Matrix ι ι ℚ_[p]) (ua : U*A = 1) (bv : B*V = 1)
    (C : ℝ) (hC : 0 ≤ C)
    (left : ∀ i j, ‖A i j‖ ≤ C) (right : ∀ i j, ‖B i j‖ ≤ C)
    (invLeft : ∀ i j, ‖U i j‖ ≤ C) (invRight : ∀ i j, ‖V i j‖ ≤ C) :
    ∃ m : ℕ, ∀ (D : Matrix ι ι ℚ_[p]) (d e : ℚ),
      minorMinimum κ D d → minorMinimum κ (A*D*B) e → |e-d| ≤ (m : ℚ) := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (C ^ Fintype.card κ * C ^ Fintype.card κ)
    (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1:ℝ) < p)
  refine ⟨m,?_⟩
  intro D d e hd he
  have fwd := oneSideComparison A D B C hC left right m hm.le hd he
  have eq : U * (A*D*B) * V = D := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ua, Matrix.one_mul,
      Matrix.mul_assoc, bv,Matrix.mul_one]
  have rev := oneSideComparison U (A*D*B) V C hC invLeft invRight m hm.le he
    (show minorMinimum κ (U*(A*D*B)*V) d by rw [eq]; exact hd)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Q473Plus.Exact

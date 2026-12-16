import Q473Plus.Exact.BlockAction
namespace Q473Plus.Exact
open Module Finset
variable {p : ℕ} [Fact p.Prime] {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [Module ℤ_[p] A]

noncomputable def atUnit (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module ℚ_[p] V] :
    Module.End ℚ_[p] (V × ℚ_[p]) →ₗ[ℚ_[p]] V where
  toFun f := (f (0,1)).1
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem raw_projection (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B x y = x*y-y*x)
    (a : ExpWord) (x y : A) (n : ℕ) (hn : 3 ≤ n) :
    projectedCoefficient B a x y n = (n : ℚ_[p])⁻¹ •
      atUnit p A (rawLog p a (bracketAction ℚ_[p] x) (bracketAction ℚ_[p] y) n) := by
  unfold projectedCoefficient rawLog
  rw [map_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [map_smul,map_list_sum,List.map_map]
  congr 2
  apply List.map_congr_left
  intro w _
  have ne : w.letters ≠ [] := by
    intro e
    have h := w.length
    rw [e,List.length_nil] at h
    omega
  simp only [Function.comp_apply,rawBlock,map_smul,bracketValue]
  congr 1
  exact (congrArg Prod.fst (word_action B br x y w.letters ne)).symm

def HomogeneousLog (p : ℕ) [Fact p.Prime] (a : ExpWord) (n : ℕ) : Prop :=
  ∃ u : LiePolynomial ℚ_[p] n, ∀ (V : Type) [Ring V] [Algebra ℚ_[p] V] (x y : V),
    rawLog p a x y n = u.eval x y

theorem log_projection (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B x y = x*y-y*x)
    (a : ExpWord) (x y : A) (n : ℕ) (hn : 3 ≤ n) (lie : HomogeneousLog p a n) :
    logCoefficient p (a.series p x y) n = projectedCoefficient B a x y n := by
  obtain ⟨u,h⟩ := lie
  rw [raw_projection B br a x y n hn,universal_log]
  change rawLog p a x y n = _
  rw [h,h]
  change u.eval x y = (n : ℚ_[p])⁻¹ • (u.eval (bracketAction ℚ_[p] x)
    (bracketAction ℚ_[p] y) ((0 : A),1)).1
  rw [u.projection,← Nat.cast_smul_eq_nsmul ℚ_[p] n,inv_smul_smul₀]
  exact_mod_cast (show n ≠ 0 by omega)
end Q473Plus.Exact

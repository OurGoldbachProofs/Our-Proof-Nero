import Q484.Rank.PowerParameter

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
noncomputable section

variable (A : AbelianVariety ℚ) (p : ℕ) [Fact p.Prime]
    {ρ : Type} [Fintype ρ] (D : A.parameters ρ)

def padicValues (x : A.pointsOver ℚ_[p]) : ρ → ℚ_[p] :=
  if h : x.toMul.left (⊥ : PrimeSpectrum ℚ_[p]) ∈ D.U
  then D.eval x.toMul h else 0

theorem padicValues_extend (x : A.points) :
    padicValues A p D (A.extend ℚ_[p] x) =
      A.parameterValues (L := ℚ_[p]) D x := by
  unfold padicValues AbelianVariety.parameterValues
  by_cases hx : pointSupport A.variety x.toMul ∈ D.U
  · rw [dite_eq_left (chart_extend_mem A ℚ_[p] D x hx), dite_eq_left hx]
    exact funext (chart_extend_eval A ℚ_[p] D x hx)
  · have he : (A.extend ℚ_[p] x).toMul.left (⊥ : PrimeSpectrum ℚ_[p]) ∉ D.U := by
      change x.toMul.left (fieldSpecMap ℚ ℚ_[p] (⊥ : PrimeSpectrum ℚ_[p])) ∉ D.U
      rw [show fieldSpecMap ℚ ℚ_[p] (⊥ : PrimeSpectrum ℚ_[p]) = (⊥ : PrimeSpectrum ℚ)
        from Subsingleton.elim _ _]
      exact hx
    rw [dite_eq_right he, dite_eq_right hx]

theorem padicValues_zero (hD : A.goodParameters D) :
    padicValues A p D 0 = 0 := by
  rw [← map_zero (A.extend ℚ_[p]), padicValues_extend]
  unfold AbelianVariety.parameterValues
  rw [dite_eq_left D.he]
  funext i
  exact (congrArg (algebraMap ℚ ℚ_[p]) (hD.1 i)).trans (map_zero _)

theorem support_of_padic_injective (V : AddSubgroup (A.pointsOver ℚ_[p]))
    (d : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p]) (hD : A.goodParameters D)
    (hi : ∀ x ∈ V, d (padicValues A p D x) = x)
    (x : A.points) (hx : A.extend ℚ_[p] x ∈ V) :
    pointSupport A.variety x.toMul ∈ D.U := by
  by_contra hn
  have hz : padicValues A p D (A.extend ℚ_[p] x) = 0 := by
    rw [padicValues_extend, AbelianVariety.parameterValues, dite_eq_right hn]
  have he : A.extend ℚ_[p] x = 0 := by
    rw [← hi _ hx, hz]
    exact (congrArg d (padicValues_zero A p D hD).symm).trans (hi 0 V.zero_mem)
  have hzero : x = 0 := A.extend_injective ℚ_[p] (he.trans (map_zero _).symm)
  exact hn (hzero.symm ▸ D.he)

end
end Q484.Rank

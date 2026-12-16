import Q484.Katz.Ordinary
import Q484.Katz.Spectrum

namespace Q484.Katz.ShortFamily
open Q484.Crystal

variable {F K : Type*} [Field F] [NormedField K] [Algebra F K]
    [CharZero F] [CharZero K] (D : ShortFamily F K)

def slopeZero : Prop := ∀ x y, D.ordinary x y →
  ‖(D.frob x y).det‖ < 1 ∧ D.generator x y 1 ≠ 0 ∧
  ∃ u : K, ‖u‖ = 1 ∧ (D.frob x y).mulVec (D.generator x y) = u • D.generator x y

theorem slope_eigen (hs : D.slopeZero) (x y : K) (h : D.ordinary x y) :
    D.generator x y ≠ 0 ∧
      ∃ u : K, (D.frob x y).mulVec (D.generator x y) = u • D.generator x y := by
  obtain ⟨_,h₁,u,_,he⟩ := hs x y h
  exact ⟨fun e => h₁ (congrFun e 1),u,he⟩

/-- Mohajer (7.1) says that the geometric Katz value divided by twelve
is a unit coordinate. The choice of slope-zero generator disappears. -/
theorem identify (hs : D.slopeZero) {x y : K} (h : D.ordinary x y)
    {E₂ : K} (formula : unitCoordinate (D.frob x y) (E₂ / 12)) :
    E₂ = unitValue (D.generator x y) := by
  obtain ⟨hd,h₁,u,hu,he⟩ := hs x y h
  have e := unitCoordinate_unique hd formula (generator_unitCoordinate h₁ hu he)
  rw [div_eq_iff (by norm_num : (12 : K) ≠ 0),mul_comm] at e
  exact e

theorem katz [IsAlgClosed F] [IsAlgClosed K] (hs : D.slopeZero)
    (tr : D.transport) (sample : D.sampling)
    {x y : K} (ha : D.admissible x y)
    {E₂ : K} (formula : unitCoordinate (D.frob x y) (E₂ / 12)) :
    Transcendental ℚ E₂ ∧
    ∃ (a : Fin 2 → F) (c : Fin 2 → K), ‖algebraMap F K (a 0)‖ = 1 ∧
      a 0 ≠ a 1 ∧ 12 * c 0 = E₂ ∧ AlgebraicIndependent F c ∧
      ∀ i, KatzEigen (D.frob x y) (algebraMap F K (a i)) (c i) := by
  have ho := ha.2.2.2.1
  obtain ⟨_,h₁,u,hu,he⟩ := hs x y ho
  obtain ⟨ht,a,c,h₀,hne,hc,ind,eig⟩ :=
    D.values tr sample ha (fun e => h₁ (congrFun e 1)) he
  rw [D.identify hs ho formula]
  exact ⟨ht,a,c,by rw [h₀,hu],hne,hc,ind,eig⟩

end Q484.Katz.ShortFamily

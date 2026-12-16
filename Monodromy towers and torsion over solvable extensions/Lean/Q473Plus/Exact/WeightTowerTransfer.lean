import Q473Plus.Exact.WeightIntegralUnit
import Q473Plus.Exact.WeightPullback
import Q473Plus.Exact.WeightEmbedding
import Q473Plus.Exact.WeightUniformMap

namespace Q473Plus.Exact.Words
open scoped commutatorElement
open NormedSpace
variable {p n r : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem transfer_weight_tower
    (hr : 30*n ≤ r)
    (U : ℕ → Subgroup (WeightEnd p n)ˣ)
    (comp : ∀ h, IsCompact (U h : Set (WeightEnd p n)ˣ))
    (image : ∀ h, ∀ g : (WeightEnd p n)ˣ, g ∈ U h ↔
      ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h), exp (weightOperator p n Z) = g.val)
    (step : ∀ h, (⁅U h,U h⁆ : Subgroup (WeightEnd p n)ˣ).topologicalClosure = U (h+1))
    (j : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ →* G) (cj : Continuous j) :
    ∃ (e : Matrix (Fin n) (Fin n) ℤ_[p] → (Matrix (Fin n) (Fin n) ℤ_[p])ˣ)
      (B : ℕ → Subgroup G),
      (∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        weightOperator p n (e Z).val = exp (weightOperator p n Z) ∧ weightOperator p n (e (-Z.transpose)).val = exp (weightOperator p n (-Z.transpose))) ∧
      (∀ h, IsCompact (B h : Set G)) ∧
      (∀ h, (B h : Set G) = (j ∘ e) '' (weightSL (p : ℤ_[p]) n (r*2^h) : Set (Matrix (Fin n) (Fin n) ℤ_[p]))) ∧
      (∀ h, (⁅B h,B h⁆ : Subgroup G).topologicalClosure = B (h+1)) ∧
      (∀ h, ⁅B h,B h⁆ ≤ B (h+1)) := by
  obtain ⟨e,formula⟩ := weight_exp_choice p n
  let f := Units.map (weightOperator p n).toMonoidHom
  let M := fun h : ℕ => (weightSL (p : ℤ_[p]) n (r*2^h) : Set (Matrix (Fin n) (Fin n) ℤ_[p]))
  have he (h : ℕ) (Z) (hz : Z ∈ M h) :
      (f (e Z)).val = exp (weightOperator p n Z) :=
    formula Z (weightDepthTwo (hr.trans (Nat.le_mul_of_pos_right r (by positivity))) Z hz)
  have im (h : ℕ) : (U h : Set (WeightEnd p n)ˣ) = (f ∘ e) '' M h := by
    ext g
    constructor
    · intro hg
      obtain ⟨Z,hz,eq⟩ := (image h g).mp hg
      exact ⟨Z,hz,Units.ext ((he h Z hz).trans eq)⟩
    · rintro ⟨Z,hz,rfl⟩
      exact (image h _).mpr ⟨Z,hz,(he h Z hz).symm⟩
  obtain ⟨D,c,d,t⟩ := pullback_layers f (weight_embedding p n) e M U comp im step
  obtain ⟨B,hB⟩ := forward_layers j cj e M D c d t
  refine ⟨e,B,?_,hB⟩
  intro h Z hZ
  have hd := weightDepthTwo (hr.trans (Nat.le_mul_of_pos_right r (by positivity))) Z hZ
  exact ⟨formula Z hd,formula _ fun i k => dvd_neg.mpr (hd k i)⟩

end Q473Plus.Exact.Words

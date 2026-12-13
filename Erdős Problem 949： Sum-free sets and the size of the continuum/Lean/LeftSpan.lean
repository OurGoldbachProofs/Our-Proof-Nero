import LemmaOne

namespace E949.Ranked
variable {ι : Type} {x q d : ι → ℚ} {U : Set (ι → ℚ)} {L : Set ι}
    {c : ℚ} {γ : U → ℚ}

theorem left_span [Fintype U] (hc : 0 < c)
    (formula : ∀ i, d i = 2*c*q i + ∑ u, γ u * (q+u.val) i)
    (hD : ∃ a : ℚ, ∀ i ∈ L, d i = a * x i)
    (hp : ∀ u ∈ U, ∃ a : ℚ, ∀ i ∈ L, (q+u) i = a * x i) :
    ∃ a : ℚ, (∀ i ∈ L, q i = a * x i) ∧
      ∀ u ∈ U, ∃ b : ℚ, ∀ i ∈ L, u i = b * x i := by
  obtain ⟨a,ha⟩ := hD
  choose b hb using (fun u : U => hp u.val u.property)
  have hq : ∀ i ∈ L, q i = ((a - ∑ u, γ u * b u) / (2*c)) * x i := by
    intro i hi
    have sum : (∑ u, γ u * (q+u.val) i) = (∑ u, γ u * b u) * x i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro u _
      rw [hb u i hi,mul_assoc]
    have he := formula i
    rw [ha i hi,sum] at he
    rw [div_mul_eq_mul_div,eq_div_iff (by positivity : (2 : ℚ)*c ≠ 0)]
    linarith
  refine ⟨_,hq,?_⟩
  intro u hu
  obtain ⟨r,hr⟩ := hp u hu
  refine ⟨r - ((a - ∑ v, γ v * b v) / (2*c)), ?_⟩
  intro i hi
  have he := hr i hi
  rw [Pi.add_apply,hq i hi] at he
  rw [sub_mul]
  linarith

theorem left_active [Fintype ι] {ξ : ι}
    (span : ∀ u ∈ U, ∃ b : ℚ, ∀ i ∈ L, u i = b * x i)
    (hξ : ξ ∈ L) (hU : ξ ∈ active U) :
    ∀ i ∈ L, x i ≠ 0 → i ∈ active U := by
  obtain ⟨u,hu,h⟩ := mem_active.mp hU
  obtain ⟨b,hb⟩ := span u hu
  have ne : b ≠ 0 := by
    intro he
    exact h (by rw [hb ξ hξ,he,zero_mul])
  intro i hi hxi
  exact mem_active.mpr ⟨u,hu,by rw [hb i hi]; exact mul_ne_zero ne hxi⟩

#print axioms left_span
#print axioms left_active
end E949.Ranked

import SymAverageWeakSquare

namespace Sym.Average
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem square_span (U : H ≃ₗᵢ[ℂ] H)
    (simple : ∀ c : ℂ, ∀ x y : H, U x = c • x → U y = c • y → x ≠ 0 → ∃ a : ℂ, y = a • x) :
    ∃ e₁ e₂ : H, U e₁ = e₁ ∧ U e₂ = -e₂ ∧ ‖e₁‖ ≤ 1 ∧ ‖e₂‖ ≤ 1 ∧
      ∀ x : H, U (U x) = x → ∃ a b : ℂ, x = a • e₁ + b • e₂ ∧ ‖a‖ ≤ ‖x‖ ∧ ‖b‖ ≤ ‖x‖ := by
  have single : ∀ c : ℂ, ∃ e : H, U e = c • e ∧ ‖e‖ ≤ 1 ∧
      ∀ x : H, U x = c • x → ∃ a : ℂ, x = a • e ∧ ‖a‖ = ‖x‖ := by
    intro c
    by_cases h : ∃ x : H, U x = c • x ∧ x ≠ 0
    · obtain ⟨x,hx,ne⟩ := h
      let e := (‖x‖ : ℂ)⁻¹ • x
      have he : U e = c • e := by
        unfold e
        rw [map_smul,hx,smul_comm]
      have norm : ‖e‖ = 1 := by
        unfold e
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg x),inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
      refine ⟨e,he,norm.le,?_⟩
      intro y hy
      obtain ⟨a,rfl⟩ := simple c e y he hy (norm_ne_zero_iff.mp (by rw [norm]; norm_num))
      exact ⟨a,rfl,by rw [norm_smul,norm,mul_one]⟩
    · refine ⟨0,by simp,by simp,?_⟩
      intro x hx
      have eq : x = 0 := Classical.byContradiction fun hn => h ⟨x,hx,hn⟩
      exact ⟨0,by simp [eq]⟩
  obtain ⟨e,u,he,fe⟩ := single 1
  obtain ⟨f,v,hf,ff⟩ := single (-1)
  refine ⟨e,f,by simpa using u,by simpa using v,he,hf,?_⟩
  intro x hx
  obtain ⟨y,z,hy,hz,eq,ny,nz⟩ := square_split U x hx
  obtain ⟨a,ea,na⟩ := fe y (by simpa using hy)
  obtain ⟨b,eb,nb⟩ := ff z (by simpa using hz)
  exact ⟨a,b,by rw [← ea,← eb,eq],na.le.trans ny,nb.le.trans nz⟩

#print axioms square_span
end Sym.Average

import Q473Plus.Exact.SelectColumns
namespace Q473Plus.Exact
open Matrix
variable {N J K : Type} [Fintype N] [DecidableEq N] [Field K]
theorem min_columns [Fintype J] (v : J → N → K) (full : Submodule.span K (Set.range v) = ⊤)
    (r : J → ℚ) :
    ∃ (f : N → J) (U : Matrix N N K), U * (Matrix.of fun i j => v (f j) i) = 1 ∧
      ∀ j l, (U *ᵥ v j) l ≠ 0 → r (f l) ≤ r j := by
  classical
  let M := fun f : N → J => Matrix.of fun i j => v (f j) i
  let t := Finset.univ.filter fun f => (M f).det ≠ 0
  obtain ⟨f₀,h₀⟩ := select_columns v full
  obtain ⟨f,hf,hmin⟩ := t.exists_min_image (fun f => ∑ i, r (f i))
    ⟨f₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₀⟩⟩
  have h := (Finset.mem_filter.mp hf).2
  have unit := isUnit_iff_ne_zero.mpr h
  refine ⟨f,(M f)⁻¹,nonsing_inv_mul _ unit,?_⟩
  intro j l hj
  let c := (M f)⁻¹ *ᵥ v j
  let g := Function.update f l j
  have eq : M g = (M f).updateCol l (fun k => ∑ i, c i • M f k i) := by
    have e : (fun k => ∑ i, c i • M f k i) = v j := by
      have hh : M f *ᵥ c = v j := by rw [show c = (M f)⁻¹ *ᵥ v j from rfl,mulVec_mulVec,mul_nonsing_inv _ unit,one_mulVec]
      refine Eq.trans ?_ hh
      funext k
      simp [mulVec,dotProduct,mul_comm]
    rw [e]
    ext a b
    by_cases hb : b = l <;> simp [M,g,hb]
  have hg : g ∈ t := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [eq,det_updateCol_sum,smul_eq_mul]
    exact mul_ne_zero hj h
  have le := hmin g hg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),← Finset.add_sum_erase _ (fun i => r (g i)) (Finset.mem_univ l)] at le
  have rest : ∑ i ∈ Finset.univ.erase l, r (g i) = ∑ i ∈ Finset.univ.erase l, r (f i) := by
    exact Finset.sum_congr rfl fun i hi => by simp [g,(Finset.mem_erase.mp hi).1]
  rw [rest] at le
  simp only [g,Function.update_self] at le
  exact le_of_add_le_add_right le
end Q473Plus.Exact

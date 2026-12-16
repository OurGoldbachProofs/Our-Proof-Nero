import Q484.Height.BernardiInverseT
import Q484.Height.BernardiChartMap
import Q484.Height.BernardiChartQ

namespace Q484.Height
open Filter Topology Q484.Signed

variable (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]

noncomputable def bernardiProjectiveT (x y : ℚ_[p]) :=
  -(x/y)/(1 + ((W.a₁ : ℚ_[p])*(x/y) + (W.a₃ : ℚ_[p])*y⁻¹)/2)

theorem bernardi_projective_t (x y : ℚ_[p]) (hy : y ≠ 0) :
    bernardiProjectiveT W p x y = -x/(y+((W.a₁ : ℚ_[p])*x+W.a₃)/2) := by
  have e : y + ((W.a₁ : ℚ_[p])*x+W.a₃)/2 =
      y*(1 + ((W.a₁ : ℚ_[p])*(x/y)+(W.a₃ : ℚ_[p])*y⁻¹)/2) := by
    field_simp
  rw [e,bernardiProjectiveT]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem bernardi_projective_t_tendsto {I : Type*} {l : Filter I} {x y : I → ℚ_[p]}
    (ht : Tendsto (fun i => x i / y i) l (𝓝 0))
    (hw : Tendsto (fun i => (y i)⁻¹) l (𝓝 0)) :
    Tendsto (fun i => bernardiProjectiveT W p (x i) (y i)) l (𝓝 0) := by
  have c (a : ℚ_[p]) : Tendsto (fun _ : I => a) l (𝓝 a) := tendsto_const_nhds
  have hd : Tendsto (fun i => 1 + ((W.a₁ : ℚ_[p])*(x i/y i) +
      (W.a₃ : ℚ_[p])*(y i)⁻¹)/2) l (𝓝 1) := by
    simpa using (c 1).add ((((c W.a₁).mul ht).add ((c W.a₃).mul hw)).div (c 2) (by norm_num))
  have he := ht.neg.div hd one_ne_zero
  rw [neg_zero,zero_div] at he
  exact he

end Q484.Height

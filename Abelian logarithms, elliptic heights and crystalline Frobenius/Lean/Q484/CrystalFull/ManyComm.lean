import Q484.CrystalFull.ManyOrbit
namespace Q484.CrystalFull
open Q484.Crystal
variable {G K σ : Type} [Group G] [Field K] [DecidableEq σ]

def Isolated (r : Option σ → G →* (Frame K)ˣ) (s : σ) (A : Frame K) : Prop :=
  ∃ g, (r (some s) g).val = A ∧ ∀ t, t ≠ some s → r t g = 1

theorem Isolated.mul {r : Option σ → G →* (Frame K)ˣ} {s : σ} {A B : Frame K}
    (a : Isolated r s A) (b : Isolated r s B) : Isolated r s (A*B) := by
  obtain ⟨g,hg,eg⟩ := a
  obtain ⟨h,hh,eh⟩ := b
  refine ⟨g*h,by rw [map_mul,Units.val_mul,hg,hh],fun t ht => ?_⟩
  rw [map_mul,eg t ht,eh t ht,mul_one]

/-- Only determinant-one lifts on the moving factors are needed. -/
theorem isolated_word (r : Option σ → G →* (Frame K)ˣ)
    (comm : ∀ g h, r none g * r none h = r none h * r none g)
    (s : σ)
    (lift : ∀ A : Frame K, A.det = 1 → ∃ g, (r (some s) g).val = A ∧
      ∀ t : σ, t ≠ s → r (some t) g = 1)
    (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) (z : Fin 5 → K) :
    Isolated r s (fiveShears z) := by
  have step (D B A : Frame K) (hd : D.det = 1) (hb : B.det = 1)
      (e : D * B = A * (B * D)) : Isolated r s A := by
    obtain ⟨g,hg,eg⟩ := lift D hd
    obtain ⟨h,hh,eh⟩ := lift B hb
    refine ⟨g*h*(h*g)⁻¹,?_,?_⟩
    · have he : (r (some s) (g*h)).val = A * (r (some s) (h*g)).val := by
        simp only [map_mul,Units.val_mul,hg,hh,e]
      rw [map_mul,map_inv,Units.val_mul,he,mul_assoc,Units.mul_inv,mul_one]
    · rintro (_|t) ht
      · rw [map_mul,map_inv,map_mul,map_mul,comm g h,mul_inv_cancel]
      · have ne : t ≠ s := fun hts => ht (congrArg some hts)
        simp [eg t ne,eh t ne]
  have up (x : K) : Isolated r s (upperShear x) := by
    apply step !![2,0;0,(2:K)⁻¹] (upperShear (x/3))
    · simp [Matrix.det_fin_two,h₂]
    · simp [upperShear,Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperShear,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring
  have lo (x : K) : Isolated r s (lowerShear x) := by
    apply step !![(2:K)⁻¹,0;0,2] (lowerShear (x/3))
    · simp [Matrix.det_fin_two,h₂]
    · simp [lowerShear,Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [lowerShear,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring
  exact ((((up (z 0)).mul (lo (z 1))).mul (up (z 2))).mul (lo (z 3))).mul (up (z 4))

end Q484.CrystalFull

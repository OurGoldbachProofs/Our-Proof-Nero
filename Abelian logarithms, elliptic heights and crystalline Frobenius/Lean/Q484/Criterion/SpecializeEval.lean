import Q484.PositiveSection.ZeroSpecialize

namespace Q484.Criterion
open Q484.PositiveSection Q484.Local MvPolynomial

theorem zeroSpecialize_map_eval {n : ℕ} {F L : Type} [Field F] [Field L]
    (σ : F →+* L) (v : Fin n → L) (P : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F) :
    eval v (MvPolynomial.map σ (zeroSpecialize P)) =
      eval (discParameter v) (MvPolynomial.map σ P) := by
  have hmap : (MvPolynomial.map σ).comp (zeroSpecialize (n := n) (F := F)).toRingHom =
      (zeroSpecialize (n := n) (F := L)).toRingHom.comp (MvPolynomial.map σ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [zeroSpecialize]
    · rintro (i | ⟨i,j⟩) <;> simp [zeroSpecialize, discParameter, apply_ite]
  have h := DFunLike.congr_fun hmap P
  change MvPolynomial.map σ (zeroSpecialize P) = zeroSpecialize (MvPolynomial.map σ P) at h
  rw [h,zeroSpecialize_eval]

end Q484.Criterion

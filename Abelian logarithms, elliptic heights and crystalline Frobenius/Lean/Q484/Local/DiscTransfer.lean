import Q484.Local.DiscPrecision
import Q484.Local.DiscTranslatedDouble
import Q484.Local.DiscTranslatedEval
import Q484.Local.DiscUnique

namespace Q484.Local
open MvPolynomial

theorem discTransfer {F : Type} [NontriviallyNormedField F] [CompleteSpace F]
    {n l : ℕ} (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)
    (v : Fin n → F) (P Q : (Fin l → ℕ) → F) (j : Fin l → ℕ)
    (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (A J : ℕ) (hj : (∑ i, j i) ≤ J) {M δ : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hx : ‖x‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ δ/2)
    (hP : ∀ k, ‖P k‖ * δ ^ (∑ i, k i) ≤ M)
    {r : ℝ} (hr : 0 < r)
    (agree : ∀ ξ : Fin l → F, ‖ξ‖ ≤ r → ∃ value : F,
      HasSum (fun k => Q k * ∏ i, ξ i ^ k i) value ∧
      HasSum (fun k => P k * ∏ i, (ξ i + discOffset h x v i) ^ k i) value) :
    ‖eval (discParameter v) (discJet h x A J P j) - Q j‖ ≤
      M / δ ^ J * (1/2 : ℝ) ^ (A + 1) := by
  have hw : ‖discOffset h x v‖ ≤ δ/2 := by
    refine (pi_norm_le_iff_of_nonneg (half_pos hd).le).mpr ?_
    intro i
    obtain ⟨u,rfl⟩ := h.symm.surjective i
    rcases u with ⟨⟩ | ⟨_ | c,t⟩ <;> simp only [discOffset, Equiv.apply_symm_apply, norm_zero]
    · exact (half_pos hd).le
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hv t)
    · exact (half_pos hd).le
  let f := fun ξ : Fin l → F => ∑' k, Q k * ∏ i, ξ i ^ k i
  apply discPrecision h x v P j ultra A J hj hd hd1 hx hv hP
  refine discUnique P Q (discOffset h x v) f (lt_min hr (half_pos hd)) ?_ ?_ j
  · intro ξ hξ
    obtain ⟨_,hc,_⟩ := agree ξ (hξ.trans (min_le_left _ _))
    exact hc.summable.hasSum
  intro ξ hξ
  obtain ⟨value,hc,hb⟩ := agree ξ (hξ.trans (min_le_left _ _))
  have he : f ξ = value := hc.tsum_eq
  rw [he]
  exact discTranslatedEval _ _ P
    (discTranslatedDouble _ _ P ultra (half_pos hd) (half_lt_self hd) hw
      (hξ.trans (min_le_right _ _)) hP) hb

end Q484.Local

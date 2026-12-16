import Q484.Signed.CMDescent

namespace Q484.Signed

/-- Use the action on geometric quasi-homomorphisms. The comparison maps
need not be fixed over the CM field before the two characters coincide. -/
theorem character_distinct {I G L : Type*} [Group G] [Field L] [Algebra ℚ L]
    (χ : I → G →* L) (σ : L ≃ₐ[ℚ] L) (hinv : Function.Involutive σ)
    (hσ : ∃ x : L, σ x ≠ x)
    (H : I → I → Type*) [∀ i j, AddCommGroup (H i j)] [∀ i j, Module L (H i j)]
    (ρ : ∀ i j, G → Module.End L (H i j))
    (τ : ∀ i j, H i j →+ H i j)
    (hτ : ∀ i j, Function.Involutive (τ i j))
    (semi : ∀ i j (c : L) (v : H i j), τ i j (c • v) = σ c • τ i j v)
    (stable : ∀ i j (v : H i j), (∀ g, ρ i j g v = v) →
      ∀ g, ρ i j g (τ i j v) = τ i j v)
    (comp : ∀ i j, H i j) (hne : ∀ i j, i ≠ j → comp i j ≠ 0)
    (action : ∀ i j g, χ j g • ρ i j g (comp i j) = χ i g • comp i j)
    (separate : ∀ i j, i ≠ j → ∀ v : H i j, (∀ g, ρ i j g v = v) → τ i j v = v → v = 0) :
    Function.Injective χ := by
  intro i j hij
  by_contra hn
  have fixed (g : G) : ρ i j g (comp i j) = comp i j := by
    have he := action i j g
    rw [hij] at he
    have hg : χ j g ≠ 0 := left_ne_zero_of_mul_eq_one
      (show χ j g * χ j g⁻¹ = 1 by rw [← map_mul,mul_inv_cancel,map_one])
    exact (smul_eq_zero.mp (show χ j g • (ρ i j g (comp i j) - comp i j) = 0 by
      rw [smul_sub,he,sub_self])).resolve_left hg |> sub_eq_zero.mp
  obtain ⟨x,hx⟩ := hσ
  have neg : σ (σ x - x) = -(σ x - x) := by rw [map_sub,hinv,neg_sub]
  rcases cmDescent σ.toRingEquiv (τ i j) (hτ i j) (semi i j) (σ x - x)
    (sub_ne_zero.mpr hx) neg (comp i j) (hne i j hn) with ⟨hz,he⟩ | ⟨hz,he⟩
  · exact hz (separate i j hn _ (fun g => by rw [map_add,fixed,stable i j _ fixed]) he)
  · exact hz (separate i j hn _ (fun g => by rw [map_smul,fixed]) he)

end Q484.Signed

import Q484.Tensor.Moving
import Q484.Tensor.Relabel

namespace Q484.Upper

open Q484.Tensor

/-- Section 2, first alternative. The rectangular estimate is used with
the witness at the current embedding only. The trace bound is over the
whole exceptional set of places, independently of the selected witnesses. -/
theorem varying_conjugates {K G V W : Type*} [Field K] [DecidableEq V]
    {d k N : ℕ} (σ : K →+* ℂ) (γ : G → K ≃+* K)
    (hγ : Function.Injective γ) (e : G) (i : K)
    (hi : ∀ a, σ (γ a i) = Complex.I)
    (place : (K →+* ℂ) → V)
    (hp : ∀ f g, place f = place g → f = g ∨ ∀ x, f x = star (g x))
    (g : G → (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (budget : AddSubgroup ((Fin k → Fin d) → ZMod N) → W → Prop)
    (err : V → ℝ) (ε : ℝ)
    (rectangular : ∀ a w, budget (relabelGroup (g a) S) w →
      err (place (σ.comp (γ a).toRingHom)) ≤ ε)
    (s : Finset G) (hne : e ∉ s)
    (hw : ∀ a ∈ s, ∃ w, budget (relabelGroup (g a) S) w)
    (places : Finset V)
    (cover : ∀ a, place (σ.comp (γ a).toRingHom) ∈ places)
    (degree δ : ℝ) (hd : 0 < degree)
    (traceBound : (∑ _v ∈ places.filter (fun v =>
      v ≠ place (σ.comp (γ e).toRingHom) ∧ err v ≤ ε), (2 : ℝ) / degree) < δ) :
    (s.card : ℝ) < δ * degree := by
  apply moving_count σ γ hγ i hi place hp s degree δ hd
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) traceBound
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w, h⟩ := hw a ha
    refine Finset.mem_filter.mpr ⟨cover a, ?_, rectangular a w h⟩
    intro eq
    have ae : a = e := conjugate_place_injective σ γ hγ i hi place hp eq
    exact hne (ae ▸ ha)
  · intro v _ _
    exact div_nonneg (by norm_num) hd.le

end Q484.Upper

import Q484.Tensor.Places
import Q484.Stopping.MovingTests
import Q484.Stopping.PulledGraph

namespace Q484.Upper
open Q484.Tensor Q484.Stopping NumberField Filter Finset
open scoped Classical

-- At a positive threshold the identity is already excluded by the event.
theorem complementEvent_not_one {I G : Type} [Fintype I] [Group G]
    {K V : I → Type} [∀ i, Field (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    (W B : ∀ i, Submodule (K i) (V i))
    (h : ∀ i, IsCompl (W i) (B i)) (ρ : ∀ i, G →* (V i ≃ₗ[K i] V i))
    {n : ℕ} (hn : 0 < n) (z : ∀ i, B i →ₗ[K i] W i) :
    ¬ complementEvent W B h ρ n 1 z := by
  intro he
  unfold complementEvent at he
  obtain ⟨i, hi⟩ := card_pos.mp (hn.trans_le he)
  obtain ⟨v, hv, hm⟩ := (mem_filter.mp hi).2
  rw [map_one] at hm
  obtain ⟨x, hx, heq⟩ := Submodule.mem_map.mp hm
  change x = v.val at heq
  rw [heq] at hx
  have hzero : v.val ∈ W i ⊓ pulledGraph (h i) (z i) :=
    Submodule.mem_inf.mpr ⟨v.property, hx⟩
  rw [disjoint_iff.mp (pulledGraph_complement (h i) (z i)).disjoint] at hzero
  exact hv (Subtype.ext hzero)

-- Keep the factor two from the complex multiplicity on both sides.
theorem trace_to_count {K G : Type*} [Field K] [NumberField K]
    [DecidableEq (InfinitePlace K)]
    (σ : K →+* ℂ) (γ : G → K ≃+* K) (hγ : Function.Injective γ)
    (i : K) (hi : ∀ g, σ (γ g i) = Complex.I)
    (s : Finset G) (δ : ℝ)
    (htrace : (∑ v ∈ s.image (fun g => InfinitePlace.mk (σ.comp (γ g).toRingHom)),
      (v.mult : ℝ) / (Module.finrank ℚ K : ℝ)) < 2 * δ) :
    (s.card : ℝ) < δ * (Module.finrank ℚ K : ℝ) := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  have hw := conjugate_weight σ γ hγ i hi InfinitePlace.mk infinite_place_conjugates
    s (Module.finrank ℚ K : ℝ)
  have ht : (s.card : ℝ) * (2 / (Module.finrank ℚ K : ℝ)) < 2 * δ := by
    rw [← hw]
    refine lt_of_eq_of_lt (Finset.sum_congr rfl ?_) htrace
    intro v hv
    obtain ⟨g, _, rfl⟩ := mem_image.mp hv
    rw [infinite_place_mult_of_I (σ.comp (γ g).toRingHom) i (hi g)]
    norm_num
  rw [← mul_div_assoc, div_lt_iff₀ hd] at ht
  linarith

theorem eventual_upper {G Z : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)]
    (E : ∀ r, G r → Z r → Prop) (D d : ℕ → ℝ) (a A : ℝ)
    (hdeg : ∀ᶠ r in atTop, d r = A * (Fintype.card (G r) : ℝ))
    (hcount : ∀ᶠ r in atTop, ∀ z : Z r,
      ((univ.filter (fun g : G r => E r g z)).card : ℝ) < D r ^ (-a) * d r) :
    ∀ᶠ r in atTop, ∀ z : Z r,
      ((univ.filter (fun g : G r => E r g z)).card : ℝ) /
        (univ : Finset (G r)).card ≤ A * D r ^ (-a) := by
  filter_upwards [hdeg, hcount] with r hd hc
  intro z
  rw [card_univ, div_le_iff₀ (by positivity : 0 < (Fintype.card (G r) : ℝ))]
  refine (hc z).le.trans_eq ?_
  rw [hd]
  ring

-- The trace bound may be restricted to sets of tested conjugates
-- avoiding the distinguished place.
theorem complementEvent_upper {G I : ℕ → Type}
    [∀ r, Group (G r)] [∀ r, Fintype (G r)] [∀ r, Fintype (I r)]
    {K V : ∀ r, I r → Type} [∀ r i, Field (K r i)]
    [∀ r i, AddCommGroup (V r i)] [∀ r i, Module (K r i) (V r i)]
    (W B : ∀ r i, Submodule (K r i) (V r i))
    (h : ∀ r i, IsCompl (W r i) (B r i))
    (ρ : ∀ r i, G r →* (V r i ≃ₗ[K r i] V r i))
    (n : ℕ → ℕ) (hn : ∀ᶠ r in atTop, 0 < n r)
    (D : ℕ → ℝ) (a A : ℝ)
    {L : ℕ → Type} [∀ r, Field (L r)] [∀ r, NumberField (L r)]
    [∀ r, DecidableEq (InfinitePlace (L r))]
    (σ : ∀ r, L r →+* ℂ) (γ : ∀ r, G r → L r ≃+* L r)
    (hγ : ∀ r, Function.Injective (γ r)) (hid : ∀ r, γ r 1 = RingEquiv.refl (L r))
    (u : ∀ r, L r) (hu : ∀ r g, σ r (γ r g (u r)) = Complex.I)
    (hdeg : ∀ᶠ r in atTop, (Module.finrank ℚ (L r) : ℝ) = A * (Fintype.card (G r) : ℝ))
    (htrace : ∀ᶠ r in atTop, ∀ z : ∀ i, B r i →ₗ[K r i] W r i, ∀ s : Finset (G r),
      (∀ g ∈ s, complementEvent (W r) (B r) (h r) (ρ r) (n r) g z) →
      InfinitePlace.mk (σ r) ∉ s.image (fun g => InfinitePlace.mk ((σ r).comp (γ r g).toRingHom)) →
      (∑ v ∈ s.image (fun g => InfinitePlace.mk ((σ r).comp (γ r g).toRingHom)),
        (v.mult : ℝ) / (Module.finrank ℚ (L r) : ℝ)) < 2 * D r ^ (-a)) :
    ∀ᶠ r in atTop, ∀ z : ∀ i, B r i →ₗ[K r i] W r i,
      ((univ.filter (fun g : G r =>
        complementEvent (W r) (B r) (h r) (ρ r) (n r) g z)).card : ℝ) /
        (univ : Finset (G r)).card ≤ A * D r ^ (-a) := by
  refine eventual_upper (fun r => complementEvent (W r) (B r) (h r) (ρ r) (n r))
    D (fun r => (Module.finrank ℚ (L r) : ℝ)) a A hdeg ?_
  filter_upwards [hn, htrace] with r hr ht
  intro z
  apply trace_to_count (σ r) (γ r) (hγ r) (u r) (hu r)
  refine ht z _ (fun _ hg => (mem_filter.mp hg).2) ?_
  refine infinite_place_avoids_identity (σ r) (γ r) (hγ r) (u r) (hu r) _ 1 ?_ (hid r)
  intro hg
  exact complementEvent_not_one (W r) (B r) (h r) (ρ r) hr z (mem_filter.mp hg).2

end Q484.Upper

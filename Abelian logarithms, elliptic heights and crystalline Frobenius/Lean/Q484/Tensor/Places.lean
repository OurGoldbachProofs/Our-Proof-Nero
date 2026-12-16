import Q484.Tensor.Moving

namespace Q484.Tensor
open NumberField

variable {K G : Type*} [Field K]

theorem infinite_place_conjugates (f g : K →+* ℂ)
    (h : InfinitePlace.mk f = InfinitePlace.mk g) :
    f = g ∨ ∀ x, f x = star (g x) := by
  rcases InfinitePlace.mk_eq_iff.mp h with e | e
  · exact Or.inl e
  · right
    intro x
    rw [← e]
    change f x = star (star (f x))
    rw [star_star]

theorem infinite_place_mult_of_I (f : K →+* ℂ) (i : K) (hi : f i = Complex.I) :
    (InfinitePlace.mk f).mult = 2 := by
  have hn : ¬ (InfinitePlace.mk f).IsReal := by
    intro hr
    have eq := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_mk_iff.mp hr)
    have e : star (f i) = f i := DFunLike.congr_fun eq i
    rw [hi] at e
    have him := congrArg Complex.im e
    norm_num at him
  rw [InfinitePlace.mult, if_neg hn]

-- Lines 768–776. The trace estimate is imposed on the actual normalized
-- multiplicities of the number field's infinite places.
theorem moving_count_numberField [NumberField K] [DecidableEq (InfinitePlace K)]
    (σ : K →+* ℂ) (γ : G → K ≃+* K) (hγ : Function.Injective γ)
    (i : K) (hi : σ i = Complex.I) (fixes : ∀ a, γ a i = i)
    (s : Finset G) (δ : ℝ)
    (htrace : (∑ v ∈ s.image (fun a => InfinitePlace.mk (σ.comp (γ a).toRingHom)),
      (v.mult : ℝ) / (Module.finrank ℚ K : ℝ)) < δ) :
    (s.card : ℝ) < δ * (Module.finrank ℚ K : ℝ) := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  have hI : ∀ a, σ (γ a i) = Complex.I := fun a => by rw [fixes, hi]
  apply moving_count σ γ hγ i hI InfinitePlace.mk infinite_place_conjugates s
    (Module.finrank ℚ K : ℝ) δ hd
  refine lt_of_eq_of_lt (Finset.sum_congr rfl ?_) htrace
  intro v hv
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
  rw [infinite_place_mult_of_I (σ.comp (γ a).toRingHom) i (hI a)]
  norm_num

theorem infinite_place_avoids_identity [DecidableEq (InfinitePlace K)]
    (σ : K →+* ℂ) (γ : G → K ≃+* K) (hγ : Function.Injective γ)
    (i : K) (hi : ∀ a, σ (γ a i) = Complex.I)
    (s : Finset G) (e : G) (he : e ∉ s) (hid : γ e = RingEquiv.refl K) :
    InfinitePlace.mk σ ∉ s.image (fun a => InfinitePlace.mk (σ.comp (γ a).toRingHom)) := by
  intro h
  obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp h
  have ha' : a = e := by
    apply conjugate_place_injective σ γ hγ i hi InfinitePlace.mk infinite_place_conjugates
    change InfinitePlace.mk (σ.comp (γ a).toRingHom) =
      InfinitePlace.mk (σ.comp (γ e).toRingHom)
    rw [hid]
    exact eq
  exact he (ha' ▸ ha)

end Q484.Tensor

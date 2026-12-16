import Q484.JointCrystal.CurveUniformGraph

open NumberField MvPolynomial
namespace Q484.JointCrystal

theorem curve_pivot_values {I J K B : Type} [Field K] [NumberField K] [Finite J]
    [CommRing B] [Algebra K B] (x : I → B)
    (hx : Function.Surjective (aeval (R := K) x)) (f : J → B) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (w : Ideal (𝓞 F)) [w.IsMaximal] [w.LiesOver v],
          ∀ φ : B →ₐ[K] F, (∀ i, ∃ z, curveFrameInclusion w z = φ (x i)) →
            ∀ j, ∃ z, curveFrameInclusion w z = φ (f j) := by
  choose P hP using fun j => hx (f j)
  obtain ⟨d,hd,Q,hQ⟩ := curveGraphClear P
  obtain ⟨S,hS,hgood⟩ := curve_exceptional_unit d hd
  refine ⟨S,hS,?_⟩
  intro q hq hn v hv hvq F hF nF aF w hw hwv φ hφ t
  choose z hz using hφ
  let j := (algebraMap (𝓞 F) (Localization.AtPrime w)).comp (algebraMap (𝓞 K) (𝓞 F))
  have comm : ∀ a, (curveFrameInclusion w).toRingHom (j a) =
      algebraMap K F (algebraMap (𝓞 K) K a) := by
    intro a
    change curveFrameInclusion w (algebraMap (𝓞 F) (Localization.AtPrime w)
      (algebraMap (𝓞 K) (𝓞 F) a)) = _
    rw [(curveFrameInclusion w).commutes]
    rfl
  have hh := curve_graph_cleared (algebraMap (𝓞 K) K) j
    (curveFrameInclusion w).toRingHom comm z d (P t) (Q t) (hQ t)
  have he : aeval (R := K) ((curveFrameInclusion w).toRingHom ∘ z) = φ.comp (aeval x) := by
    ext i
    rw [aeval_X, AlgHom.comp_apply, aeval_X]
    exact hz i
  rw [he, AlgHom.comp_apply, hP] at hh
  have hu : IsUnit (j d) := hgood q hq hn v hv hvq F w
  obtain ⟨u,hu⟩ := hu
  rw [← hu] at hh
  refine ⟨(↑u⁻¹ : Localization.AtPrime w) * eval₂Hom j z (Q t), ?_⟩
  change (curveFrameInclusion w).toRingHom _ = _
  rw [map_mul, hh, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

private theorem curve_pivot_unit {J R : Type} [Fintype J] [CommRing R] [IsLocalRing R]
    (f g : J → R) (h : ∑ j, g j * f j = 1) : ∃ j, IsUnit (f j) := by
  by_contra! hn
  have hsum : ∑ j, g j * f j ∈ IsLocalRing.maximalIdeal R :=
    Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (show f j ∈ IsLocalRing.maximalIdeal R from hn j))
  rw [h] at hsum
  exact (show ¬ IsUnit (1 : R) from hsum) isUnit_one

theorem curve_pivot_cover {I J K B : Type} [Field K] [NumberField K] [Fintype J]
    [CommRing B] [Algebra K B] (x : I → B)
    (hx : Function.Surjective (aeval (R := K) x)) (f g : J → B)
    (h : ∑ j, g j * f j = 1) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (w : Ideal (𝓞 F)) [w.IsMaximal] [w.LiesOver v],
          ∀ φ : B →ₐ[K] F, (∀ i, ∃ z, curveFrameInclusion w z = φ (x i)) →
            ∃ j, ∃ u : (Localization.AtPrime w)ˣ, φ (f j) = curveFrameInclusion w u := by
  obtain ⟨S,hS,good⟩ := curve_pivot_values x hx (Sum.elim f g)
  refine ⟨S,hS,?_⟩
  intro q hq hn v hv hvq F hF nF aF w hw hwv φ hφ
  choose z hz using good q hq hn v hv hvq F w φ hφ
  have he : ∑ j, z (.inr j) * z (.inl j) = 1 := by
    apply curve_inclusion_injective w
    rw [map_sum, map_one]
    simpa only [map_mul, hz, Sum.elim_inl, Sum.elim_inr, map_sum, map_one] using
      congrArg φ h
  obtain ⟨j,u,hu⟩ := curve_pivot_unit (fun j => z (.inl j)) (fun j => z (.inr j)) he
  exact ⟨j,u,by rw [hu]; exact (hz (.inl j)).symm⟩

end Q484.JointCrystal


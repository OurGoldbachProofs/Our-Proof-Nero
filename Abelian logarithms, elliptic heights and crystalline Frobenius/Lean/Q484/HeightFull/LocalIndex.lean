import Q484.HeightFull.UniformizerIndex
import Q484.HeightFull.LocalIntegers

namespace Q484.Height
open NumberField IsLocalRing

theorem local_index {K F H O : Type} [Field K] [Field F] [Field H] [NumberField K]
    [NumberField F] [Algebra K F] [IsGalois K F] [Algebra K H]
    [CommRing O] [IsDomain O] [IsLocalRing O] [IsIntegrallyClosed O]
    [Algebra O H] [IsFractionRing O H] (f : F →ₐ[K] H)
    (v : Ideal (𝓞 K)) [v.IsMaximal] (w : Ideal (𝓞 F)) [w.IsMaximal] [w.LiesOver v]
    (j : 𝓞 K →+* O) (comm : ∀ x : 𝓞 K, algebraMap O H (j x) = algebraMap K H x)
    (place : v = Ideal.comap j (maximalIdeal O))
    (uniformizer : ∃ x ∈ v, j x ∉ maximalIdeal O ^ 2) :
    v.ramificationIdx' w = 1 := by
  obtain ⟨i,hi⟩ := local_integers_map O f.toRingHom
  have he (x : 𝓞 K) : i (algebraMap (𝓞 K) (𝓞 F) x) = j x := by
    apply IsFractionRing.injective O H
    rw [hi,comm]
    exact f.commutes x
  let u := Ideal.comap i (maximalIdeal O)
  have hu : u.LiesOver v := by
    constructor
    ext x
    change x ∈ v ↔ i (algebraMap (𝓞 K) (𝓞 F) x) ∈ maximalIdeal O
    rw [he,place]
    rfl
  have : u.IsPrime := Ideal.comap_isPrime _ _
  have : u.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal u v
  have h := uniformizer_index v u i le_rfl (by simpa only [he] using uniformizer)
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have : IsGaloisGroup Gal(F/K) (𝓞 K) (𝓞 F) :=
    IsGaloisGroup.of_isFractionRing Gal(F/K) (𝓞 K) (𝓞 F) K F
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v w (NeZero.ne v),
    ← Ideal.ramificationIdxIn_eq_ramificationIdx v w Gal(F/K),
    Ideal.ramificationIdxIn_eq_ramificationIdx v u Gal(F/K),
    ← Ideal.ramificationIdx'_eq_ramificationIdx v u (NeZero.ne v),h]

end Q484.Height

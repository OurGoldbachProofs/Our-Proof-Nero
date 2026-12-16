import Q484.Rank.PowerGalois
import Q484.Rank.Descent

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj

/-- §11. For the component attached to a rational tuple, only the
geometric factorization and a stable complement are required from
the isogeny construction. Descent is restricted to geometric rows. -/
theorem power_complement_isogeny {K : Type} [Field K] [CharZero K]
    (A : AbelianVariety ℚ) (B : AbelianVariety K) {ι₁ : Type}
    (e : B.points ≃+ (ι₁ → A.pointsOver K))
    (maps geometric : AddSubgroup ((ι₁ → A.pointsOver K) →+ A.pointsOver K))
    (hc : letI := powerTopology B e
          ∀ σ : K ≃ₐ[ℚ] K, Continuous (fun y : ι₁ → A.pointsOver K => σ • y))
    (hdesc : ∀ f ∈ geometric, (∀ (σ : K ≃ₐ[ℚ] K) x, f (σ • x) = σ • f x) → f ∈ maps)
    (hcomp : ∀ v : ι₁ → A.points,
      let x := fun i => A.extend K (v i)
      letI := powerTopology B e
      let C := componentIn (pointClosure (AddSubgroup.zmultiples x)
        (powerTranslate B e) (powerNeg B e)) (powerTranslate B e) (powerNeg B e)
      C ≠ ⊤ → (∀ σ : K ≃ₐ[ℚ] K, ∀ y ∈ C, σ • y ∈ C) →
      ∃ L : AddSubgroup (ι₁ → A.pointsOver K),
        (∀ σ : K ≃ₐ[ℚ] K, ∀ y ∈ L, σ • y ∈ L) ∧
        Function.Surjective (complementAddition C L) ∧
        Finite (complementAddition C L).ker ∧
        ∀ (f : (ι₁ → A.pointsOver K) →+ A.pointsOver K) (i : ι₁) (n : ℕ),
          (∀ (a : C) (b : L), f ((a : ι₁ → A.pointsOver K) + (b : ι₁ → A.pointsOver K)) =
            n • (a : ι₁ → A.pointsOver K) i) → f ∈ geometric)
    (v : ι₁ → A.points) :
    let x := fun i => A.extend K (v i)
    letI := powerTopology B e
    let C := componentIn (pointClosure (AddSubgroup.zmultiples x)
      (powerTranslate B e) (powerNeg B e)) (powerTranslate B e) (powerNeg B e)
    C ≠ ⊤ → HasComplementIsogeny C maps := by
  have hc' := power_component_galois A B e hc v
  refine fun hp => ?_
  obtain ⟨L, hL, hs, hf, hg⟩ := hcomp v hp hc'
  exact hasComplementIsogeny_of_galois _ L maps geometric hs hf hc' hL hg hdesc

end Q484.Rank

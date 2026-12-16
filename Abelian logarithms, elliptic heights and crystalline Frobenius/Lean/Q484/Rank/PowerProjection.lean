import Q484.Rank.ProjectionOrbit
import Q484.Rank.CanonicalRows
import Q484.Rank.PowerGalois

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem closed_connected_component {P : Type*} [AddCommGroup P] [TopologicalSpace P]
    (H : AddSubgroup P) (tr : ∀ a : P, Continuous (fun y : P => a + y))
    (inv : Continuous (fun y : P => -y)) :
    let C := componentIn (pointClosure H tr inv) tr inv
    IsClosed (C : Set P) ∧ IsConnected (C : Set P) := by
  let J := pointClosure H tr inv
  have hcl : IsClosed (J : Set P) := isClosed_closure
  have he : (componentIn J tr inv : Set P) =
      (Subtype.val : J → P) '' connectedComponent (0 : J) := rfl
  dsimp only
  rw [show pointClosure H tr inv = J from rfl, he]
  exact ⟨hcl.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn⟩

/-- A geometric quasi-projection over a finite extension suffices for a
rational splitting. Tracing its orbit preserves the restriction to the
connected component up to a positive integral multiple. -/
theorem power_projection {K : Type} [Field K] [CharZero K]
    (A : AbelianVariety ℚ) (B : AbelianVariety K) {I : Type} [DecidableEq I]
    (e : B.points ≃+ (I → A.pointsOver K))
    (hc : letI := powerTopology B e
          ∀ σ : K ≃ₐ[ℚ] K, Continuous (fun y : I → A.pointsOver K => σ • y))
    (geometric : AddSubgroup ((I → A.pointsOver K) →+ A.pointsOver K))
    (geometricEnd : Set (AddMonoid.End (A.pointsOver K)))
    (hstable : ∀ σ : K ≃ₐ[ℚ] K, ∀ f ∈ geometric, conjugateAdd σ f ∈ geometric)
    (hgeom : ∀ f ∈ geometric, ∀ i, rowComponent f i ∈ geometricEnd)
    (hdesc : ∀ u ∈ geometricEnd, (∀ (σ : K ≃ₐ[ℚ] K) x, u (σ • x) = σ • u x) → u ∈ endRing A K)
    (hpolar : letI := powerTopology B e
              ∀ C : AddSubgroup (I → A.pointsOver K),
              IsClosed (C : Set (I → A.pointsOver K)) →
              IsConnected (C : Set (I → A.pointsOver K)) → C ≠ ⊤ →
              ∃ (n : ℕ) (q : (I → A.pointsOver K) →+ (I → A.pointsOver K)), 0 < n ∧
                (∀ y, q y ∈ C) ∧ (∀ y ∈ C, q y = n • y) ∧
                (Set.range (fun σ : K ≃ₐ[ℚ] K => conjugateAdd σ q)).Finite ∧
                ∀ i, (detectorProjection i).comp q ∈ geometric)
    (v : I → A.points) :
    let x := fun i => A.extend K (v i)
    letI := powerTopology B e
    let C := componentIn (pointClosure (AddSubgroup.zmultiples x)
      (powerTranslate B e) (powerNeg B e)) (powerTranslate B e) (powerNeg B e)
    C ≠ ⊤ → HasQuasiProjection C (canonicalRows A K I) := by
  letI := powerTopology B e
  have hs := power_component_galois A B e hc v
  have ⟨hcl, hcon⟩ := closed_connected_component
    (AddSubgroup.zmultiples (fun i => A.extend K (v i))) (powerTranslate B e) (powerNeg B e)
  refine fun hp => ?_
  obtain ⟨n, q, hn, hi, hr, hf, hq⟩ := hpolar _ hcl hcon hp
  exact projectionOrbit_split _ _ geometric q n hn hi hr hs hf hq hstable
    (canonicalRows_descent A K I geometric geometricEnd hgeom hdesc)

end Q484.Rank

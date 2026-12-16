import Q484.AddGauss.Receiving
import Q484.AddGauss.Chart


open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Filter Topology

open scoped CategoryTheory.MonObj
namespace Q484.AddGauss
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem ambient_gauss (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord c ∘ e) 0)
    (V : E.total.left.Opens)
    (haff : IsAffineOpen V) {σ : Type} [Fintype σ] (X : σ → Γ(E.total.left,V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (B : ℝ) (hB : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ (T : E.ambientPoints L) (hT : T.toMul.left (⊥ : PrimeSpectrum L) ∈ V),
      (∀ j, ‖ambientEval V T.toMul hT (X j)‖ ≤ B) →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
        (T + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ V,
      ∀ j, ∃ b : (Fin n → ℕ) → L, (∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ B) ∧
        ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
        Summable (fun m => ‖b m * ∏ k, z k ^ m k‖) ∧
        ambientEval V (T + e z).toMul (hm z hz) (X j) =
          ∑' m, b m * ∏ k, z k ^ m k := by
  classical
  by_cases h : ∃ y : E.ambientPoints L, y.toMul.left (⊥ : PrimeSpectrum L) ∈ V
  · obtain ⟨y,hy⟩ := h
    let D : RegularChart (ambientBase E.total L) (ambientBasePoint y.toMul) σ :=
      ⟨baseOpen L V, (baseOpen_mem L V y.toMul).mpr hy, baseCoords L V X⟩
    obtain ⟨r,hr,H⟩ := receiving_gauss p L E c hc e he he0 ha hd han D
      (baseOpen_affine L V haff) (fun _ => B) (fun _ => hB)
      (baseCoords_surjective L V X haff gen)
    refine ⟨r,hr,?_⟩
    intro T hT hx
    have hm := (baseOpen_mem L V T.toMul).mpr hT
    obtain ⟨mem,series⟩ := H T hm (fun j =>
      (congrArg norm (baseCoords_eval L V X T.toMul hT hm j)).le.trans (hx j))
    refine ⟨fun z hz => (baseOpen_mem L V (T + e z).toMul).mp (mem z hz),fun j => ?_⟩
    obtain ⟨b,hb',hs⟩ := series j
    refine ⟨b,hb',fun z hz => ⟨(hs z hz).1,?_⟩⟩
    exact (baseCoords_eval L V X (T + e z).toMul
      ((baseOpen_mem L V _).mp (mem z hz)) (mem z hz) j).symm.trans (hs z hz).2
  · exact ⟨1,zero_lt_one,fun T hT => (h ⟨T,hT⟩).elim⟩

end
end Q484.AddGauss

import Q484.Mixed.MixedComparisonFailure
import Q484.Mixed.MarkedRows
import Q484.Mixed.MarkedEquation
import Q484.Mixed.AbelianDisk
import Q484.Mixed.TorusRows
import Q484.Main.LocalDivisions

open CategoryTheory Filter Topology NormedSpace
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Mixed
open Q484.Geometry Q484.Readout
attribute [local instance] VectorExtension.ambientTopology

set_option maxHeartbeats 1200000 in
theorem comparison_rows {K L T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    {Ω : Type} [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (hi : ∃ i : K, i ^ 2 = -1)
    (R : E.points) (dense : DenseRange (fun m : ℤ =>
      pointSupport A.variety (m • E.project (fieldSource K) R).toMul))
    {p : ℕ} [hp : Fact p.Prime] [CompleteSpace L]
    [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    {d : ℕ} (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (l : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C l)
    (expA : (Fin d → L) → E.ambientPoints L)
    (he : ContinuousAt expA 0) (h0 : expA 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), expA (z.1 + z.2) = expA z.1 + expA z.2)
    (hder : HasFDerivAt (E.ambientCoord C ∘ expA) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : AnalyticAt L (E.ambientCoord C ∘ expA) 0)
    (u : Kˣ) (hu : (u : K) = p) (a : T → Kˣ)
    (hind : independentModP u a) (logp : Kˣ →* Multiplicative L)
    (hl : NormalizedLog p (algebraMap K L) logp)
    (f : MvPolynomial (Fin d ⊕ T) ℚ) (hf : f ≠ 0)
    (hz : MvPolynomial.aeval (Sum.elim (l R) (fun i => (logp (a i)).toAdd)) f = 0)
    [Nonempty (Fin d ⊕ T)] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (ex : Y →+ fieldRows E.total ℂ) (onto : Function.Surjective ex)
    (basis : Module.Basis (Fin d) ℤ ex.ker)
    (comparison : (ℂ ⊗[ℤ] ex.ker) ≃ₗ[ℂ] Y)
    (inc : ∀ x : ex.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : Y))
    (co : Y ≃ₗ[ℂ] (Fin d → ℂ))
    (W : Set (Fin d → L)) (hw : W ∈ 𝓝 0) (V : Set L) (hv : V ∈ 𝓝 0) :
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ t : L, ‖t‖ ≤ 1 → t • l M.1 ∈ W) ∧
      (∀ i, (logp (M.2.toMul i)).toAdd ∈ V) ∧
      (∀ N : ℕ, ¬ p ∣ N → ∃ z : vectorPoints E T L,
        N • z = vectorMarked E T M ∧ ∀ j : ℕ,
        (j • z).1 = expA (((j : L) / (N : L)) • l M.1) ∧
        ∀ i, ((j • z).2.toMul i : L) =
          exp (((j : L) / (N : L)) * (logp (M.2.toMul i)).toAdd)) ∧
      ∃ r : MvPolynomial (Fin d ⊕ T) ℚ, r ≠ 0 ∧
        MvPolynomial.aeval (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) r = 0 ∧
      ∀ (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q) →
        Q484.Division.milneMarkedField (A := A) Ω (E.project _ M.1) S →
      (∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (T : Finset ℕ),
        Q484.Division.fwDifferentBound K F T) →
      ∀ c₀ : ℕ, 0 < c₀ → SchemeRemond E T M c₀ Ω →
      SelectedComparison (L := Ω) E T (Fin d) M ex basis co r p := by
  obtain ⟨e,k,hE,hK,v,M,hm,den,hb,hi₁,hmu,hw₁,hu₁,rows,r,hr,hz₁⟩ :=
    marked_rows E milne R dense C good l hn expA he h0 ha hder han u hu a hind logp hl f hf hz W hw V hv
  refine ⟨e,k,hE,hK,v,M,hm,den,hb,hi₁,hmu,hw₁,hu₁,rows,r,hr,hz₁,?_⟩
  intro S hS hgood hFW c₀ hc₀ cd
  exact mixed_mark_selection E T (Fin d) milne hi hc₀ M den ⊥ (Subgroup.zpowers u)
    (fun i => a i ^ e) (fun i => u ^ v i) hb hi₁ k hK hmu S hS hgood hFW cd
    ex onto basis comparison inc co r hr hp.out

end Q484.Mixed


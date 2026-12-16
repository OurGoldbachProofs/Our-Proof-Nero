import Q484.Division.Level
import Q484.Division.Rows
import Q484.Division.Projection
import Q484.Geometry.Milne

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    {A : AbelianVariety K} {Idx V C : Type} [Fintype Idx]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup C]

theorem level_family (E : VectorExtension A) (R : E.points) (N : ℕ → ℕ)
    (hN : ∀ᶠ r in atTop, 0 < N r) (hMilne : A.MilneFiniteFlat)
    (k : fieldRows E.total Ω →+ C) (kinj : Function.Injective k)
    (alg : ∀ n : ℕ, 0 < n → ∀ c : C, n • c = 0 → ∃ b, k b = c)
    (e : (Idx → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C) (onto : Function.Surjective exp)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) :
    ∃ L : ℕ → IntermediateField K Ω,
      (∀ r, FiniteDimensional K (L r)) ∧ (∀ r, Normal K (L r)) ∧
      (∀ᶠ r in atTop, 0 < N r ∧
        (∀ b : fieldRows E.total Ω, N r • b = 0 → ∃ a, towerPoints K (L r) Ω E.total a = b) ∧
        (∀ c : C, N r • c = 0 → ∃ b, k b = c)) ∧
      (∀ᶠ r in atTop, ∃ q : fieldRows E.total (L r),
        N r • towerPoints K (L r) Ω E.total q = restrictPoints E.total (fieldPointArrow K Ω) R) ∧
      (∀ᶠ r in atTop, ∀ z : Ω, z ^ N r = 1 → z ∈ L r) ∧
      (∀ᶠ r in atTop, Module.finrank K (L r) ≤
        N r ^ (Fintype.card Idx ^ 2 + Fintype.card Idx + 1)) ∧
      (∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        N r • Q = restrictPoints E.total (fieldPointArrow K Ω) R ∧ L r = levelField (N r) Q ∧
        (L r).fixingSubgroup = divStabilizer K Ω (N r) Q) := by
  classical
  let m (r : ℕ) := max (N r) 1
  have hm (r : ℕ) : 0 < m r := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have heq : ∀ᶠ r in atTop, m r = N r :=
    hN.mono fun _ hr => max_eq_left hr
  let P := restrictPoints E.total (fieldPointArrow K Ω) R
  have hq (r : ℕ) : ∃ Q : fieldRows E.total Ω, m r • Q = P :=
    total_nsmul_surjective E (fieldSpecMap K Ω) (hm r)
      (A.milne_surjective_over Ω hMilne (m r) (hm r)) P
  choose Q hQ using hq
  let L (r : ℕ) := levelField (m r) (Q r)
  have facts (r : ℕ) : FiniteDimensional K (L r) ∧ Normal K (L r) ∧
      Module.finrank K (L r) ≤ m r ^ (Fintype.card Idx ^ 2 + Fintype.card Idx + 1) ∧
      (L r).fixingSubgroup = divStabilizer K Ω (m r) (Q r) := by
    letI : NeZero (m r) := ⟨(hm r).ne'⟩
    obtain ⟨label, _, hs, _, _⟩ := periodLabels_uniform (m r)
      (AddMonoidHom.id (fieldRows E.total Ω)) (fun _ _ h => h) (fun b _ => ⟨b, rfl⟩)
      k kinj (alg _ (hm r)) e exp onto ker
    have ht (v : Idx → ZMod (m r)) : m r • label v = 0 := by
      rw [← map_nsmul]
      have hv : m r • v = 0 := by
        funext i
        rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
      rw [hv, map_zero]
    have hfix (σ : Ω ≃ₐ[K] Ω) : σ • (m r • Q r) = m r • Q r := by
      rw [hQ]
      exact smul_extendPoints σ R
    obtain ⟨hf, hn, he, hd⟩ := level_finite_normal (Q r) hfix label hs ht
    exact ⟨hf, hn, hd, he⟩
  refine ⟨L, fun r => (facts r).1, fun r => (facts r).2.1, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [heq] with r hr
    rw [← hr]
    exact ⟨hm r, torsion_descends_to_level (m r) (Q r), alg _ (hm r)⟩
  · filter_upwards [heq] with r hr
    obtain ⟨q, h⟩ := division_descends_to_level (m r) (Q r)
    refine ⟨q, ?_⟩
    rw [← hr]
    exact (congrArg (fun x => m r • x) h).trans (hQ r)
  · filter_upwards [heq] with r hr
    rw [← hr]
    exact roots_in_level (m r) (Q r)
  · filter_upwards [heq] with r hr
    rw [← hr]
    exact (facts r).2.2.1
  · filter_upwards [heq] with r hr
    rw [← hr]
    exact ⟨Q r, hQ r, rfl, (facts r).2.2.2⟩

end Q484.Division




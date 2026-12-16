import Q484.Curve.StollGGK
import Q484.Geometry.Statement

namespace Q484.Curve
open Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski

/-- GGK, Publ. Math. IHES 143 (2026), pp. 189–190, Thm 1.1 and (1.1).
The degree predicate records which degree functions come from ample
line bundles. Rank is measured inside the ambient rationalization. -/
def GGKUniform
    (ample : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
      (B : AbelianVariety k), (Set B.points → ℕ) → Prop)
    (c : ℕ → ℕ → ℝ) : Prop :=
  (∀ g d, 0 < c g d) ∧
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (B : AbelianVariety k)
    (deg : Set B.points → ℕ), ample k B deg →
    ∀ Z : Set B.points, IsClosed Z → IsIrreducible Z →
    ∀ Δ : AddSubgroup B.points,
      FiniteDimensional ℚ (Submodule.span ℚ (rationalTensor B.points '' (Δ : Set B.points))) →
      ∃ (N : ℕ) (z : Fin N → B.points) (H : Fin N → AddSubgroup B.points),
        (N : ℝ) ≤ c (finrank k (lieSpace B.variety B.origin)) (deg Z) ^
          (1 + finrank ℚ (Submodule.span ℚ (rationalTensor B.points '' (Δ : Set B.points)))) ∧
        (∀ i, IsClosed (H i : Set B.points) ∧ IsConnected (H i : Set B.points) ∧
          ∀ y, y - z i ∈ H i → y ∈ Z) ∧
        Z ∩ (Δ : Set B.points) =
          ⋃ i, {y : B.points | y - z i ∈ H i} ∩ (Δ : Set B.points)

set_option maxHeartbeats 1000000 in
theorem stoll_apply_uniform_ggk
    {ample : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
      (B : AbelianVariety k), (Set B.points → ℕ) → Prop}
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform ample c)
    {k K A X V I : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K]
    [AddCommGroup A] [AddCommGroup V] [Module K V]
    [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace A]
    (B : AbelianVariety k) [T1Space B.points]
    (deg : Set B.points → ℕ) (pol : ample k B deg)
    (Γ : AddSubgroup A) (L : A →+ V) (f : X → A) (q : A →+ B.points)
    (hf : Continuous f) (hq : Continuous q) (surj : Function.Surjective q)
    (closed : IsClosed (Set.range (q ∘ f)))
    (curve : ∀ S : Set X, IsClosed S → S ≠ Set.univ → S.Finite)
    (dim : ∃ S : Set B.points, IsClosed S ∧ S ≠ Set.univ ∧ S.Infinite)
    (generate : ∀ H : AddSubgroup A, IsClosed (H : Set A) →
      (∀ x y, f x - f y ∈ H) → H = ⊤)
    (v : B.points → I → k) (nonzero : ∀ y, v y ≠ 0)
    (separate : ∀ y z, ∀ a : k, v z = a • v y → y = z)
    (pullDegree homRank : ℕ)
    (divisor : ∀ l : (I → k) →ₗ[k] k, (∃ x, l (v (q (f x))) ≠ 0) →
      ∃ D : X →₀ ℕ, (∀ x, D x ≠ 0 ↔ l (v (q (f x))) = 0) ∧
        ∑ x ∈ D.support, D x = pullDegree)
    (finite : FiniteDimensional ℚ (Submodule.span ℚ
      (rationalTensor B.points '' (q '' logPreimage Γ L K))))
    (rank : finrank ℚ (Submodule.span ℚ (rationalTensor B.points '' (q '' logPreimage Γ L K)))
      ≤ homRank) :
    (commonZeros Γ f L K).Finite ∧
    ((commonZeros Γ f L K).ncard : ℝ) ≤ pullDegree *
      (max 1 (c (finrank k (lieSpace B.variety B.origin)) (deg (Set.range (q ∘ f))))) ^
        (1 + homRank) := by
  classical
  have tr (z : B.points) : Continuous (fun y : B.points => y - z) := by
    simpa only [sub_eq_add_neg, add_comm] using pointTranslation_continuous B.variety (-z)
  have irr : IsIrreducible (Set.range (q ∘ f)) := by
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ X).image (q ∘ f) (hq.comp hf).continuousOn)
  refine stoll_apply_ggk Γ L f q hf hq surj curve dim generate tr v nonzero separate
    pullDegree homRank divisor _ (le_max_left _ _) ?_ finite rank
  intro Δ hΔ
  obtain ⟨N,z,H,count,cosets,cover⟩ := ggk.2 k B deg pol _ closed irr Δ hΔ
  have trivialH (i : Fin N) : H i = ⊥ :=
    stoll_coset_trivial f q hf hq surj curve dim generate (z i) (H i)
      (cosets i).1 (cosets i).2.1 (tr (z i)) (cosets i).2.2
  refine ⟨Finset.univ.image z, fun _ => ⊥, ?_, ?_, ?_⟩
  · have hN : (Finset.univ.image z).card ≤ N := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := z))
    exact (Nat.cast_le.mpr hN).trans (count.trans
      (pow_le_pow_left₀ (ggk.1 _ _).le (le_max_right _ _) _))
  · intro y hy
    rw [cover] at hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    have hm : y - z i ∈ H i := hi.1
    rw [trivialH] at hm
    exact ⟨z i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hm⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    simpa only [trivialH i] using cosets i

end Q484.Curve

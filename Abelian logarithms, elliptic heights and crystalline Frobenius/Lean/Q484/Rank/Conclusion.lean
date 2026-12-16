import Q484.Rank.LocalRank
import Q484.Rank.IntegralRank
import Q484.Geometry.Density

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace

/-- §11, in a local log chart. Density is deduced from a quasi-projection
onto the identity component and faithfulness on rationalized geometric
points. The map rat takes rational points into the rationalized group. -/
theorem waldschmidt_log_rank
    {D M ι ρ K G T : Type*} [DivisionRing D] [Algebra ℚ D]
    [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
    [FiniteDimensional ℚ M] [Fintype ι] [Fintype ρ]
    [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)]
    [AddCommGroup G] [AddCommGroup T] [TopologicalSpace T]
    [IsTopologicalAddGroup T] [CompactSpace T]
    (b : Basis ι D M) (A : D → Matrix ρ ρ ℚ)
    (hA : ∀ (d : D) (v : ρ → ℚ) (r : ρ),
      (d • v) r = ∑ s, A d r s * v s)
    (L : M →ₗ[ℚ] (ρ → K))
    (hL : ∀ (d : D) (v : M) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (A d r s) * L v s)
    {P V : Type*} [DecidableEq ι] [AddCommGroup P] [CharZero D]
    [AddCommGroup V] [Module D V]
    [TopologicalSpace (ι → P)] [NoetherianSpace (ι → P)]
    (tr : ∀ a : ι → P, Continuous (fun x : ι → P => a + x))
    (inv : Continuous (fun x : ι → P => -x)) (x : ι → P)
    (r : P →+ V) (j : M →ₗ[D] V) (hj : Function.Injective j) (hb : ∀ i, r (x i) = j (b i))
    (maps : AddSubgroup ((ι → P) →+ P))
    (hproj : ∀ i, detectorProjection i ∈ maps)
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : P => n • z))
    (components : ∀ f ∈ maps, ∀ i, ∃ d : D,
      (rowComponent f i ≠ 0 → d ≠ 0) ∧ ∀ z, r (rowComponent f i z) = d • r z)
    (hsplit : let B := componentIn (pointClosure (AddSubgroup.zmultiples x) tr inv) tr inv
              B ≠ ⊤ → ∃ (n : ℕ) (e : (ι → P) →+ (ι → P)), 0 < n ∧
                (∀ i, (detectorProjection i).comp e ∈ maps) ∧
                (∀ y, e y ∈ B) ∧ (∀ y ∈ B, e y = n • y))
    (joint : Dense (AddSubgroup.zmultiples x : Set (ι → P)) →
      AlgebraicIndependent ℚ (fun z : ι × ρ => L (b z.1) z.2))
    (rat : G →+ M) (e : G →+ T) (log : T →+ (ρ → K))
    (hlog : Continuous log) (he : ∀ x, log (e x) = L (rat x))
    (Γ : AddSubgroup G) (U : AddSubgroup T) (hU : IsOpen (U : Set T))
    {n : ℕ} (v : Fin n → Γ)
    (hind : LinearIndependent ℚ (fun i => rat (v i : G)))
    (hgen : ∀ x : Γ, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ Submodule.span ℤ (Set.range v)) :
    finrank K (Submodule.span K
      (log '' (closure ((Γ.map e : AddSubgroup T) : Set T) ∩ (U : Set T)))) =
      min (Fintype.card ρ) (finrank ℤ Γ) := by
  have hi : LinearIndependent D (fun i => r (x i)) := by
    simp only [hb]
    exact b.linearIndependent.map' j (LinearMap.ker_eq_bot.mpr hj)
  have hx := joint (dense_of_independent tr inv x r hi maps hproj hsurj components hsplit)
  rw [← integral_finrank_eq Γ rat v hind hgen]
  exact local_log_dimension b A hA L hL hx rat e log hlog he Γ U hU v hind hgen

end Q484.Rank

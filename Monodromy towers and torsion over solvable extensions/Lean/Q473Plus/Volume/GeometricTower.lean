import Q473Plus.Volume.StageGeometry
open NormedSpace Set Filter LieAlgebra Topology
namespace Q473Plus.Volume
open Q473Plus.Cad
inductive GeometricTower (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (T : ℕ → Subgroup G) (P : ℕ → ℝ → Prop) : Prop where
  | betti [CompactSpace G] [SecondCountableTopology G] [ZeroDimensionalSpace G]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] [SecondCountableTopology ℚ_[p]]
    {A L V : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]
  [LieRing V] [LieAlgebra ℚ_[p] V] [IsSemisimple ℚ_[p] V] [Module.Finite ℚ_[p] V]

(ρ : G →* Aˣ) (he : Topology.IsEmbedding (fun g => (ρ g : A)))
    (hr : 0 < (expSeries ℚ_[p] A).radius)
    (H : Subgroup G) 
    (eq : (⋂ j, (T j : Set G)) = (H : Set G))
    (u : V →ₗ[ℚ_[p]] A) (br : ∀ x y, u ⁅x,y⁆ = u x * u y - u y * u x)
    (range : LinearMap.range u = curveSpace ℚ_[p] ρ ⊤)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤)
    (dense : Dense {g : G | ∃ a : L ≃ₗ⁅ℚ⁆ L, ∀ x, f (a x) = adjointMatrix ρ g (f x)})
    (models : ∀ᶠ b in atTop,
      (∀ n (g : T b), g.val ∈ retainedKernel ρ f (rationalCore p ρ H f hbr span) →
        ∀ q : T b ⧸ (T (b+n)).comap (T b).subtype, g • q = q) →
      ∃ v, StageGeometry (p := p) T b ρ (rationalCore p ρ H f hbr span) f v ∧
        ∀ᶠ j in atTop, P (b+j) (v j)) : GeometricTower p T P

theorem GeometricTower.positive {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {T : ℕ → Subgroup G} {P : ℕ → ℝ → Prop}
    (h : GeometricTower p T P) (op : ∀ j, IsOpen (T j : Set G)) (anti : Antitone T)
    (growth : Tendsto (fun j => (T j).index) atTop atTop) :
    ∃ j v, 0 < v ∧ P j v := by
  cases h with
  | betti ρ he hr H eq u br range f hbr span dense models =>
    obtain ⟨b,st,build⟩ := ((geometry_boundary ρ he hr H T op anti eq u br range f hbr span
      growth dense).and models).exists
    obtain ⟨v,geo,prop⟩ := build st.1
    obtain ⟨j,pos,hj⟩ := ((eventually_lt_of_lt_liminf
      (st.2 v geo).toBoundary.positive).and prop).exists
    exact ⟨b+j,v j,by simpa using pos,hj⟩
end Q473Plus.Volume

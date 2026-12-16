import Q473Plus.Exact.OrbitDepthSpectrum
import Q473Plus.Exact.OrbitAction
import Q473Plus.Exact.OrbitLift
import Q473Plus.Exact.CoordinateBox
namespace Q473Plus.Exact
open Filter Topology Q473Plus.Lie Q473Plus.Cad NormedSpace
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime]
    {V G S I J : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [Module.IsTorsionFree ℤ_[p] V]
    [ContinuousSMul ℤ_[p] V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Finite S]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
    [Module ℤ_[p] A] [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [TotallyDisconnectedSpace Aˣ] [IsScalarTower ℤ_[p] ℚ_[p] A] [IsUltrametricDist A]

variable {W R : Type*} [LieRing W] [LieAlgebra ℚ_[p] W] [LieAlgebra.IsSemisimple ℚ_[p] W]
    [Fintype R] [DecidableEq R] [Finite I] [FiniteDimensional ℚ_[p] V] [FiniteDimensional ℚ_[p] A]

theorem coordinateSpectrum {K T : Type*} [Finite K] [Nonempty K]
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (cb : Continuous fun x : V × V => b x.1 x.2)
    (D : (I → ℚ_[p]) → Module.End ℤ_[p] V)
    (cd : Continuous fun x : (I → ℚ_[p]) × V => D x.1 x.2)
    (zero : ∀ x, D 0 x = 0) (unit : ∀ x, D 1 x = x)
    (act : ∀ a c x, D a (D c x) = D (a*c) x)
    (hom : ∀ a x y, b (D a x) (D a y) = D a (D a (b x y)))
    (c : V →ₗ[ℚ_[p]] I → K → ℚ_[p]) (inj : Function.Injective c)
    (nonzero : ∀ i, ∃ x j, c x i j ≠ 0)
    (diag : ∀ a i j x, c (D a x) i j = a i * c x i j)
    (L : ℕ → Submodule ℤ_[p] V) (fg : ∀ n, (L n).FG)

    (full : ∀ n, Submodule.span ℚ_[p] (L n : Set V) = ⊤)
    (hr : 0 < (expSeries ℚ_[p] A).radius)
    (ι : V →ₗ[ℚ_[p]] A) (hi : IsEmbedding ι)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B (ι x) (ι y) = ι (b x y))
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A)
    (small : ∀ x ∈ P, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ P, matrixLog hr (exp x) = x)
    (series : ∀ x ∈ P, ∀ y ∈ P, ∃ (w t : A) (f : J → A),
      exp x * exp y = exp (x+y+w) ∧ (2 : ℤ_[p]) • t = B x y ∧
      HasSum f (w-t) ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i))
    (comm : ∀ x ∈ P, ∀ y ∈ P, ∃ (w : A) (f : T → A),
      exp x * exp y * exp (-x) * exp (-y) = exp (B x y + w) ∧
      HasSum f w ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i))
    (H : ℕ → Subgroup Aˣ) (dec : Antitone H) (closed : ∀ n, IsClosed (H n : Set Aˣ))
    (shrink : ∀ W ∈ 𝓝 (1 : Aˣ), ∀ᶠ n in atTop, (H n : Set Aˣ) ⊆ W)
    (right : ∀ g ∈ H 0, exp (matrixLog hr g.val) = g.val)
    (bound : ∀ g ∈ H 0, matrixLog hr g.val ∈ P)
    (span : ∀ n, Submodule.span ℤ_[p] ((fun g : Aˣ => matrixLog hr g.val) ''
      (H n : Set Aˣ)) = (L n).map (ι.restrictScalars ℤ_[p]))
    (step : ∀ n, H (n+1) = (⁅H n,H n⁆ : Subgroup Aˣ).topologicalClosure)
    (E : W ≃ₗ[ℚ_[p]] V)
    (lie : ∀ x y, ι (E ⁅x,y⁆) = ι (E x) * ι (E y) - ι (E y) * ι (E x))
    (Q : Submodule ℤ_[p] V) (op : (Q : Set V) ∈ 𝓝 (0 : V))
    (e : (R → ℤ_[p]) ≃L[ℤ_[p]] Q) (dim : Module.finrank ℚ_[p] V = Fintype.card R)
    (detect : ∀ F : LieIdeal ℚ_[p] W, IsAtom F → ∃ i, ∀ x ∈ Fᶜ, ∀ j, c (E x) i j = 0)
    (integral : ∀ (g : H 0) x y, (∀ i j, ‖c x i j‖ ≤ 1) →
      ι y = g.val.val * ι x * (g.val⁻¹).val → y ∈ Q)
    (equiv : ∀ (g : H 0) a x y, ι y = g.val.val * ι x * (g.val⁻¹).val →
      ι (D a y) = g.val.val * ι (D a x) * (g.val⁻¹).val)
    : ∃ (d : ℕ → I → ℤ) (q : ℕ), 0 < q ∧ (∀ᶠ n in atTop,
        (L (n+q)).map (D fun i => ((p : ℚ_[p]) ^ d (n+q) i)⁻¹) =
        (L n).map (D fun i => ((p : ℚ_[p]) ^ d n i)⁻¹)) ∧
      ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
        ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  classical
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite K
  obtain ⟨X,logX,sp⟩ := orbitLift ι hi.injective (H 0 : Set Aˣ)
    (fun g => matrixLog hr g.val) (L 0) (span 0) (full 0)
  obtain ⟨action,ad⟩ := orbitAction ι (H 0) X
    (fun g => by rw [logX]; exact small _ (bound g.val g.property))
    (fun g => by rw [logX]; exact right g.val g.property) sp
  obtain ⟨C,hc,box⟩ := coordinateBox c inj
  have ct (i : I) (j : K) : Continuous (fun x => c x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp c.continuous_of_finiteDimensional)
  let S : Set V := C ∩ {x | ∀ i j, ‖c x i j‖ ≤ 1}
  have hs : IsCompact S := by
    apply hc.inter_right
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (ct i j).norm continuous_const
  exact orbitDepthSpectrum b cb D cd zero unit act hom (fun i j x => c x i j) diag L fg ct
    (by intros; simp) (fun n => activeCoordinates c nonzero _ (full n)) S hs
    (fun x hx => ⟨box x hx,hx⟩) hr ι hi B br jac P small left series comm H dec closed
    shrink right bound span step E lie X logX sp action ad Q op e dim detect
    (fun g x hx => integral g x _ hx.2 (ad g x))
    (fun g a x => hi.injective ((ad g (D a x)).trans (equiv g a x _ (ad g x)).symm))

end Q473Plus.Exact

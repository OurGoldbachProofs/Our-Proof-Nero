import Q473Plus.Exact.CoordinateDepth
import Q473Plus.Exact.ClosedMatrixSpectrum
import Q473Plus.Surface.ClosedExp
import Q473Plus.Exact.CompactMatrixSpectrum
import Q473Plus.Exact.ScaleBack
import Q473Plus.Exact.CompactStates
import Q473Plus.Exact.MatrixGroupSpectrum
import Q473Plus.Exact.EmbeddedChart
import Q473Plus.Exact.GeneratedChart
import Q473Plus.Exact.UniformTower
import Q473Plus.Exact.Powerful
import Q473Plus.Exact.Normalized
import Q473Plus.Exact.Primitive
import Q473Plus.Exact.ProductWords

namespace Q473Plus.Exact
open Filter Topology Q473Plus.Lie Q473Plus.Cad NormedSpace
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime]
    {V G S I J : Type*} [AddCommGroup V] [Module ℤ_[p] V] [Module.IsTorsionFree ℤ_[p] V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [ContinuousSMul ℤ_[p] V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Finite S]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
    [Module ℤ_[p] A] [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [TotallyDisconnectedSpace Aˣ]

theorem shrinkingSpectrum {K T : Type*} [Finite K] [Nonempty K]
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (cb : Continuous fun x : V × V => b x.1 x.2)
    (D : (I → ℚ_[p]) → Module.End ℤ_[p] V)
    (cd : Continuous fun x : (I → ℚ_[p]) × V => D x.1 x.2)
    (zero : ∀ x, D 0 x = 0) (unit : ∀ x, D 1 x = x)
    (act : ∀ a c x, D a (D c x) = D (a*c) x)
    (hom : ∀ a x y, b (D a x) (D a y) = D a (D a (b x y)))
    (coord : I → K → V → ℚ_[p])
    (diag : ∀ a i j x, coord i j (D a x) = a i * coord i j x)
    (L : ℕ → Submodule ℤ_[p] V) (fg : ∀ n, (L n).FG)
    (shrink : ∀ W ∈ 𝓝 (0 : V), ∀ᶠ n in atTop, (L n : Set V) ⊆ W)
    (cont : ∀ i j, Continuous (coord i j)) (cz : ∀ i j, coord i j 0 = 0)
    (active : ∀ n i, ∃ x ∈ L n, ∃ j, coord i j x ≠ 0)
    (C : Set V) (hc : IsCompact C) (box : ∀ x, (∀ i j, ‖coord i j x‖ ≤ 1) → x ∈ C)
    (U : Submodule ℤ_[p] V) (hu : (U : Set V) ∈ 𝓝 (0 : V))
    (hu' : (scaled (p : ℤ_[p]) 12 U : Set V) ∈ 𝓝 (0 : V))
    (lower : ∀ (M : Submodule ℤ_[p] V), (∃ n a, M = (L n).map (D a)) →
      (∀ x ∈ M, ∀ i j, ‖coord i j x‖ ≤ 1) →
      (∀ i, ∃ x ∈ M, ∃ j, ‖coord i j x‖ = 1) → U ≤ M)
    (hr : 0 < (expSeries ℚ_[p] A).radius)
    (ι : V →ₗ[ℤ_[p]] A) (hi : Function.Injective ι)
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
    (right : ∀ g ∈ H 0, exp (matrixLog hr g.val) = g.val)
    (bound : ∀ g ∈ H 0, matrixLog hr g.val ∈ P)
    (span : ∀ n, Submodule.span ℤ_[p] ((fun g : Aˣ => matrixLog hr g.val) ''
      (H n : Set Aˣ)) = (L n).map ι)
    (step : ∀ n, H (n+1) = (⁅H n,H n⁆ : Subgroup Aˣ).topologicalClosure)
    : ∃ (d : ℕ → I → ℤ) (q : ℕ), 0 < q ∧ (∀ᶠ n in atTop,
        (L (n+q)).map (D fun i => ((p : ℚ_[p]) ^ d (n+q) i)⁻¹) =
        (L n).map (D fun i => ((p : ℚ_[p]) ^ d n i)⁻¹)) ∧
      ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
        ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  obtain ⟨d,upper,hit,diverge⟩ := coordinateDepth (fun n => (L n : Set V))
    (fun n => Submodule.isCompact_of_fg (fg n)) shrink coord cont cz active
  refine ⟨d,closedMatrixSpectrum b cb D cd zero unit act hom coord diag L fg d upper hit
    C hc box U hu hu' ?_ diverge hr ι hi B br jac P small left series comm H dec closed
    right bound span step⟩
  intro n
  have law := scaleBack D unit act coord diag (L n) (d n) (upper n) (hit n)
  exact lower _ ⟨n,_,rfl⟩ law.2.1 law.2.2

end Q473Plus.Exact

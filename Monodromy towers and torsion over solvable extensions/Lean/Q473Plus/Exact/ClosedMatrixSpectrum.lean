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

theorem closedMatrixSpectrum {K T : Type*}
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (cb : Continuous fun x : V × V => b x.1 x.2)
    (D : (I → ℚ_[p]) → Module.End ℤ_[p] V)
    (cd : Continuous fun x : (I → ℚ_[p]) × V => D x.1 x.2)
    (zero : ∀ x, D 0 x = 0) (unit : ∀ x, D 1 x = x)
    (act : ∀ a c x, D a (D c x) = D (a*c) x)
    (hom : ∀ a x y, b (D a x) (D a y) = D a (D a (b x y)))
    (coord : I → K → V → ℚ_[p])
    (diag : ∀ a i j x, coord i j (D a x) = a i * coord i j x)
    (L : ℕ → Submodule ℤ_[p] V) (fg : ∀ n, (L n).FG)
    (d : ℕ → I → ℤ)
    (upper : ∀ n, ∀ x ∈ L n, ∀ i j, ‖coord i j x‖ ≤ ‖(p : ℚ_[p]) ^ d n i‖)
    (hit : ∀ n i, ∃ x ∈ L n, ∃ j, ‖coord i j x‖ = ‖(p : ℚ_[p]) ^ d n i‖)
    (C : Set V) (hc : IsCompact C) (box : ∀ x, (∀ i j, ‖coord i j x‖ ≤ 1) → x ∈ C)
    (U : Submodule ℤ_[p] V) (hu : (U : Set V) ∈ 𝓝 (0 : V))
    (hu' : (scaled (p : ℤ_[p]) 12 U : Set V) ∈ 𝓝 (0 : V))
    (lower : ∀ n, U ≤ (L n).map (D fun i => ((p : ℚ_[p]) ^ d n i)⁻¹))
    (diverge : ∀ i (c : ℚ), ∃ k, ∀ n ≥ k, c < (d n i : ℚ))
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
    : ∃ q : ℕ, 0 < q ∧ (∀ᶠ n in atTop,
        (L (n+q)).map (D fun i => ((p : ℚ_[p]) ^ d (n+q) i)⁻¹) =
        (L n).map (D fun i => ((p : ℚ_[p]) ^ d n i)⁻¹)) ∧
      ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
        ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  let F := fun n => (L n).map (D fun i => ((p : ℚ_[p]) ^ d n i)⁻¹)
  have law (n : ℕ) := scaleBack D unit act coord diag (L n) (d n) (upper n) (hit n)
  have inner (n : ℕ) : (scaled (p : ℤ_[p]) 12 (F n) : Set V) ∈ 𝓝 (0 : V) :=
    Filter.mem_of_superset hu' (Submodule.map_mono (lower n))
  exact compactMatrixSpectrum b cb D cd zero unit act hom F C hc
    (fun n x hx => box x ((law n).2.1 x hx)) U hu lower
    (fun n => (fg n).map _) inner coord diag (fun n => (law n).2.1)
    (fun n => (law n).2.2) d diverge hr ι hi B br jac P small left series H dec closed
    right bound L span step (fun n => (law n).1)
    (Q473Plus.Surface.closed_exp_step hr B jac P small left series comm)

end Q473Plus.Exact

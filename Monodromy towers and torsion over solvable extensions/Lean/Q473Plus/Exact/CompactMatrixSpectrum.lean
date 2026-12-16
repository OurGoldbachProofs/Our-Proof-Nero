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

theorem compactMatrixSpectrum {K : Type*}
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (cb : Continuous fun x : V × V => b x.1 x.2)
    (D : (I → ℚ_[p]) → Module.End ℤ_[p] V)
    (cd : Continuous fun x : (I → ℚ_[p]) × V => D x.1 x.2)
    (zero : ∀ x, D 0 x = 0) (unit : ∀ x, D 1 x = x)
    (act : ∀ a c x, D a (D c x) = D (a*c) x)
    (hom : ∀ a x y, b (D a x) (D a y) = D a (D a (b x y)))
    (F : ℕ → Submodule ℤ_[p] V)
    (C : Set V) (hc : IsCompact C) (upper : ∀ n, (F n : Set V) ⊆ C)
    (U : Set V) (hu : U ∈ 𝓝 (0 : V)) (lower : ∀ n, U ⊆ (F n : Set V))
    (fg : ∀ s, (F s).FG)
    (inner : ∀ s, (scaled (p : ℤ_[p]) 12 (F s) : Set V) ∈ 𝓝 (0 : V))
    (coord : I → K → V → ℚ_[p])
    (diag : ∀ a i j x, coord i j (D a x) = a i * coord i j x)
    (integral : ∀ s x, x ∈ F s → ∀ i j, ‖coord i j x‖ ≤ 1)
    (primitive : ∀ s i, ∃ x ∈ F s, ∃ j, ‖coord i j x‖ = 1)
    (d : ℕ → I → ℤ)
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
    (H : ℕ → Subgroup Aˣ) (dec : Antitone H) (closed : ∀ n, IsClosed (H n : Set Aˣ))
    (right : ∀ g ∈ H 0, exp (matrixLog hr g.val) = g.val)
    (bound : ∀ g ∈ H 0, matrixLog hr g.val ∈ P)
    (L : ℕ → Submodule ℤ_[p] V)
    (span : ∀ n, Submodule.span ℤ_[p] ((fun g : Aˣ => matrixLog hr g.val) ''
      (H n : Set Aˣ)) = (L n).map ι)
    (step : ∀ n, H (n+1) = (⁅H n,H n⁆ : Subgroup Aˣ).topologicalClosure)
    (form : ∀ n, L n = (F n).map (D fun i => (p : ℚ_[p]) ^ d n i))
    (gs : ∀ (U : Subgroup Aˣ) (M : Submodule ℤ_[p] A), M.FG → M ≤ P →
      (∀ x ∈ M, ∀ y ∈ M, B x y ∈ scaled (p : ℤ_[p]) 12 M) →
      (∀ g : Aˣ, g ∈ U ↔ ∃ x ∈ M, exp x = g.val) →
      (fun g : Aˣ => matrixLog hr g.val) ''
        ((⁅U,U⁆ : Subgroup Aˣ).topologicalClosure : Set Aˣ) = (bracketSpan B M : Set A)) :
    ∃ q : ℕ, 0 < q ∧ (∀ᶠ n in atTop, F (n+q) = F n) ∧
      ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
        ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  letI := compactStates F C hc upper U hu lower
  let u := fun n => (⟨F n,n,rfl⟩ : Set.range F)
  obtain ⟨q,hq,hper,hsl⟩ := matrixGroupSpectrum b cb D cd zero unit act hom
    (fun t : Set.range F => t.val) Subtype.val_injective
    (by rintro ⟨_,⟨n,rfl⟩⟩; exact fg n)
    (by rintro ⟨_,⟨n,rfl⟩⟩; exact inner n)
    coord diag
    (by rintro ⟨_,⟨n,rfl⟩⟩; exact integral n)
    (by rintro ⟨_,⟨n,rfl⟩⟩; exact primitive n)
    u d diverge hr ι hi B br jac P small left series H dec closed right bound L span step form gs
  exact ⟨q,hq,hper.mono (fun _ h => congrArg Subtype.val h),hsl⟩

end Q473Plus.Exact

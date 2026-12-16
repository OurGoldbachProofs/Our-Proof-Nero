import Q473Plus.Exact.CompactChart
import Q473Plus.Exact.MatrixPower
import Q473Plus.Exact.ProductModulo
import Q473Plus.Exact.MatrixExponential
import Q473Plus.Exact.GeneratedChart

namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]

open Q473Plus.Lie
variable [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
theorem matrixGenerated {I : Type*} (hr : 0 < (expSeries ℚ_[p] A).radius)
    (M : Submodule ℤ_[p] A) (fg : M.FG)
    (small : ∀ x ∈ M, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ M, matrixLog hr (exp x) = x)
    (b : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (power : ∀ x ∈ M, ∀ y ∈ M, b x y ∈ scaled (p : ℤ_[p]) 12 M)
    (series : ∀ x ∈ M, ∀ y ∈ M, ∃ (w t : A) (f : I → A),
      exp x * exp y = exp (x+y+w) ∧ (2 : ℤ_[p]) • t = b x y ∧
      HasSum f (w-t) ∧ ∀ i, higherWord b p M 0 (f i))
    (top : ∀ U : Subgroup Aˣ, (∀ g : Aˣ, g ∈ U ↔ ∃ x ∈ M, exp x = g.val) →
      CompactSpace U ∧ ZeroDimensionalSpace U)
    (H : Subgroup Aˣ) (closed : IsClosed (H : Set Aˣ))
    (right : ∀ g ∈ H, exp (matrixLog hr g.val) = g.val)
    (span : Submodule.span ℤ_[p] ((fun g : Aˣ => matrixLog hr g.val) '' (H : Set Aˣ)) = M) :
    ∀ g : Aˣ, g ∈ H ↔ ∃ x ∈ M, exp x = g.val := by
  have bch : ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M, exp x * exp y = exp (x+y+(p : ℤ_[p]) • z) := by
    intro x hx y hy
    obtain ⟨w,t,f,he,half,sum,words⟩ := series x hx y hy
    obtain ⟨z,hz,ez⟩ := productModulo b M fg jac power x y w t hx hy half f sum words
    exact ⟨z,hz,by rw [ez,he]⟩
  obtain ⟨U,mem,e,eq,neg,pow,add⟩ := expSubgroup hr M small left bch
  obtain ⟨comp,dim⟩ := top U mem
  have inc : H ≤ U := by
    intro g hg
    refine (mem g).mpr ⟨_,?_,right g hg⟩
    rw [← span]
    exact Submodule.subset_span ⟨g,hg,rfl⟩
  have lim := matrixPower (p := p) U (by
    intro g
    obtain ⟨x,hx,he⟩ := (mem g.val).mp g.property
    exact ⟨x,small x hx,he⟩)
  have h := compactChart _ U H lim inc closed M span e eq neg pow add
  rw [h]
  exact mem

end Q473Plus.Exact

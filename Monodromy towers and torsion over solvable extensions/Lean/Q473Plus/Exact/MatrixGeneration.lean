import Q473Plus.Exact.MatrixExponential
import Q473Plus.Exact.GeneratedChart

namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]

structure FiniteProjections (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] where
  compact : CompactSpace G
  K : ℕ → Type
  [group : ∀ j, Group (K j)]
  [finite : ∀ j, Finite (K j)]
  π : ∀ j, G →* K j
  hp : ∀ j, IsPGroup p (K j)
  hs : ∀ j, Function.Surjective (π j)
  hm : Antitone fun j => (π j).ker
  hc : ∀ j, IsClosed ((π j).ker : Set G)
  hsep : ∀ x, (∀ j, π j x = 1) → x = 1

theorem matrixGeneration (hr : 0 < (expSeries ℚ_[p] A).radius)
    (M : Submodule ℤ_[p] A)
    (small : ∀ x ∈ M, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ M, matrixLog hr (exp x) = x)
    (bch : ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M, exp x * exp y = exp (x+y+(p : ℤ_[p]) • z))
    (proj : ∀ U : Subgroup Aˣ, (∀ g : Aˣ, g ∈ U ↔ ∃ x ∈ M, exp x = g.val) →
      Nonempty (FiniteProjections p U))
    (H : Subgroup Aˣ) (closed : IsClosed (H : Set Aˣ))
    (right : ∀ g ∈ H, exp (matrixLog hr g.val) = g.val)
    (span : Submodule.span ℤ_[p] ((fun g : Aˣ => matrixLog hr g.val) '' (H : Set Aˣ)) = M) :
    ∀ g : Aˣ, g ∈ H ↔ ∃ x ∈ M, exp x = g.val := by
  obtain ⟨U,mem,e,eq,neg,pow,add⟩ := expSubgroup hr M small left bch
  obtain ⟨t⟩ := proj U mem
  have inc : H ≤ U := by
    intro g hg
    refine (mem g).mpr ⟨_,?_,right g hg⟩
    rw [← span]
    exact Submodule.subset_span ⟨g,hg,rfl⟩
  have c : IntegralChart p (fun g : Aˣ => matrixLog hr g.val) U M :=
    { compact := t.compact, K := t.K, group := t.group, finite := t.finite
      π := t.π, hp := t.hp, hs := t.hs, hm := t.hm, hc := t.hc, hsep := t.hsep
      e := e, eq := eq, neg := neg, pow := pow, add := add }
  have h := generatedChart _ U H inc closed M span c
  rw [h]
  exact mem

end Q473Plus.Exact

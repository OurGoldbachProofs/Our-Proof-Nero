import Q473Plus.Surface.BracketDerived
import Q473Plus.Surface.AdelicCenter
import Q473Plus.Exact.EmbeddedChart

namespace Q473Plus.Surface
open NormedSpace Q473Plus.Exact Q473Plus.Lie Q473Plus.Cad
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {A I : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [TotallyDisconnectedSpace Aˣ]

theorem larger_words {B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A} {M : Submodule ℤ_[p] A}
    {x y z : A} (hx : x ∈ M) (hy : y ∈ M)
    (word : higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 z) :
    higherWord B p M 0 z := by
  have le : Submodule.span ℤ_[p] {x,y} ≤ M := by
    apply Submodule.span_le.mpr
    intro a ha
    rcases (Set.mem_insert_iff.mp ha) with rfl | h
    · exact hx
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hy
  obtain ⟨a,ha,c,hc,zs,hzs,tail⟩ := word
  exact ⟨a,le ha,c,le hc,zs,fun w hw => le (hzs w hw),tail⟩

theorem exp_lattice (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A)
    (small : ∀ x ∈ P, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ P, matrixLog hr (exp x) = x)
    (series : ∀ x ∈ P, ∀ y ∈ P, ∃ (w t : A) (f : I → A),
      exp x * exp y = exp (x+y+w) ∧ (2 : ℤ_[p]) • t = B x y ∧
      HasSum f (w-t) ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i))
    (M : Submodule ℤ_[p] A) (fg : M.FG) (le : M ≤ P)
    (power : ∀ x ∈ M, ∀ y ∈ M, B x y ∈ scaled (p : ℤ_[p]) 12 M) :
    ∃ U : Subgroup Aˣ, IsClosed (U : Set Aˣ) ∧
      (∀ g : Aˣ, g ∈ U ↔ ∃ x ∈ M, exp x = g.val) ∧
      (fun g : Aˣ => matrixLog hr g.val) '' (U : Set Aˣ) = (M : Set A) := by
  have sm : ∀ x ∈ M, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius :=
    fun x hx => small x (le hx)
  obtain ⟨U,mem,e,logeq,_⟩ := expSubgroup hr M sm (fun x hx => left x (le hx)) (by
    intro x hx y hy
    obtain ⟨w,t,f,he,half,sum,words⟩ := series x (le hx) y (le hy)
    obtain ⟨z,hz,ez⟩ := productModulo B M fg jac power x y w t hx hy half f sum
      (fun i => larger_words hx hy (words i))
    exact ⟨z,hz,by rw [ez,he]⟩)
  have comp := (exponentialCompact M fg sm U mem).1
  refine ⟨U,(isCompact_iff_compactSpace.mpr comp).isClosed,mem,?_⟩
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    change matrixLog hr g.val ∈ M
    rw [← show (e ⟨g,hg⟩).val = matrixLog hr g.val from logeq ⟨g,hg⟩]
    exact (e ⟨g,hg⟩).property
  · intro hx
    obtain ⟨g,eq⟩ := e.surjective ⟨x,hx⟩
    exact ⟨g.val,g.property,(logeq g).symm.trans (congrArg Subtype.val eq)⟩

end Q473Plus.Surface

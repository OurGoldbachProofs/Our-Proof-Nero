import Q473Plus.Lie.ExpUnit
namespace Q473Plus.Lie
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A T M I : Type*} [Ring A] [Algebra ℤ_[p] A]
    [TopologicalSpace A] [CompactSpace A] [ContinuousSMul ℤ_[p] A]
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [AddCommGroup M] [Module ℤ_[p] M] [Fintype I]

theorem element_lift (ι : A →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : A, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n) (c : ℕ) (b : Module.Basis I ℤ_[p] M)
    (ρ σ : M →ₗ[ℤ_[p]] A)
    (close : ∀ i, ∃ z : A, σ (b i) - ρ (b i) = (p : ℤ_[p])^(n+c) • z)
    (g : Aˣ) (x : M) (X : A) (log : ρ x = (p : ℤ_[p])^c • X)
    (hx : ∃ a : A, X = (p : ℤ_[p])^2 • a) (ex : exp (ι X) = ι (g : A)) :
    ∃ u : Aˣ, (∃ a : A, (u : A)-1 = (p : ℤ_[p])^2 • a) ∧
      (∃ z : A, (u : A)-(g : A) = (p : ℤ_[p])^n • z) ∧
      ∃ Y : A, ι (u : A) = exp (ι Y) ∧ σ x = (p : ℤ_[p])^c • Y := by
  obtain ⟨Y,ey,dy⟩ := change_lattice (p : ℤ_[p]) c n b ρ σ close x X log
  have hy := small_shift (p : ℤ_[p]) hn X Y hx dy
  obtain ⟨u,eu,hu⟩ := exp_unit ι cont inj small Y hy
  refine ⟨u,hu,?_,Y,eu,ey⟩
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b',rfl⟩ := hy
  obtain ⟨z,hz⟩ := exp_difference ι cont n _ _
    ⟨(p : ℤ_[p]) • b',by rw [smul_smul,pow_two]⟩
    ⟨(p : ℤ_[p]) • a,by rw [smul_smul,pow_two]⟩ dy (small b') (small a)
  rw [← eu,ex,← map_sub] at hz
  exact ⟨z,inj hz⟩

end Q473Plus.Lie

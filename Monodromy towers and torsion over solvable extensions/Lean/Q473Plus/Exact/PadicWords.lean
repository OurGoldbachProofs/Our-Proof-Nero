import Q473Plus.Exact.WordSeries

namespace Q473Plus.Exact
open Q473Plus.Lie
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime]

theorem padicFactor (d : ℕ) (hd : 0 < d) :
    ∃ u : ℤ_[p]ˣ, (d : ℤ_[p]) = (p : ℤ_[p])^(multiplicity p d) * (u : ℤ_[p]) := by
  have ne : (d : ℤ_[p]) ≠ 0 := by exact_mod_cast hd.ne'
  have eq : (d : ℤ_[p]).valuation = multiplicity p d := by
    simp [PadicInt.valuation,Padic.valuation_natCast]
  exact ⟨PadicInt.unitCoeff ne,by rw [← eq,mul_comm]; exact PadicInt.unitCoeff_spec ne⟩

variable {V G : Type*} [AddCommGroup V] [Module ℤ_[p] V] [Module.IsTorsionFree ℤ_[p] V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [ContinuousSMul ℤ_[p] V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem padicDerivedFromWords {I : Type*}
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (L : Submodule ℤ_[p] V)
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (power : ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled (p : ℤ_[p]) 12 L)
    (log : G → V) (H : Subgroup G) (fg : L.FG)
    (hL : Submodule.span ℤ_[p] (log '' (H : Set G)) = L)
    (cont : Continuous log) (unit : log 1 = 0) (inv : ∀ x, log x⁻¹ = -log x)
    (prod : ∀ x y, log x ∈ layer b L 1 → log y ∈ layer b L 1 →
      log (x*y) - (log x + log y) ∈ layer b L 1)
    (comm : ∀ x ∈ H, ∀ y ∈ H, ∃ f : I → V,
      HasSum f (log ⁅x,y⁆ - b (log x) (log y)) ∧ ∀ i, higherWord b p L 0 (f i)) :
    Submodule.span ℤ_[p] (log '' ((⁅H,H⁆ : Subgroup G).topologicalClosure : Set G)) =
      layer b L 1 := by
  have fg' : (layer b L 1).FG := by
    have h := Submodule.FG.map₂ b fg fg
    rw [Submodule.map₂_eq_span_image2] at h
    exact h
  have fg'' : (scaled (p : ℤ_[p]) 1 (layer b L 1)).FG := fg'.map _
  have small : (p : ℤ_[p]) ∈ Ring.jacobson ℤ_[p] := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal,PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  have inject (k : ℕ) : Function.Injective fun z : V => (p : ℤ_[p])^k • z :=
    smul_right_injective V (pow_ne_zero _ (NeZero.ne _))
  exact derivedFromWords b p L jac power padicFactor inject log H hL small cont unit inv
    (Submodule.isCompact_of_fg fg').isClosed fg' (Submodule.isCompact_of_fg fg'').isClosed
    prod comm

end Q473Plus.Exact

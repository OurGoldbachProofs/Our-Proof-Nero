import Q473Plus.Exact.PadicWords

namespace Q473Plus.Exact
open Q473Plus.Lie

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    [Module.IsTorsionFree ℤ_[p] V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [T2Space V] [ContinuousSMul ℤ_[p] V]

theorem productWords {I : Type*}
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (L : Submodule ℤ_[p] V) (fg : L.FG)
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (power : ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled (p : ℤ_[p]) 12 L)
    (x y z t : V) (hx : x ∈ layer b L 1) (hy : y ∈ layer b L 1)
    (half : (2 : ℤ_[p]) • t = b x y) (f : I → V)
    (sum : HasSum f (z - t)) (words : ∀ i, higherWord b p L 0 (f i)) :
    z ∈ layer b L 1 := by
  have inject (k : ℕ) : Function.Injective fun v : V => (p : ℤ_[p])^k • v :=
    smul_right_injective V (pow_ne_zero _ (NeZero.ne _))
  have fg' : (layer b L 1).FG := by
    have h := Submodule.FG.map₂ b fg fg
    rw [Submodule.map₂_eq_span_image2] at h
    exact h
  have fg'' : (scaled (p : ℤ_[p]) 1 (layer b L 1)).FG := fg'.map _
  have err := wordSeries b p L jac power padicFactor inject 0 f _
    (Submodule.isCompact_of_fg fg'').isClosed sum words
  have sub : layer b L 1 ≤ L := by
    rw [layer]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,hv,w,hw,rfl⟩
    obtain ⟨u,hu,eq⟩ := power v hv w hw
    exact eq ▸ L.smul_mem ((p : ℤ_[p])^12) hu
  have bx : b x y ∈ scaled (p : ℤ_[p]) 12 (layer b L 1) :=
    bracket_action b L (p : ℤ_[p]) jac power (sub hx) hy
  have ht : t ∈ scaled (p : ℤ_[p]) 0 (layer b L 1) := by
    obtain ⟨u,hu⟩ := padicFactor (p := p) 2 (by decide)
    apply cancel_denominator (p : ℤ_[p]) _ u hu (inject _)
    have cost := (multiplicity_le_nat_log (p := p) 2).trans (Nat.log_le_self p 2)
    rw [Nat.cast_ofNat,half]
    exact scaled_anti _ _ (by omega) bx
  obtain ⟨v,hv,eq⟩ := ht
  obtain ⟨w,hw,eq'⟩ := err
  change (p : ℤ_[p])^0 • v = t at eq
  change (p : ℤ_[p])^(0+1) • w = z - t at eq'
  rw [pow_zero,one_smul] at eq
  have h : z - t ∈ layer b L 1 := eq' ▸ (layer b L 1).smul_mem _ hw
  exact ((layer b L 1).sub_mem_iff_left (eq ▸ hv)).mp h

end Q473Plus.Exact

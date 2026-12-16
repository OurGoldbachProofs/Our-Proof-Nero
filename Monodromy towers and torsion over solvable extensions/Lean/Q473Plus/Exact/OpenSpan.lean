import Q473Plus.Exact.FullOpen
namespace Q473Plus.Exact
open Filter Topology Module
variable {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [FiniteDimensional ℚ_[p] V]

theorem open_of_span (L : Submodule ℤ_[p] V)
    (full : Submodule.span ℚ_[p] (L : Set V) = ⊤) : IsOpen (L : Set V) := by
  classical
  let b := Module.finBasis ℚ_[p] V
  have clear (i : Fin (finrank ℚ_[p] V)) := clearLattice L (b i) (by rw [full]; trivial)
  choose n hn using clear
  let a (i : Fin (finrank ℚ_[p] V)) := (p : ℚ_[p]) ^ n i
  have small (i : Fin (finrank ℚ_[p] V)) :
      ∀ᶠ x in 𝓝 (0 : V), ‖b.repr x i / a i‖ ≤ 1 := by
    have c : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    have h := (c.div_const (a i)).norm.tendsto (0 : V)
    simp only [map_zero,zero_div,norm_zero] at h
    exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hx => le_of_lt hx
  apply L.toAddSubgroup.isOpen_of_mem_nhds (g := (0 : V))
  filter_upwards [eventually_all.mpr small] with x hx
  have each (i : Fin (finrank ℚ_[p] V)) : b.repr x i • b i ∈ L := by
    let u : ℤ_[p] := ⟨_,hx i⟩
    have h := L.smul_mem u (hn i)
    rw [← IsScalarTower.algebraMap_smul ℚ_[p] u] at h
    change (b.repr x i / a i) • (a i • b i) ∈ L at h
    have ne : a i ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    rwa [← mul_smul,div_mul_cancel₀ _ ne] at h
  have h : (∑ i, b.repr x i • b i) ∈ L := L.sum_mem (fun i _ => each i)
  rw [b.sum_repr] at h
  exact h
end Q473Plus.Exact

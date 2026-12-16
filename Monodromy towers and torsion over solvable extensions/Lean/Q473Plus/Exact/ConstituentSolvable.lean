import Q473Plus.Exact.ConstituentLattice
namespace Q473Plus.Exact
open Matrix Module
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
variable (W : Submodule ℚ_[p] (N → ℚ_[p])) (hw : stableUnder (rationalAction H) ⊤ W)
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))
set_option maxHeartbeats 800000
noncomputable abbrev residualImage (stable : stableUnder (rationalAction H) ⊤ W) :=
  H ⧸ latticeKernel (constituentAction H W stable) (constituentLattice W) 1
    (constituent_stable H W stable)

include hw in
theorem constituent_solvable [CompactSpace H] :
    (∀ g ∈ residualGroup H, ∀ x ∈ W, rationalAction H g x = x) ↔
      Group.IsSolvable (residualImage H W hw) := by
  have h := residual_solvable (constituentAction H W hw) (constituentLattice W)
    (constituent_stable H W hw) (constituent_continuous H W hw)
    (constituent_open W) (constituent_compact W)
  refine Iff.trans ?_ h
  constructor
  · intro fix g hg x _
    exact Subtype.ext (fix g hg x.val x.property)
  · intro fix g hg x hx
    let z : W := ⟨x,hx⟩
    have lim : Filter.Tendsto (fun n : ℕ => (p : ℚ_[p])^n • z) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).smul (tendsto_const_nhds (x := z))
    obtain ⟨n,hn⟩ := (lim.eventually ((constituent_open W).mem_nhds
      (constituentLattice W).zero_mem)).exists
    have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have mem := (Submodule.span ℚ_[p] (constituentLattice W : Set W)).smul_mem
      ((p : ℚ_[p])^n)⁻¹ (Submodule.subset_span hn)
    rw [inv_smul_smul₀ (pow_ne_zero n hp)] at mem
    exact congrArg Subtype.val (fix g hg z mem)
end Q473Plus.Exact

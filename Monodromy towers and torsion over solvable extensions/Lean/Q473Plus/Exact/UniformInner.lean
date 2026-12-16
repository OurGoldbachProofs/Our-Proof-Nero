import Q473Plus.Exact.InnerBall
import Q473Plus.Exact.QuotientPresentation
open Matrix Filter Topology
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace X] [CompactSpace X]

theorem uniform_inner (A : X → X → Matrix ι ι ℤ_[p])
    (cont : ∀ x, Continuous fun y => (A x y).det)
    (basis : ∀ x, (A x x).det ≠ 0)
    (L : ℕ → Submodule ℤ_[p] (ι → ℚ_[p]))
    (inc : ∀ᶠ n in atTop, ∃ y, ∀ x v, integralInclusion (A x y *ᵥ v) ∈ L n) :
    ∃ W : Submodule ℤ_[p] (ι → ℚ_[p]), (W : Set (ι → ℚ_[p])) ∈ 𝓝 0 ∧
      ∀ᶠ n in atTop, W ≤ L n := by
  obtain ⟨c,hc⟩ := innerBall A cont basis
  let W := Submodule.span ℤ_[p] (Set.range fun z : ι → ℤ_[p] =>
    integralInclusion ((p : ℤ_[p]) ^ c • z))
  refine ⟨W,?_,?_⟩
  · have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
    have hn : ∀ᶠ x : ι → ℚ_[p] in 𝓝 0, ∀ i, ‖x i / (p : ℚ_[p])^c‖ ≤ 1 := by
      apply eventually_all.mpr
      intro i
      have h : Continuous (fun x : ι → ℚ_[p] => ‖x i / (p : ℚ_[p])^c‖) := by fun_prop
      exact (h.continuousAt.eventually (gt_mem_nhds (show ‖(0 : ι → ℚ_[p]) i / (p : ℚ_[p])^c‖ < 1 by simp))).mono
        (fun _ h => le_of_lt h)
    filter_upwards [hn] with x hx
    apply Submodule.subset_span
    refine ⟨fun i => ⟨_,hx i⟩,?_⟩
    funext i
    let z : ℤ_[p] := ⟨_,hx i⟩
    change (((p : ℤ_[p])^c * z : ℤ_[p]) : ℚ_[p]) = x i
    rw [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast]
    exact mul_div_cancel₀ _ (pow_ne_zero c hp)
  · filter_upwards [inc] with n hn
    obtain ⟨y,hy⟩ := hn
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact hc y ((L n).comap integralInclusion) hy z
end Q473Plus.Exact

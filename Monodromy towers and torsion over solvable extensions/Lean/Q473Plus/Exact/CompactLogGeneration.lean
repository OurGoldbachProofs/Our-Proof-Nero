import Q473Plus.Exact.CompactGeneration
import Q473Plus.Exact.FrattiniLog

namespace Q473Plus.Exact
variable {G V : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [ZeroDimensionalSpace G]
    {p : ℕ} [Fact p.Prime] [AddCommGroup V] [Module ℤ_[p] V]

theorem compactLogGeneration (limit : ∀ x : G, Filter.Tendsto (fun n : ℕ => x^(p^n)) Filter.atTop (nhds 1))
    (H : Subgroup G) (hh : IsClosed (H : Set G))
    (log : G ≃ V) (neg : ∀ x, log x⁻¹ = - log x)
    (pow : ∀ x, log (x^p) = (p : ℤ_[p]) • log x)
    (add : ∀ g h, ∃ z : V, (p : ℤ_[p]) • z = log (g*h) - (log g + log h))
    (span : Submodule.span ℤ_[p] (log '' (H : Set G)) = ⊤) : H = ⊤ := by
  refine frattiniLog (p := p) ⊤ H le_top hh log ?_ (fun g _ h _ => add g h) ?_
  · intro J _ closed gen
    apply compactGeneration limit J closed
    intro x
    obtain ⟨y,hy,v,hv⟩ := gen x (Subgroup.mem_top x)
    obtain ⟨w,hw⟩ := add y⁻¹ x
    refine ⟨y,hy,log.symm (w-v),log.injective ?_⟩
    rw [pow,log.apply_symm_apply,smul_sub,hw,hv,neg]
    abel
  · intro g _
    rw [span]
    exact Submodule.mem_top

end Q473Plus.Exact


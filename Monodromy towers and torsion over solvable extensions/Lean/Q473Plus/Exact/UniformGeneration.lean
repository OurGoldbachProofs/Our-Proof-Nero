import Q473Plus.Exact.PrimePowerDense

namespace Q473Plus.Exact
variable {G V : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]
    {p : ℕ} [Fact p.Prime] [AddCommGroup V] [Module ℤ_[p] V]

theorem uniformGeneration (π : ∀ j, G →* K j)
    (hp : ∀ j, IsPGroup p (K j)) (hs : ∀ j, Function.Surjective (π j))
    (hm : Antitone fun j => (π j).ker)
    (hc : ∀ j, IsClosed ((π j).ker : Set G))
    (hsep : ∀ x, (∀ j, π j x = 1) → x = 1)
    (H : Subgroup G) (hh : IsClosed (H : Set G))
    (log : G ≃ V) (neg : ∀ x, log x⁻¹ = - log x)
    (pow : ∀ x, log (x^p) = (p : ℤ_[p]) • log x)
    (add : ∀ g h, ∃ z : V, (p : ℤ_[p]) • z = log (g*h) - (log g + log h))
    (span : Submodule.span ℤ_[p] (log '' (H : Set G)) = ⊤) : H = ⊤ := by
  refine frattiniLog (p := p) ⊤ H le_top hh log ?_ (fun g _ h _ => add g h) ?_
  · intro J _ closed gen
    apply primePowerDense π hp hs hm hc hsep J closed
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

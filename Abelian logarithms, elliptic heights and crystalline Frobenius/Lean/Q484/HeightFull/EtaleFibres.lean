import Q484.HeightFull.EtaleSplit

namespace Q484.Height
open IsLocalRing

variable {O Ω A V : Type} [CommRing O] [Field Ω] [AddCommGroup A] [AddCommGroup V]

/-- A finite étale coordinate ring for each fibre, with evaluation on
integral and geometric points compatible with the chosen embedding. -/
inductive EtaleFibres (ρ : O →+* Ω) (N : ℕ) (k : A →+ V) : Prop where
  | mk (data : ∀ a : A, ∃ (S : Type) (_ : CommRing S) (_ : Algebra O S)
      (_ : Algebra.Etale O S) (_ : Module.Finite O S),
      letI : Algebra O Ω := ρ.toAlgebra
      ∃ (integral : (S →ₐ[O] O) → A) (geo : (S →ₐ[O] Ω) ≃ {v : V // N • v = k a}),
        ∀ ψ : S →ₐ[O] O, k (integral ψ) = (geo ((Algebra.ofId O Ω).comp ψ)).val) :
    EtaleFibres ρ N k

theorem EtaleFibres.descend [HenselianLocalRing O] [IsSepClosed (ResidueField O)]
    [IsSepClosed Ω] {ρ : O →+* Ω} {N : ℕ} {k : A →+ V}
    (fibres : EtaleFibres ρ N k) (a : A) (v : V) (hv : N • v = k a) :
    ∃ b, k b = v := by
  cases fibres with
  | mk data =>
    obtain ⟨S,ring,alg,et,finite,h⟩ := data a
    letI : Algebra O Ω := ρ.toAlgebra
    obtain ⟨integral,geo,naturality⟩ := h
    obtain ⟨ψ,hψ⟩ := etale_point_split (geo.symm ⟨v,hv⟩)
    have e : (Algebra.ofId O Ω).comp ψ = geo.symm ⟨v,hv⟩ := by
      ext s
      exact hψ s
    exact ⟨integral ψ,by rw [naturality,e,Equiv.apply_symm_apply]⟩

end Q484.Height

import Q484.Readout.Basis
import Q484.Readout.Finite
import Q484.Readout.Residue
import Q484.Readout.Lift

namespace Q484.Readout

/-- L223–232 and L1304–1317. Choose a single basis at level N before
choosing the prime or the translation. The external Kummer orbit statement
is required only above the exceptional-prime threshold. -/
theorem periodGridShears {K L Ω : Type*} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K L]
    {A B C V I ι : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup V] [Module ℂ V]
    [DistribMulAction (L ≃ₐ[K] L) A] [DistribMulAction (Ω ≃ₐ[K] Ω) B]
    (N threshold : ℕ) [NeZero N]
    (j : A →+ B) (inj : Function.Injective j)
    (cover : ∀ b : B, N • b = 0 → ∃ a, j a = b)
    (k : B →+ C) (kinj : Function.Injective k)
    (algebraic : ∀ c : C, N • c = 0 → ∃ b, k b = c)
    (e : (ι → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C) (onto : Function.Surjective exp)
    (ker : ∀ z : ι → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (coord : A → I → L) (geom : B → I → Ω)
    (separates : Function.Injective geom)
    (base : ∀ a i, geom (j a) i = algebraMap L Ω (coord a i))
    (localAct : ∀ (τ : L ≃ₐ[K] L) a i, coord (τ • a) i = τ (coord a i))
    (globalAct : ∀ (σ : Ω ≃ₐ[K] Ω) b i, geom (σ • b) i = σ (geom b i))
    {Q : A} {R : B} (hQ : N • j Q = R) (hR : ∀ σ : Ω ≃ₐ[K] Ω, σ • R = R)
    {D W : Type*} [AddCommGroup D] [AddCommGroup W] [Module ℚ W]
    [DistribMulAction (Ω ≃ₐ[K] Ω) D]
    (π : B →+ D) (i : W →+ B) (hi : Function.Injective i)
    (hexact : ∀ x, π x = 0 → ∃ a, i a = x)
    (hequiv : ∀ (σ : Ω ≃ₐ[K] Ω) x, π (σ • x) = σ • π x)
    (horbit : ∀ ℓ : ℕ, ℓ.Prime → threshold ≤ ℓ → ℓ ∣ N →
      ∀ P : D, ℓ • P = π R → ∀ t : D, ℓ • t = 0 →
        ∃ σ : Ω ≃ₐ[K] Ω, (∀ y : D, N • y = 0 → σ • y = y) ∧ σ • P = P + t) :
    ∃ label : (ι → ZMod N) →+ A,
      (∀ v, k (j (label v)) = periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v) ∧
      Function.Injective label ∧ (∀ t : B, N • t = 0 → ∃ v, j (label v) = t) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], threshold ≤ ℓ → ∀ (hd : ℓ ∣ N) (u : ι → ZMod ℓ),
      ∃ τ : L ≃ₐ[K] L, ∃ v : ι → ZMod N,
      ∀ (x : ℕ) (w : ι → ZMod N) (S : ι → ι → ZMod N),
        τ • (x • Q + label w) = x • Q + label (w + x • v) ∧
        (∀ i, τ • label (S i) = label (S i)) ∧
        residueRow hd x (w + x • v) S = coordinateShear u (residueRow hd x w S) := by
  obtain ⟨label, hlabel, hs, hlinj, compat⟩ :=
    periodLabels_uniform N j inj cover k kinj algebraic e exp onto ker
  refine ⟨label, hlabel, hlinj, hs, ?_⟩
  intro ℓ _ hlarge hd u
  obtain ⟨small, hsmall, hb⟩ := compat ℓ hd
  have orbit := liftKummerOrbit π i hi hexact hequiv (NeZero.ne N) (NeZero.ne ℓ)
    hR (horbit ℓ Fact.out hlarge hd)
  obtain ⟨τ, v, red, _, rows⟩ := finiteShearRows hd j inj coord geom separates base
    localAct globalAct hQ hR label small hs hsmall hb orbit u
  refine ⟨τ, v, ?_⟩
  intro x w S
  exact ⟨(rows x w S).1, (rows x w S).2, residueRow_shear hd red x w S⟩

end Q484.Readout

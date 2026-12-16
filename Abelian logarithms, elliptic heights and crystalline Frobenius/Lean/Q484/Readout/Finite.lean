import Q484.Readout.Kummer
import Q484.Readout.Restrict

namespace Q484.Readout

/-- Lines 1304–1317. Bertrand's orbit input at ℓ yields a single
automorphism of the normal splitting field for each desired residue.
The same lifted translation is used for all points in the grid. -/
theorem finiteShearRows {K L Ω : Type*} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K L]
    {A B I ι : Type*} [AddCommGroup A] [AddCommGroup B]
    [DistribMulAction (L ≃ₐ[K] L) A] [DistribMulAction (Ω ≃ₐ[K] Ω) B]
    {N ℓ : ℕ} [NeZero N] (hd : ℓ ∣ N)
    (j : A →+ B) (inj : Function.Injective j)
    (coord : A → I → L) (geom : B → I → Ω)
    (separates : Function.Injective geom)
    (base : ∀ a i, geom (j a) i = algebraMap L Ω (coord a i))
    (localAct : ∀ (τ : L ≃ₐ[K] L) a i, coord (τ • a) i = τ (coord a i))
    (globalAct : ∀ (σ : Ω ≃ₐ[K] Ω) b i, geom (σ • b) i = σ (geom b i))
    {Q : A} {R : B} (hQ : N • j Q = R) (hR : ∀ σ : Ω ≃ₐ[K] Ω, σ • R = R)
    (label : (ι → ZMod N) →+ A) (smallLabel : (ι → ZMod ℓ) →+ B)
    (hsurj : ∀ t : B, N • t = 0 → ∃ v, j (label v) = t)
    (hinj : Function.Injective smallLabel)
    (hbasis : ∀ a : ι → ℕ, (N / ℓ) • j (label (fun i => (a i : ZMod N))) =
      smallLabel (fun i => (a i : ZMod ℓ)))
    (horbit : ∀ P : B, ℓ • P = R → ∀ t : B, ℓ • t = 0 →
      ∃ σ : Ω ≃ₐ[K] Ω, (∀ y : B, N • y = 0 → σ • y = y) ∧ σ • P = P + t) :
    ∀ u : ι → ZMod ℓ, ∃ τ : L ≃ₐ[K] L, ∃ v : ι → ZMod N,
      (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = u ∧
      (∀ t : A, N • t = 0 → τ • t = t) ∧
      ∀ (x : ℕ) (w : ι → ZMod N) (S : ι → ι → ZMod N),
        τ • (x • Q + label w) = x • Q + label (w + x • v) ∧
        ∀ i, τ • label (S i) = label (S i) := by
  intro u
  have ambient := kummer_label_reduction (G := Ω ≃ₐ[K] Ω) hd hQ hR
    (j.comp label) smallLabel hsurj hinj hbasis horbit
  obtain ⟨τ, fixed, v, shift, red⟩ := restrictShearWitnesses (K := K) N Q label
    (fun v i => ZMod.castHom hd (ZMod ℓ) (v i)) j inj coord geom separates base
    localAct globalAct ambient u
  exact ⟨τ, v, red, fixed, kummer_row_action τ Q label fixed shift⟩

end Q484.Readout

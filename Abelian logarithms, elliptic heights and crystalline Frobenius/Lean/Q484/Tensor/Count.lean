import Mathlib

namespace Q484.Tensor

-- Section 2.1, lines 209–226. The first entry of a code is the
-- cyclotomic character, whereas the first entry of a row is j.
abbrev MarkedCode (N n : ℕ) :=
  ZMod N × (Fin n → ZMod N) × (Fin n → Fin n → ZMod N)

def markedRelabel {N n : ℕ} (c x : MarkedCode N n) : MarkedCode N n :=
  (x.1, fun i => x.1 * c.2.1 i + ∑ j, c.2.2 i j * x.2.1 j,
    fun i k => ∑ j, c.2.2 i j * x.2.2 j k)

theorem markedCodeCard (N n : ℕ) [NeZero N] :
    Fintype.card (MarkedCode N n) = N ^ (1 + n + n*n) := by
  simp only [MarkedCode, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, pow_add, pow_mul, pow_one, mul_assoc]

theorem markedRelabelCount (N n : ℕ) [NeZero N] {Y : Type*}
    (project : MarkedCode N n → Y) :
    Nat.card (Set.range (fun c : MarkedCode N n => project ∘ markedRelabel c)) ≤
      N ^ (1 + n + n*n) := by
  let f := fun c : MarkedCode N n => project ∘ markedRelabel c
  rw [← markedCodeCard N n, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization f)
    Set.rangeFactorization_surjective

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

-- The coordinate index includes the chart and coordinate number.
-- The action equations and generation are the geometric inputs.
theorem markedActionInjective {N n : ℕ} {I : Type*}
    (row : MarkedCode N n → I → K) (ζ : ZMod N → K)
    (generate : Algebra.adjoin F
      (Set.range ζ ∪ Set.range (fun p : MarkedCode N n × I => row p.1 p.2)) = ⊤)
    (code : (K ≃ₐ[F] K) → MarkedCode N n)
    (hc : ∀ σ : K ≃ₐ[F] K, ∀ t, σ (ζ t) = ζ ((code σ).1 * t))
    (hr : ∀ σ : K ≃ₐ[F] K, ∀ x i, σ (row x i) = row (markedRelabel (code σ) x) i) :
    Function.Injective code := by
  intro σ τ he
  ext x
  have hx : x ∈ Algebra.adjoin F
      (Set.range ζ ∪ Set.range (fun p : MarkedCode N n × I => row p.1 p.2)) := by
    rw [generate]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨t, rfl⟩ | ⟨⟨u, i⟩, rfl⟩
    · rw [hc, hc, he]
    · change σ (row u i) = τ (row u i)
      rw [hr, hr, he]
  | algebraMap r => rw [σ.commutes, τ.commutes]
  | add x y _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | mul x y _ _ h₁ h₂ => rw [map_mul, map_mul, h₁, h₂]

theorem markedDegreeBound [FiniteDimensional F K] [IsGalois F K]
    {N n : ℕ} [NeZero N] (code : (K ≃ₐ[F] K) → MarkedCode N n)
    (hinj : Function.Injective code) :
    Module.finrank F K ≤ N ^ (1 + n + n*n) := by
  rw [← IsGalois.card_aut_eq_finrank F K, ← markedCodeCard N n,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective code hinj

end Q484.Tensor

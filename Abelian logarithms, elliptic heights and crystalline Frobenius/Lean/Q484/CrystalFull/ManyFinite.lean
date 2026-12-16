import Q484.CrystalFull.ManyIdeal
import Q484.JointCrystal.StabilityPrimes

namespace Q484.CrystalFull
open MvPolynomial Q484.Crystal Q484.JointCrystal
noncomputable section

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- A separate integral action is required only for the one anchor word
chosen for each factor. The prime sets may depend on that factor. -/
structure ManyFiniteData (σ : Type) [DecidableEq σ]
    (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) (z : σ → Fin 5 → ℤ) where
  I : Type
  [fin : Fintype I]
  J : Type
  D : Type
  X : Submodule ℂ (I → ℂ)
  F : Frame ℂ
  hF : F.det ≠ 0
  h : ℕ
  column : (σ → Frame ℂ) → I → ℂ
  initial : column (fun _ => F) ∈ X
  readout : (I → ℂ) →ₗ[ℂ] ℂ
  killed : ∀ y ∈ X, readout y = 0
  read : ∀ A, readout (column A) =
    F.det ^ h * aeval (manyEntries Empty.elim (fun i => F⁻¹ * A i)) p
  v : J → I → ℤ
  a : D → I → ℤ
  T : σ → I → I → ℤ
  S : σ → Finset ℕ
  prime : ∀ i, ∀ r ∈ S i, Nat.Prime r
  gen : X = Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ)))
  eqs : ∀ y, y ∈ X ↔ ∀ d, ∑ i, (a d i : ℂ) * y i = 0
  action : ∀ A s, column (Function.update A s (A s * fiveShears (fun j => (z s j : ℂ)))) =
    fun i => ∑ l, (T s i l : ℂ) * column A l
  stable : ∀ s, ∀ r ∈ S s, ∀ j, ∃ c : J →₀ ZMod r, ∀ i,
    (∑ l, (T s i l : ZMod r) * (v j l : ZMod r)) =
      ∑ t ∈ c.support, c t * (v t i : ZMod r)
  small : ∀ s d j, |∑ i, a d i * (∑ l, T s i l * v j l)| < (2 : ℤ) ^ (S s).card

attribute [instance] ManyFiniteData.fin

theorem ManyFiniteData.vanish {p : MvPolynomial (Empty ⊕ Slots σ) ℚ}
    {z : σ → Fin 5 → ℤ} (M : ManyFiniteData σ p z) :
    aeval (manyEntries (Empty.elim : Empty → ℂ)
      (fun s => fiveShears (fun j => (z s j : ℂ)))) p = 0 := by
  let B : σ → Frame ℂ := fun s => fiveShears (fun j => (z s j : ℂ))
  have step (A : σ → Frame ℂ) (ha : M.column A ∈ M.X) (i : σ) :
      M.column (Function.update A i (A i * B i)) ∈ M.X := by
    rw [show B i = fiveShears (fun j => (z i j : ℂ)) from rfl, M.action]
    exact stable_of_many_primes (M.S i) (M.prime i) M.X M.v M.a (M.T i)
      M.gen M.eqs (M.stable i) (M.small i) _ ha
  have patch (s : Finset σ) :
      M.column (fun i => if i ∈ s then M.F * B i else M.F) ∈ M.X := by
    induction s using Finset.induction_on with
    | empty => simpa using M.initial
    | @insert i s hi ih =>
      have h := step _ ih i
      rw [if_neg hi] at h
      have e : (fun j => if j ∈ insert i s then M.F * B j else M.F) =
          Function.update (fun j => if j ∈ s then M.F * B j else M.F) i (M.F * B i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · simp [hj, Function.update_of_ne]
      rw [e]
      exact h
  have ht : M.column (fun i => M.F * B i) ∈ M.X := by simpa using patch Finset.univ
  have h := M.killed _ ht
  rw [M.read, show (fun i => M.F⁻¹ * (M.F * B i)) = B from
    funext fun i => readingFrame M.F (B i) M.hF] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ M.hF)

theorem many_kernel_of_finite {K : Type} [Field K] [CharZero K]
    (L : Type) [Field L] [CharZero L] [Algebra L K]
    [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
    (B : σ → Frame K) (hB : ∀ i, (B i).det = 1)
    (data : ∀ p : MvPolynomial (Empty ⊕ Slots σ) ℚ,
      aeval (manyEntries Empty.elim B) p = 0 →
      ∀ z : σ → Fin 5 → ℤ, Nonempty (ManyFiniteData σ p z))
    (p : MvPolynomial (Slots σ) L) :
    aeval (entries B) p = 0 ↔ p ∈ Ideal.span (Set.range (manyDet (σ := σ) L)) := by
  apply many_kernel hB
  apply many_standard
  apply many_independent L
  intro q n z hn hq
  obtain ⟨M⟩ := data q hq z
  rw [show (fun i => (n i : ℂ)) = (Empty.elim : Empty → ℂ) from
    funext fun i => i.elim] at hn
  exact hn M.vanish

end
end Q484.CrystalFull

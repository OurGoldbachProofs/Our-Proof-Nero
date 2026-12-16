import Q484.Compression.PhaseScalar
import Q484.Compression.AbsorbPhase
import Q484.Compression.IdentityPhase

noncomputable section
namespace Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 2048

variable {σ Λ D τ A : Type*} [Fintype σ] [DecidableEq σ] [Fintype A]
    [Fintype τ] [DecidableEq τ] {N : ℕ} [NeZero N]
    (H : AddSubgroup (τ → ZMod N)) [Fintype H]

theorem phase_witness (full : Finset σ) (j₀ : ↥full) (e : Λ ≃ D × H)
    (x : A → ℤ) (v : A → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : A → σ → ℂ) (d : A → (↥full → D) → ℂ) (δ : A → ↥full → τ → ℤ)
    (z : ↥full → ((τ → ℤ) →+ ℂ))
    (hb : ∀ a l, (v a l).2 = b a)
    (hd : ∀ a l, Complex.exp (v a l).1 =
      d a (fun j => (e (l j)).1) * ∏ j, gridLabel H (δ a j) (e (l j)).2)
    (hz : ∀ a (j : ↥full), b a j.val = z j (δ a j)) :
    let u := ∑ a, (x a : ℂ) • v a
    let r := fun i => ∑ a, (x a : ℂ) * b a i
    let c := fun p => absorbPhase j₀ (∏ a, d a p ^ x a) (fun _ => 1)
    let t := fun j => ∑ a, x a • δ a j
    (∀ l, (u l).2 = phaseCoordinates (identitySelections σ) (identityMatrix σ) r) ∧
    (∀ l, Complex.exp (u l).1 =
      ∏ j, c (fun j => (e (l j)).1) j * gridLabel H (t j) (e (l j)).2) ∧
    (∀ j : ↥full, phaseCoordinates (identitySelections σ) (identityMatrix σ) r j.val =
      z j (t j)) := by
  intro u r c t
  rw [identity_phase]
  refine ⟨?_,?_,?_⟩
  · intro l
    funext i
    simp only [u, r, Finset.sum_apply, Prod.snd_sum, Prod.smul_snd, hb, Pi.smul_apply, smul_eq_mul]
  · intro l
    simp only [u, Finset.sum_apply, Prod.fst_sum]
    unfold c
    rw [absorbPhase_prod]
    simp only [one_mul]
    exact phase_scalar H δ x (fun j => (e (l j)).2) (fun a => d a (fun j => (e (l j)).1))
      (fun a => (v a l).1) (fun a => hd a l)
  · intro j
    simp only [r, t, hz, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul]

end Q484.Compression


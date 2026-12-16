import Q484.Compression.AbsorbPhase
import Q484.Compression.DualGrid

namespace Q484.Compression

variable {J A D τ : Type*} [Fintype J] [DecidableEq J] [Fintype A] [Fintype τ]
    {N : ℕ} [NeZero N]

theorem atom_weight_norm (j₀ : J) (scalar : A → ℂ) (x : A → ℤ)
    (δ : A → J → τ → ℤ) (rep : J → D → τ → ZMod N) (p : J → D)
    (hs : ∀ a, (scalar a).re = 0) (j : J) :
    let d := fun a => Complex.exp (scalar a) *
      ∏ i, gridCharacter (fun k => (δ a i k : ZMod N)) (rep i (p i))
    ‖absorbPhase j₀ (∏ a, d a ^ x a) (fun _ => 1) j‖ ≤ 1 := by
  intro d
  have hd (a : A) : ‖d a‖ = 1 := by
    simp [d, norm_mul, Complex.norm_exp, hs, norm_prod, AddChar.norm_apply]
  have hw : ‖∏ a, d a ^ x a‖ ≤ 1 := by
    simp [norm_prod, norm_zpow, hd]
  simpa only [mul_one] using
    absorbPhase_norm j₀ _ (fun _ => 1) hw le_rfl (C := 1) (fun _ => by simp) j

end Q484.Compression


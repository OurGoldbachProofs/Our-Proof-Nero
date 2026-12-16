import Q484.Criterion.SelectedJets
namespace Q484.Readout
open Filter
variable {n L : ℕ}
def nodeInput (F : Type) [Field F] (a : Fin n → ℤ) (x : Option (Fin n → Fin L)) : Fin n → F :=
  Option.elim x (fun i => (a i : F)) (fun y i => ((y i).val : F))

theorem nodeInput_map {F : Type} [Field F] (ψ : F →+* ℂ) (a : Fin n → ℤ)
    (x : Option (Fin n → Fin L)) :
    ψ ∘ nodeInput F a x = Q484.Criterion.gridPoint a x := by
  funext i
  cases x <;> simp [nodeInput, Q484.Criterion.gridPoint]

theorem nodeInput_bound (a : Fin n → ℤ) (D : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, L ≤ m^D → ∀ x : Option (Fin n → Fin L),
      ‖Q484.Criterion.gridPoint a x‖ ≤ (m:ℝ)^(D+1) := by
  obtain ⟨b,hb⟩ := exists_nat_gt ‖fun i => (a i : ℂ)‖
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 1] with m hmb hm1
  intro L hL x
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  cases x with
  | none =>
    exact hb.le.trans ((Nat.cast_le.mpr hmb).trans
      (by simpa using pow_le_pow_right₀ h (show 1 ≤ D+1 by omega)))
  | some x =>
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖((x i).val : ℂ)‖ ≤ _
    rw [Complex.norm_natCast]
    exact le_trans (by exact_mod_cast ((x i).isLt.le.trans hL) :
      ((x i).val : ℝ) ≤ (m : ℝ)^D) (pow_le_pow_right₀ h (Nat.le_succ D))
end Q484.Readout

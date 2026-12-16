import Q473Plus.Elliptic.Unipotent

noncomputable section
namespace Q473Plus.Elliptic
open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem unipotent_det (x : Triple ℚ_[p]) (hx : matrix x * matrix x = 0)
    (c : ℚ_[p]) : (1 + c • matrix x).det = 1 := by
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ_[p] => A 0 0) hx
  simp [matrix] at h
  rw [Matrix.det_fin_two]
  simp [matrix]
  linear_combination -c^2 * h

def coordinates (A : Matrix (Fin 2) (Fin 2) ℚ_[p]) : Triple ℚ_[p] :=
  (A 0 0,A 0 1,A 1 0)

def logCoordinates (A : Matrix (Fin 2) (Fin 2) ℚ_[p]) : Triple ℚ_[p] :=
  coordinates (∑' n : ℕ, ((-1 : ℚ_[p])^n / (n+1 : ℚ_[p])) • ((A-1)^(n+1)))

theorem unipotent_log (x : Triple ℚ_[p]) (hx : matrix x * matrix x = 0)
    (c : ℚ_[p]) : logCoordinates (1 + c • matrix x) = c • x := by
  have sq : (c • matrix x)^2 = 0 := by
    rw [pow_two,smul_mul_assoc,mul_smul_comm,hx,smul_zero,smul_zero]
  unfold logCoordinates
  rw [add_sub_cancel_left,tsum_eq_single 0]
  · ext <;> simp [coordinates,matrix]
  · intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [show m.succ + 1 = 2 + m by omega,pow_add,sq,zero_mul,smul_zero]

variable {G : Type*} [Group G]

theorem principalLogFull (B D : ℕ → Subgroup G) (e n : ℕ) (hn : 0 < n)
    (start : B n ≤ D 0)
    (lombardo : ∀ k, 0 < k → B (2*k + 2*e) ≤ ⁅B k,B k⁆)
    (derived : ∀ j, ⁅D j,D j⁆ ≤ D (j+1))
    (ρ : G → Matrix (Fin 2) (Fin 2) ℚ_[p])
    (principal : ∀ k : ℕ, 0 < k → ∀ X : Matrix (Fin 2) (Fin 2) ℚ_[p],
      (∀ i j, ‖X i j‖ ≤ 1) → (1 + (p : ℚ_[p])^k • X).det = 1 →
      ∃ g ∈ B k, ρ g = 1 + (p : ℚ_[p])^k • X)
    (j : ℕ) :
    Submodule.span ℚ_[p] (Submodule.span ℤ_[p] ((logCoordinates ∘ ρ) '' (D j : Set G)) :
      Set (Triple ℚ_[p])) = ⊤ := by
  apply fullLogSpan B D e n hn start lombardo derived ρ
  · intro k hk x hx ha hb hc
    apply principal k hk _ _ (unipotent_det x hx _)
    intro i l
    fin_cases i <;> fin_cases l <;> simp [matrix,ha,hb,hc]
  · intro g k _ x hx he
    rw [Function.comp_apply,he,unipotent_log x hx]

end Q473Plus.Elliptic

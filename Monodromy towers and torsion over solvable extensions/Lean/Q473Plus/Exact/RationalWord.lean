import Q473Plus.Exact.WordSeries

namespace Q473Plus.Exact
open Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A] [Module ℚ_[p] A]
  [Module ℤ_[p] A]

theorem rationalWord (b : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (L : Submodule ℤ_[p] A) (S : Submodule ℚ_[p] A) (le : ∀ x ∈ L, x ∈ S)
    (lie : ∀ x ∈ S, ∀ y ∈ S, b x y ∈ S)
    (D : Submodule ℚ_[p] A) (incl : ∀ x ∈ S, ∀ y ∈ S, b x y ∈ D)
    (z : A) (term : higherWord b p L 0 z) : z ∈ D := by
  obtain ⟨x,hx,y,hy,zs,hzs,m,j,k,d,hj,hdeg,hk,hkj,h,hd,t⟩ := term
  have pp : 0 < (m.map Nat.factorial).prod := by
    clear hj hd
    induction m with
    | nil => simp
    | cons n m ih => exact Nat.mul_pos (Nat.factorial_pos n) ih
  have pos : 0 < d := by rw [hd]; positivity
  have mem (u : List A) (hu : ∀ a ∈ u, a ∈ L) :
      nested b x y u ∈ S ∧ nested b x y u ∈ D := by
    induction u with
    | nil => exact ⟨lie _ (le _ hx) _ (le _ hy),incl _ (le _ hx) _ (le _ hy)⟩
    | cons a u ih =>
      have ha := le _ (hu a (by simp))
      have hb := (ih (fun v hv => hu v (List.mem_cons_of_mem _ hv))).1
      exact ⟨lie _ ha _ hb,incl _ ha _ hb⟩
  have dz : (d : ℚ_[p]) • z ∈ D := by
    have eq (n : ℕ) : (n : ℚ_[p]) • z = (n : ℤ_[p]) • z := by
      induction n with
      | zero => simp
      | succ n ih => simp only [Nat.cast_succ,add_smul,one_smul,ih]
    rw [eq,t,pow_zero,one_smul]
    exact (mem zs hzs).2
  have ne : (d : ℚ_[p]) ≠ 0 := by exact_mod_cast pos.ne'
  simpa only [inv_smul_smul₀ ne] using D.smul_mem (d : ℚ_[p])⁻¹ dz

end Q473Plus.Exact

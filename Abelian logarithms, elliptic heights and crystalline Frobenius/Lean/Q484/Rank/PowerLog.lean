import Q484.Geometry.Statement

namespace Q484.Rank
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj

private theorem power_coord_limit {P F I : Type} [AddCommGroup P]
    [NontriviallyNormedField F] [CharZero F] [Fintype I]
    {p : ℕ} {t : P → I → F} {x : P} {v : I → F}
    (h : ParameterLimit (K := F) p t x v) (i : I) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m →
      Tendsto (fun k : ℕ => ((p : F)^k)⁻¹ * t ((p^k) • ((m*n) • x)) i)
        atTop (𝓝 ((m*n) • v i)) := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, hn, fun m hm => tendsto_pi_nhds.mp (h m hm) i⟩

theorem power_log_coords (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [NontriviallyNormedField E] [CharZero E]
    [NormedAlgebra ℚ_[p] E] [Algebra K E]
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ι₁ ρ : Type} [Fintype ρ] (D : A.parameters ρ)
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p]))
    (hnorm : ∀ x : A.points, ParameterLimit (K := ℚ_[p]) p (A.parameterValues D) x
      (log (A.extend ℚ_[p] x)))
    (equiv : B.points ≃+ (ι₁ → A.pointsOver K))
    {g : ℕ} (C : B.parameters (Fin g)) (f : B.points →+ (Fin g → E))
    (hn : B.normalizedLog p C f) (sel : ι₁ × ρ ≃ Fin g)
    (hmatch : ∀ v : ι₁ → A.points, ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m →
      ∀ᶠ k : ℕ in atTop, ∀ i : ι₁ × ρ,
        B.parameterValues (L := E) C
          (equiv.symm (fun j => A.extend K ((p^k) • ((m*n) • v j)))) (sel i) =
        algebraMap ℚ_[p] E (A.parameterValues (L := ℚ_[p]) D ((p^k) • ((m*n) • v i.1)) i.2)) :
    ∀ (v : ι₁ → A.points) (i : ι₁ × ρ),
      f (equiv.symm (fun j => A.extend K (v j))) (sel i) =
        algebraMap ℚ_[p] E (log (A.extend ℚ_[p] (v i.1)) i.2) := by
  intro v i
  obtain ⟨a, ha, h₁⟩ := power_coord_limit (hn (equiv.symm (fun j => A.extend K (v j)))) (sel i)
  obtain ⟨b, hb, h₂⟩ := power_coord_limit (hnorm (v i.1)) i.2
  obtain ⟨c, hc, h₃⟩ := hmatch v
  have hleft := h₁ (b*c) (Nat.mul_pos hb hc)
  have hright := ((continuous_algebraMap ℚ_[p] E).continuousAt.tendsto).comp
    (h₂ (a*c) (Nat.mul_pos ha hc))
  rw [show b*c*a = a*b*c by ring] at hleft
  rw [show a*c*b = a*b*c by ring] at hright
  have eq : (a*b*c) • f (equiv.symm (fun j => A.extend K (v j))) (sel i) =
      algebraMap ℚ_[p] E ((a*b*c) • log (A.extend ℚ_[p] (v i.1)) i.2) := by
    refine tendsto_nhds_unique hleft (hright.congr' ?_)
    filter_upwards [h₃ (a*b) (Nat.mul_pos ha hb)] with k hk
    simp only [Function.comp_apply, map_mul, map_inv₀, map_pow, map_natCast, ← hk i,
      map_nsmul]
    rw [← map_nsmul equiv.symm, ← map_nsmul equiv.symm]
    rfl
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul E, ← Nat.cast_smul_eq_nsmul E] at eq
  rw [← sub_eq_zero, ← smul_sub] at eq
  exact sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos ha hb) hc).ne'))

end Q484.Rank

import Q484.HeightGrid.MarkDyadic

namespace Q484.Signed
open NumberField IsDedekindDomain MvPolynomial Q484.Division Q484.HeightGrid

variable {F Base V I J : Type} [Field F] [NumberField F] [Field Base] [NumberField Base]
    [Algebra Base F] [Nonempty (MarkParam I J)]

private theorem cm_mark_gaussian_clears {root x : F} {bits : ℕ} (hr : root^2 = -1)
    (hx : ∃ a b : ℤ, (2:F)^bits * x = (a:F) + (b:F)*root) :
    Q484.Smooth.IdealClears ((Ideal.span {(↑((2:ℕ)^bits):𝓞 F)})^1) x := by
  have hi : IsIntegral ℤ root := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hr]
    exact isIntegral_one.neg
  obtain ⟨a,b,he⟩ := hx
  intro z hz
  rw [pow_one, Ideal.mem_span_singleton] at hz
  obtain ⟨y,rfl⟩ := hz
  let r : 𝓞 F := ⟨root, hi⟩
  have er : algebraMap (𝓞 F) F r = root := rfl
  refine ⟨y * ((a : 𝓞 F) + (b : 𝓞 F)*r), ?_⟩
  simp only [map_mul, map_add, map_intCast, Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat, er]
  rw [mul_comm ((2:F)^bits), mul_assoc, he]

theorem cm_mark_dyadic_coeff (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (w : ↥(primesOverFinset place (𝓞 F))) (X : Type) [DecidableEq X]
    (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* receiveField F p place w)
    (R : MarkParam I J → ℝ) (hφ : ∀ x, φ (C x) = algebraMap F (receiveField F p place w) x)
    (q : MvPolynomial V F) (root : F) (hr : root^2 = -1)
    {bits base N factor cut e r u v : ℕ}
    (hden : ∀ m, ∃ a b : ℤ, (2:F)^bits * q.coeff m = (a:F) + (b:F)*root)
    (hu : u ≤ e+r) (hv : v ≤ e+r) (hd : 2^bits ∣ base^u*N^v) :
    ∀ m ∈ q.support, MatrixExpansion c φ R base N factor cut e r
      ((if p = 2 then (2:ℝ) else 1)^bits)
      (algebraMap F (receiveField F p place w) (q.coeff m) •
        (1 : Matrix X X (receiveField F p place w))) := by
  intro m _
  have he : (q.coeff m • (1 : Matrix X X F)).map (algebraMap F (receiveField F p place w)) =
      algebraMap F (receiveField F p place w) (q.coeff m) •
        (1 : Matrix X X (receiveField F p place w)) := by
    ext i j : 1
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [← he]
  have hd' : 2^(bits*1) ∣ base^u*N^v := by simpa using hd
  have hint : ∀ i j, Q484.Smooth.IdealClears ((Ideal.span {(↑((2:ℕ)^bits):𝓞 F)})^1)
      ((q.coeff m • (1 : Matrix X X F)) i j) := by
    intro i j
    by_cases hij : i = j
    · simpa [Matrix.one_apply, hij] using cm_mark_gaussian_clears hr (hden m)
    · intro z _
      exact ⟨0, by simp [Matrix.one_apply, hij]⟩
  simpa only [mul_one] using MatrixExpansion.dyadic p place w c φ R hφ
    (q.coeff m • (1 : Matrix X X F)) (factor := factor) (cut := cut) hu hv hd' hint

end Q484.Signed

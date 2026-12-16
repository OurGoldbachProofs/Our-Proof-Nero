import Q473Plus.Lie.TripleLift
import Q473Plus.Lie.NormGrowth
namespace Q473Plus.Lie.Triple

theorem lift_growth {K V R : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
    [CompleteSpace V] [IsUltrametricDist (Coords V)] [CommRing R] [Module R V]
    (b : V →ₗ[K] V →ₗ[K] V) (bound : ∀ x y, ‖b x y‖ ≤ ‖x‖ * ‖y‖)
    (jac : ∀ x y z, b x (b y z) + b y (b z x) + b z (b x y) = 0)
    (skew : ∀ x y, b x y = -b y x) (alt : ∀ x, b x x = 0)
    (cont : Continuous (residual b))
    (B : V →ₗ[R] V →ₗ[R] V) (agree : ∀ x y, B x y = b x y)
    (L : Submodule R V) (ball : ∀ x, ‖x‖ ≤ 1 → x ∈ L)
    (p d : R) (hd : d * 2 = p) (π : K) (hπ : 0 < ‖π‖) (hlt : ‖π‖ < 1)
    (compat : ∀ x : V, p • x = π • x)
    (P : Coords V →+ Coords V) (Q : V →+ Coords V) (x : Coords V)
    (φ : V →ₗ[K] K) (ψ : Coords V →+ K) (hψ : ∀ w, ‖ψ w‖ ≤ ‖w‖)
    (coord : ∀ w, ψ w = φ w.1 ∨ ψ w = φ w.2.1 ∨ ψ w = φ w.2.2)
    {s c t k h : ℕ} (hs : 0 < s) (hs' : s ≤ c*(t+1))
    (hx : ‖x‖ ≤ (‖π‖^s)⁻¹) (detect : ‖π‖^s ≤ ‖ψ x‖)
    (base : ‖residual b x‖ ≤ (‖π‖^s)^10)
    (hp : ∀ w, ‖P w‖ ≤ (‖π‖^s)⁻¹*‖w‖) (hQ : ∀ w, ‖Q w‖ ≤ (‖π‖^s)⁻¹*‖w‖)
    (initial : ∀ w, ‖differential b x (P w) + Q (boundary b x w) - w‖ ≤ (‖π‖^s)^4 * ‖w‖)
    (deep : ∀ z ∈ layer B L h, ‖φ z‖ ≤ ‖π‖^k) :
    k ≤ (2*c+1) * 2^h * (t+1) := by
  obtain ⟨y,hy,hy',hef,he,hf⟩ := lift b bound jac skew alt cont P Q x ψ hψ
    (pow_pos hπ s) (pow_lt_one₀ hπ.le hlt hs.ne') hx detect base hp hQ initial
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at hy
  have det : ‖π‖^s ≤ ‖φ y.1‖ ∨ ‖π‖^s ≤ ‖φ y.2.1‖ ∨ ‖π‖^s ≤ ‖φ y.2.2‖ := by
    rcases coord y with h | h | h
    · exact Or.inl (h ▸ hy')
    · exact Or.inr (Or.inl (h ▸ hy'))
    · exact Or.inr (Or.inr (h ▸ hy'))
  have aux := norm_growth B b agree L ball p d hd π hπ hlt compat φ y.1 y.2.1 y.2.2
    hef he hf hy.1 hy.2.1 hy.2.2 det deep
  have ht := Nat.mul_le_mul_left (2^h) hs'
  have hpos : 1 ≤ 2^h := Nat.one_le_pow h 2 (by decide)
  have hs'' := Nat.mul_le_mul_right s hpos
  have ht' := Nat.zero_le (2^h * t)
  have eq := loss_exact s h
  nlinarith only [aux, ht, hs'', ht', eq]

end Q473Plus.Lie.Triple

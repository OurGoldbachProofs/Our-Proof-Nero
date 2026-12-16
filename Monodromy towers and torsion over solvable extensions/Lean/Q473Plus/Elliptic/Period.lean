import Q473Plus.Elliptic.Double
import Q473Plus.Exact.Spectrum

namespace Q473Plus.Elliptic
open Q473Plus.Exact Filter
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

theorem scaledBracket (L : Submodule R (Triple K)) (c : K) :
    bracketSpan (bracket R) (L.map (scale R c)) =
      (bracketSpan (bracket R) L).map (scale R (c*c)) := by
  apply bracketMap
  intro x y
  change comm (c • x) (c • y) = (c*c) • comm x y
  ext <;> simp [comm] <;> ring

theorem twoSteps (L : ℕ → Submodule R (Triple K)) {N : ℕ}
    (step : ∀ n ≥ N, L (n+1) = bracketSpan (bracket R) (L n))
    (frame : ∃ x y z, L N = lattice R x y z)
    (nonzero : ∀ n ≥ N, L n ≠ ⊥) :
    ∀ n ≥ N, ∃ c : K, c ≠ 0 ∧ L (n+2) = (L n).map (scale R c) ∧
      L (n+3) = (L (n+1)).map (scale R (c*c)) := by
  have allFrames : ∀ n ≥ N, ∃ x y z, L n = lattice R x y z := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact frame
    | succ n hn ih =>
      obtain ⟨x,y,z,h⟩ := ih
      rw [step n hn, h, first]
      exact ⟨_,_,_,rfl⟩
  intro n hn
  obtain ⟨x,y,z,h⟩ := allFrames n hn
  have eq : L (n+2) = (L n).map (scale R (-4 * volume x y z)) := by
    rw [step (n+1) (by omega),step n hn,h,homothety]
  refine ⟨_,?_,eq,?_⟩
  · intro hz
    apply nonzero (n+2) (by omega)
    rw [eq,hz,show (scale R (0 : K)) = 0 by ext <;> simp [scale]]
    simp
  · rw [step (n+2) (by omega),eq,scaledBracket,step n hn]

variable {p : ℕ} [Fact p.Prime]

def attained (S : Set ℚ_[p]) (d : ℚ) : Prop :=
  (∃ a ∈ S, a ≠ 0 ∧ (a.valuation : ℚ) = d) ∧
  ∀ a ∈ S, a ≠ 0 → d ≤ (a.valuation : ℚ)

theorem shift {S T : Set ℚ_[p]} {a b : ℚ} (h : attained S a) (k : attained T b)
    (c : ℚ_[p]) (hc : c ≠ 0) (eq : T = (fun x => c*x) '' S) :
    b - a = (c.valuation : ℚ) := by
  subst T
  obtain ⟨⟨x,hx,nx,vx⟩,lo⟩ := h
  obtain ⟨⟨_,⟨y,hy,rfl⟩,ny,vy⟩,hi⟩ := k
  have yn := right_ne_zero_of_mul ny
  have up := hi _ ⟨x,hx,rfl⟩ (mul_ne_zero hc nx)
  rw [Padic.valuation_mul hc nx] at up
  rw [Padic.valuation_mul hc yn] at vy
  push_cast at up vy
  linarith only [lo y hy yn,up,vy,vx]

theorem period (L : ℕ → Submodule ℤ_[p] (Triple ℚ_[p])) {N : ℕ}
    (step : ∀ n ≥ N, L (n+1) = bracketSpan (bracket ℤ_[p]) (L n))
    (frame : ∃ x y z, L N = lattice ℤ_[p] x y z)
    (nonzero : ∀ n ≥ N, L n ≠ ⊥)
    (S : Submodule ℤ_[p] (Triple ℚ_[p]) → Set ℚ_[p]) (k : ℕ)
    (scaling : ∀ M c, S (M.map (scale ℤ_[p] c)) = (fun x => c^k*x) '' S M)
    (d : ℕ → ℚ) (minimum : ∀ n ≥ N, attained (S (L n)) (d n))
    (diverge : ∀ c : ℚ, ∃ m, ∀ n ≥ m, c < d n) :
    ∃ (r : ℚ) (b : ℕ → ℚ), 0 < r ∧ Function.Periodic b 2 ∧
      ∀ᶠ n in atTop, d n = r*2^n + b n := by
  have diff : ∀ n ≥ N, d (n+2+1) - d (n+1) = 2 * (d (n+2) - d n) := by
    intro n hn
    obtain ⟨c,hc,h,g⟩ := twoSteps L step frame nonzero n hn
    rw [shift (minimum (n+1) (by omega)) (minimum (n+3) (by omega))
      ((c*c)^k) (pow_ne_zero _ (mul_ne_zero hc hc)) (by rw [g, scaling]),
      shift (minimum n hn) (minimum (n+2) (by omega)) (c^k) (pow_ne_zero _ hc)
        (by rw [h, scaling]), mul_pow, Padic.valuation_mul (pow_ne_zero _ hc) (pow_ne_zero _ hc)]
    push_cast
    ring
  obtain ⟨r,hr,law⟩ := depthLaw (by decide : 0 < (2 : ℕ)) d diff diverge
  obtain ⟨b,hb,he⟩ := periodicExtension (by decide : 0 < (2 : ℕ))
    (fun n => d n - r*2^n) (eventually_atTop.mpr ⟨N,law⟩)
  exact ⟨r,b,hr,hb,he.mono fun n hn => by linarith⟩

end Q473Plus.Elliptic

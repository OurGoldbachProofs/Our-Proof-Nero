import Q473Plus.Surface.BracketGenerate
import Q473Plus.Lie.Growth

namespace Q473Plus.Surface
open Q473Plus.Exact Q473Plus.Lie
variable {R : Type*} [CommRing R]

def scaledF (D t c a b p : R) (j : ℕ) :=
  (surfaceF D t c a b).map (p^j • LinearMap.id)

theorem scaled_surface_bracket (D t c a b p : R) (j : ℕ)
    (h₂ : IsUnit (2 : R)) (ha : IsUnit a) (hb : ∃ e : R, IsUnit e ∧ b = c*e)
    (ht : c ∣ t^2) (hn : a^2-D*b^2 = 1) :
    bracketSpan (matBracket R) (scaledF D t c a b p j) =
      scaledF D t c (a^2+D*b^2) (2*a*b) p (j+j) := by
  unfold scaledF
  rw [bracketMap (matBracket R) _ _ (p^(j+j) • LinearMap.id),
    surface_bracket_eq D t c a b h₂ ha hb ht hn]
  intro X Y
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_smul, pow_add]

/-- The input coefficients are those of the successive squares of a+bω.
The norm condition is needed only at depth zero. -/
theorem scaled_surface_layers (D t c p : R) (r : ℕ) (a b : ℕ → R)
    (h₂ : IsUnit (2 : R)) (ht : c ∣ t^2)
    (hn : a 0 ^ 2-D*b 0 ^ 2 = 1)
    (ha : ∀ n, IsUnit (a n)) (hb : ∃ e : R, IsUnit e ∧ b 0 = c*e)
    (re : ∀ n, a (n+1) = a n ^ 2+D*b n ^ 2)
    (im : ∀ n, b (n+1) = 2*a n*b n) (h : ℕ) :
    layer (matBracket R) (scaledF D t c (a 0) (b 0) p r) h =
      scaledF D t c (a h) (b h) p (r*2^h) := by
  have norm (n : ℕ) : a n ^ 2-D*b n ^ 2 = 1 := by
    induction n with
    | zero => exact hn
    | succ n ih =>
      rw [re,im]
      calc
        _ = (a n ^ 2-D*b n ^ 2)^2 := by ring
        _ = 1 := by rw [ih, one_pow]
  have coeff (n : ℕ) : ∃ e : R, IsUnit e ∧ b n = c*e := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      obtain ⟨e,he,eq⟩ := ih
      exact ⟨2*a n*e,(h₂.mul (ha n)).mul he,by rw [im,eq]; ring⟩
  induction h with
  | zero => simp [layer]
  | succ h ih =>
    change bracketSpan (matBracket R)
      (layer (matBracket R) (scaledF D t c (a 0) (b 0) p r) h) = _
    rw [ih, scaled_surface_bracket D t c (a h) (b h) p _ h₂ (ha h) (coeff h) ht
      (norm h), re, im, pow_succ (2 : ℕ) h, ← Nat.mul_assoc, Nat.mul_two]

end Q473Plus.Surface


import Q484.QuantFull.ThetaLocalized
import Q484.CompareFull.Localized
namespace Q484.QuantTheta

set_option maxHeartbeats 3000000 in
theorem localized_iff {θ D E : ℝ} (hD : 0 ≤ D)
    {k d m : ℕ} {target : Option ℝ} {power : ℕ} {K C : ℝ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {y : (Fin k → Fin d) → ℂ}
    {Ξ F : Type} [Field F] {τ : F →+* ℂ}
    {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
    {H b N s : ℕ} :
    LocalizedLetters θ D E target power K C S g y τ I letters H b N s ↔
    Q484.CompareFull.LocalizedLetters (D^((1+θ)/2)) E target power K C S g y τ I letters H b N s := by
  have h (a : ℝ) : (D^((1+θ)/2))^(2*a) = D^((1+θ)*a) := by
    rw [← Real.rpow_mul hD]
    congr 1
    ring
  simp only [LocalizedLetters, Q484.CompareFull.LocalizedLetters, h]

#print axioms localized_iff
end Q484.QuantTheta

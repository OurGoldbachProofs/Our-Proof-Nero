import Q473Plus.Volume.ConePrimeCenter
import Q473Plus.Volume.SheetTranslate
namespace Q473Plus.Volume.Cartier.RefinedCone
open scoped Classical

variable {r k d : ℕ} {L : AddSubgroup (Fin r → ℤ)} [Finite ((Fin r → ℤ) ⧸ L)]
    {v : Fin r → ℕ} (U : RefinedCone L v k d)
    {G : Type} [Group G] (T : G) {m n p : ℕ} {ε : ℚ}
    (hn : (n : ℚ) = m * ε)
    (hp : (p : ℚ) = m * (if ε * (primitiveRay L v T).length < 1 ∧
      (primitiveRay L v T).finiteRay then 1 / (primitiveRay L v T).order else 0))
    {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℂ S] [IsLocalRing S]
    [Algebra (MvPolynomial (Fin d) ℂ) S] [IsScalarTower ℂ (MvPolynomial (Fin d) ℂ) S]
    [Algebra.FormallyEtale (MvPolynomial (Fin d) ℂ) S]

include hn hp in
theorem prime_center_of_sheets (f : R →+* S) (x : ι → R) (factor : S)
    (z : Fin d → S) (hz : ∀ i, z i = algebraMap (MvPolynomial (Fin d) ℂ) S (MvPolynomial.X i))
    (parameter : IsLocalRing.maximalIdeal S = Ideal.span {z U.a})
    (u : Fin r → Sˣ) (b : Sˣ) (residual : S)
    (fixed : Associated factor ((∏ i, toricCoordinates U.matrix z (fun k => ↑(u k)) i) ^ n *
      ((b : S) * (∏ j, z j ^ U.w U.b j)) ^ p * residual))
    (label : ε * (↑(∑ i, v i) : ℚ) < 1 → ι)
    (y : R) (P : Ideal R) [P.IsPrime]
    (root : ε * (↑(∑ i, v i) : ℚ) < 1 → RootCoordinate P y)
    (period : (Ideal.span {y}).minimalPrimes → ℕ)
    {Ω : Type} (ρ : Multiplicative (Fin r → ℤ) →* Equiv.Perm Ω)
    (sheet : Ω) (lattice : L = sheetLattice ρ sheet)
    (cycle : ∀ c : (Ideal.span {y}).minimalPrimes, c.val ≤ P →
      ∃ a : Fin r → ℤ, period c = Function.minimalPeriod
        (ρ (Multiplicative.ofAdd (fun i => (v i : ℤ)))) (ρ (Multiplicative.ofAdd a) sheet))
    (base : ε * (↑(∑ i, v i) : ℚ) < 1 → Associated (f y) ((b : S) * ∏ j, z j ^ U.w U.b j))
    (eqn : ∀ h, Associated (x (label h))
      (cutEquation (P ∈ ⋃ l ∈ {l | MarkedIndex (orderOf T)
        ((ε * (↑(∑ i, v i) : ℚ) : ℚ) : ℝ) (period l)}, {Q : Ideal R | l.val ≤ Q}) y)) :
    Nonempty (PrimeRayCenter f ι d m ε x factor) := by
  refine U.prime_center T hn hp f x factor z hz parameter u b residual fixed
    label y P root period ?_ base eqn
  intro c hc
  obtain ⟨a, ha⟩ := cycle c hc
  rw [ha, sheet_period_of_translate, lattice]

end Q473Plus.Volume.Cartier.RefinedCone

import Q484.CrystalFull.ManyLattice
import Q484.JointCrystal.CurvePureIndex
import Q484.Height.CofiniteCast

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal MvPolynomial
attribute [local instance] primeFact
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  [Algebra.IsIntegral K L] [CompactSpace (L ≃ₐ[K] L)]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

theorem many_good_places
    (hd : ∀ g p i j, ((d (some i)).tate g p).val.det = ((d (some j)).tate g p).val.det)
    (index : (familyTate d hd).range.FiniteIndex)
    (A : ∀ p : Nat.Primes, Frame ℚ_[p.val])
    (hn : ∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Frame ℚ_[p.val]))
    (hc : ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix ((d none).tate g p).val =
      (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix ((d none).tate g p).val * A p) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, GoodPlace d p := by
  have cont : Continuous (familyTate d hd) := by
    apply continuous_pi
    intro p
    apply continuous_induced_rng.mpr
    change Continuous (fun g => (familyTate d hd g p).val)
    apply continuous_pi
    intro i
    exact (continuous_apply p).comp (d (some i)).tate_continuous
  have ho := compactFiniteIndexOpen (familyTate d hd) cont index
  have cm := cmAdelicCommute (d none).tate A hn hc
  filter_upwards [familyTate_isolated d hd ho cm, cofinite_cast 2 (by decide),
    cofinite_cast 3 (by decide)] with p hp h₂ h₃
  exact hp (by simpa using h₂) (by simpa using h₃)

theorem many_kernel_of_lattices
    {C : Type} [Field C] [CharZero C] (M : Type) [Field M] [CharZero M] [Algebra M C]
    [Algebra.IsAlgebraic ℚ M] [IsScalarTower ℚ M C]
    (B : σ → Frame C) (hB : ∀ i, (B i).det = 1)
    (good : ∀ᶠ p : Nat.Primes in Filter.cofinite, GoodPlace d p)
    (stop : ∀ q : MvPolynomial (Empty ⊕ Slots σ) ℚ,
      aeval (manyEntries Empty.elim B) q = 0 →
      ∀ (z : σ → Fin 5 → ℤ) (P : Nat.Primes → Prop),
        (∀ᶠ p : Nat.Primes in Filter.cofinite, P p) →
        ∀ n : ℕ, ∃ h ≥ n, ∀ R : Form σ h,
          (∀ (F : Frame ℂ) (U : σ → Frame ℂ), F.det ≠ 0 →
            R (pairColumn h F U) =
              F.det ^ h * aeval (manyEntries Empty.elim (fun i => F⁻¹ * U i)) q) →
          Nonempty (StoppedLattice d P h R z))
    (p : MvPolynomial (Slots σ) M) :
    aeval (entries B) p = 0 ↔ p ∈ Ideal.span (Set.range (manyDet (σ := σ) M)) := by
  refine many_kernel_of_finite M B hB ?_ p
  intro q hq z
  obtain ⟨n,hn⟩ := many_readout q
  obtain ⟨h,hh,hs⟩ := stop q hq z _ good n
  obtain ⟨R,hR⟩ := hn h hh
  obtain ⟨N⟩ := hs R hR
  exact ⟨finite_of_lattice d hR N⟩

end Q484.CrystalFull

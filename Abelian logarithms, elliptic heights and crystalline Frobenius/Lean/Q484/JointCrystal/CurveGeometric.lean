import Q484.Height.ColumnBetti
import Q484.JointCrystal.CurveSplitImage
import Q484.Height.ColumnFiniteBasis

namespace Q484.JointCrystal
open Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine

variable {I E A G Y Y₀ K L : Type} [LinearOrder I] [Fintype I] [AddCommGroup E]
  [AddCommGroup A] [AddCommGroup Y] [Group G] [AddCommGroup Y₀] [DistribMulAction G Y₀] [DistribMulAction G E] [DistribMulAction G Y]
  [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K)
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  (ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m (Point (W.baseChange L))) = m ^ 2)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness

/-- One basis of the finite splitting field works at all prime divisors of N.
Only the geometric image hypothesis depends on the auxiliary prime. -/
theorem curve_geometric_column_image (N : ℕ) [NeZero N] (k : ℕ)
    (β₀ : killedBy N Y₀ ≃+ ZMod N × ZMod N) (β : killedBy N Y ≃+ ZMod N × ZMod N)
    (n : ℤ) (j : E →+ A) (P : E) (R : A) (hr : j (n • P) = R)
    (fixed : ∀ g : G, g • P = P) (Q : E) (hQ : N • Q = P)
    (hj : Function.Injective j) (onto : Function.Surjective (torsionProjection N j))
    (i : (PairIndex I → Additive Lˣ) →+ A) (π : A →+ (I → El))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (td : Function.Surjective (fun z : PairIndex I → Additive Lˣ => N • z))
    (W₀ : WeierstrassCurve.Affine K) (j₂ : Y₀ →+ Point (W₀.baseChange L)) (hj₂ : Function.Injective j₂)
    (j₀ : Y →+ El) (hj₀ : Function.Injective j₀) :
    ∃ b : killedBy N E ≃+ TorsionCoords I N,
    (∀ z, (b z).1 = coordinateKilledBy N I (BaseCoord N (NeZero.ne N) (ha _ (NeZero.ne N)))
      (torsionProjection N π (torsionProjection N j z))) ∧
    (∀ z w, torsionProjection N j z = torsionProjection N i w →
      (b z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)) w) ∧
    ∀ (p : ℕ) [Fact p.Prime] (h : p ∣ N) (hn : (n : ZMod p) ≠ 0)
      (Γ : Type) [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ El] [DistribMulAction Γ (Point (W₀.baseChange L))]
      (base : ∀ g : Γ, g • R = R)
      (restrict : Γ → G) (comm : ∀ γ y, j (restrict γ • y) = γ • j y)
      (comm₂ : ∀ γ y, j₂ (restrict γ • y) = γ • j₂ y)
      (fix₂ : ∀ (γ : Γ) (z : Point (W₀.baseChange L)), p • z = 0 → γ • z = z)
      (comm₀ : ∀ γ y, j₀ (restrict γ • y) = γ • j₀ y)
      (fix : ∀ (γ : Γ) (z : El), p • z = 0 → γ • z = z)
      (div : Function.Surjective (fun a : A => (N/p) • a))
      (e : ZMod p) (q₀ : A) (hq₀ : p • q₀ = R) (d : killedBy p A ≃+ TorsionCoords I p)
      (hd : ∀ z, (d z).1 = coordinateKilledBy p I (BaseCoord p (NeZero.ne p) (ha _ (NeZero.ne p)))
        (torsionProjection p π z))
      (ht : ∀ w, d (torsionProjection p i w) = (0,coordinateKilledBy p (PairIndex I)
        (bettiRoot p (canonicalRoot L p (NeZero.ne p)) (canonicalRoot_primitive L p (NeZero.ne p))) w))
      (full : ∀ u c, ∃ γ : Γ, ∀ z, withPureCopies
        (markedInBasis p R base (mOneBasis p R q₀ hq₀ d)) γ z = heisenberg e (n : ZMod p) u c z)
      (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p),
    ∃ g : G, ∀ x, reduceRepresentation h (wordRepresentation k
      (columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β))) g x =
      (Matrix.of fun a a' : MarkWord I (PairIndex I) k =>
        ∏ t, markFieldMatrix (fun r : PairIndex I => r.val.1) (fun r => r.val.2)
          e (n : ZMod p) u c (a t) (a' t)).mulVec x := by
  obtain ⟨b,hb,kt⟩ := column_finite_basis N j hj onto i π hi hπ hex td
    (coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)))
    (coordinateKilledBy N I (BaseCoord N (NeZero.ne N) (ha _ (NeZero.ne N))))
  refine ⟨b,hb,kt,?_⟩
  intro p inst h hn Γ groupΓ actA actEl actEl₀ base restrict comm comm₂ fix₂ comm₀ fix div e q₀ hq₀ d hd ht full u c
  have hz := (toric_torsion_exact N i π hi hπ hex td).2.2
  obtain ⟨ab,tor⟩ := column_betti W exp Λ hexp hinj exactness (NeZero.ne N) (NeZero.ne p)
    ha h j i π b d hb hd kt
    (fun w => by rw [ht,canonicalBettiRoot_prime]) (fun z => (hz z).mp)
  exact curve_split_column_image k h β₀ β n hn j P R hr fixed (fun g => by rw [smul_comm g n, fixed])
    base restrict comm e Q hQ b hj onto div j₂ hj₂ comm₂ fix₂ j₀ hj₀ comm₀ fix q₀ hq₀ d ab tor full u c

end Q484.JointCrystal

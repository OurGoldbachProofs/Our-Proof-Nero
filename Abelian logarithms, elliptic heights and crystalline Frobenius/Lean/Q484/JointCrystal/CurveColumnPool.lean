import Q484.JointCrystal.CurveWordPool
import Q484.JointCrystal.CurveColumn
import Q484.JointCrystal.CurvePureDouble

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Upper
variable {I G E D Y : Type} [Group G] [LinearOrder I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [AddCommGroup E] [AddCommGroup D] [AddCommGroup Y]
  [DistribMulAction G E] [DistribMulAction G D] [DistribMulAction G Y]
  {k N : ℕ} [NeZero N]

theorem curve_column_pool (e n : ℤ) (F : Set (FrameWord I (PairIndex I) k → ℤ))
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime]
    (hd : ∀ p : ↥pool, p.val ∣ N) (T : ℕ)
    (P Q : Y) (hQ : N • Q = P) (fixed : ∀ g : G, g • P = P)
    (b : killedBy N Y ≃+ TorsionCoords I N)
    (β₀ : killedBy N D ≃+ ZMod N × ZMod N) (β : killedBy N E ≃+ ZMod N × ZMod N) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    (∃ U ⊆ pool, T < U.card ∧ ∀ p : ↥pool, p.val ∈ U →
      ∀ g : G, ∀ x ∈ equationSpace (ZMod p.val) F,
      reduceRepresentation (hd p) (wordRepresentation k ρ) g x ∈ equationSpace (ZMod p.val) F) →
    (∀ p : ↥pool, (n : ZMod p.val) ≠ 0 ∧ ∀ u c, ∃ g : G, ∀ x,
      reduceRepresentation (hd p) (wordRepresentation k ρ) g x =
        modTensor p.val (markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
          (e : ZMod p.val) (n : ZMod p.val) u c) x) →
    (∀ p : ↥pool, ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p.val), A.det = 1 → ∃ g : G,
      ∀ X : PureCopies (ZMod N),
        (doublePure N β₀ β g X).1.map (ZMod.castHom (hd p) (ZMod p.val)) =
          X.1.map (ZMod.castHom (hd p) (ZMod p.val)) ∧
        (doublePure N β₀ β g X).2.map (ZMod.castHom (hd p) (ZMod p.val)) =
          A * X.2.map (ZMod.castHom (hd p) (ZMod p.val))) →
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ T < S.card ∧
      curveTests (fun a : PairIndex I => a.val.1) (fun a => a.val.2) e k F S := by
  intro ρ hs hm hp
  refine curve_word_pool _ _ e F pool hd ρ T hs n hm ?_
  intro p A hA
  obtain ⟨g,hg⟩ := hp p A hA
  exact ⟨g,curve_column (hd p) (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    g A (column_scalar N P Q hQ fixed b g) hg⟩

end Q484.JointCrystal

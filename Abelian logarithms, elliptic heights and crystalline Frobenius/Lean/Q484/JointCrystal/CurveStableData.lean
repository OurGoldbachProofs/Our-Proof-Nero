import Q484.JointCrystal.CurveColumnPool


namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Upper
open Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

structure ActualColumnImage (I : Type) [LinearOrder I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (k : ℕ) (e : ℤ) {G : Type} [Group G] {N : ℕ} [NeZero N]
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime]
    (hd : ∀ p : ↥pool, p.val ∣ N)
    (σ : G →* CoordinateAut (FrameWord I (PairIndex I) k) N) where
  E : Type
  D : Type
  Y : Type
  [addE : AddCommGroup E]
  [addD : AddCommGroup D]
  [addY : AddCommGroup Y]
  [actE : DistribMulAction G E]
  [actD : DistribMulAction G D]
  [actY : DistribMulAction G Y]
  P : Y
  Q : Y
  hQ : N • Q = P
  fixed : ∀ g : G, g • P = P
  b : killedBy N Y ≃+ TorsionCoords I N
  β₀ : killedBy N D ≃+ ZMod N × ZMod N
  β : killedBy N E ≃+ ZMod N × ZMod N
  n : ℤ
  word : σ = wordRepresentation k
    (columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β))
  marks : ∀ p : ↥pool, (n : ZMod p.val) ≠ 0 ∧ ∀ u c, ∃ g : G, ∀ x,
      reduceRepresentation (hd p) σ g x =
        modTensor p.val (markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
          (e : ZMod p.val) (n : ZMod p.val) u c) x
  cols : ∀ p : ↥pool, ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p.val), A.det = 1 → ∃ g : G,
      ∀ X : PureCopies (ZMod N),
        (doublePure N β₀ β g X).1.map (ZMod.castHom (hd p) (ZMod p.val)) =
          X.1.map (ZMod.castHom (hd p) (ZMod p.val)) ∧
        (doublePure N β₀ β g X).2.map (ZMod.castHom (hd p) (ZMod p.val)) =
          A * X.2.map (ZMod.castHom (hd p) (ZMod p.val))

end Q484.JointCrystal

import Q484.JointCrystal.CurveStableData


namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Upper
open Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {k : ℕ}

theorem ActualColumnImage.tests {G : Type} [Group G] {N : ℕ} [NeZero N]
    {e : ℤ} {pool : Finset ℕ} [∀ p : ↥pool, Fact p.val.Prime]
    {hd : ∀ p : ↥pool, p.val ∣ N}
    {σ : G →* CoordinateAut (FrameWord I (PairIndex I) k) N}
    (C : ActualColumnImage I k e pool hd σ) (F : Set (FrameWord I (PairIndex I) k → ℤ))
    (T : ℕ)
    (hs : ∃ U ⊆ pool, T < U.card ∧ ∀ p : ↥pool, p.val ∈ U →
      ∀ g : G, ∀ x ∈ equationSpace (ZMod p.val) F,
      reduceRepresentation (hd p) σ g x ∈ equationSpace (ZMod p.val) F) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ T < S.card ∧
      curveTests (fun a : PairIndex I => a.val.1) (fun a => a.val.2) e k F S := by
  let := C.addE
  let := C.addD
  let := C.addY
  let := C.actE
  let := C.actD
  let := C.actY

  rw [C.word] at hs
  refine curve_column_pool (G := G) (k := k) e C.n F pool hd T C.P C.Q C.hQ C.fixed
    C.b C.β₀ C.β hs ?_ C.cols
  rw [← C.word]
  exact C.marks

end Q484.JointCrystal


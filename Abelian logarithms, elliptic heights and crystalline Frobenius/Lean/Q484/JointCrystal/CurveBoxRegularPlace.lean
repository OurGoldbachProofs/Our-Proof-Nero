import Q484.JointCrystal.CurveBoxRegularSection
import Q484.JointCrystal.CurveBoxSectionPlace
import Q484.JointCrystal.CurveBoxLevelCard

namespace Q484.JointCrystal
open Q484.Upper Filter Topology Q484.Crystal Q484.Height Q484.HeightGrid Q484.Signed PowerSeries
set_option maxHeartbeats 3800000

theorem curveBoxRegularPlace {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1) :
    ∃ S ∈ 𝓝[≠] (0 : K), ∀ (N : ℕ) [NeZero N], 3 ≤ N → (¬ p ∣ N) →
      ∀ (β : killedBy N W.Point ≃+ ZMod N × ZMod N),
      (killedBy (2*N) W.Point ≃+ ZMod (2*N) × ZMod (2*N)) →
      ∃ D : CurveBoxShort K (killedBy N W.Point),
        D.x = (fun u => affineCoords W u.val false) ∧
        D.y = (fun u => 2*affineCoords W u.val true) ∧
        D.m = (fun u v => curveBoxSlope W u.val v.val) ∧
        hParameter D.X₀ D.Y₀ = d.t ∧ D.X₀*d.w = X^2*d.t ∧ D.Y₀*d.w = X^3 ∧
        ∀ {I E : Type} [LinearOrder I] [Fintype I] [AddCommGroup E]
          (ι : ((PairIndex I) → Additive Kˣ) →+ E) (π : E →+ (I → W.Point)),
          Function.Injective ι → (∀ y, π y = 0 ↔ ∃ z, ι z = y) → Function.Surjective π →
          ∀ (coord : I → E → (PairIndex I) → K) (active : (PairIndex I) → I) (t : (PairIndex I) → K),
          (∀ j, t j ∈ S) → ∀ (c : (PairIndex I) → W.Point → W.Point → K),
          (∀ j (U : killedBy N W.Point), U ≠ 0 →
            CurveBoxRegularFrame U.val (d.germPoint (t j)) (hValue d.t (t j)) d.germPoint (c j U.val)) →
          (∀ i (x : killedBy N W.Point), x ≠ 0 → ∀ y, π y = Pi.single i x.val →
            ∀ j, coord i y j ≠ 0) →
          (∀ i (x : killedBy N W.Point), x ≠ 0 → ∀ y, π y = Pi.single i x.val →
            ∀ a j, coord i (y + ι a) j = coord i y j * ((a j).toMul : K)) →
          (∀ i (x y : killedBy N W.Point), x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
            ∀ u w : E, π u = Pi.single i x.val → π w = Pi.single i y.val → ∀ j,
            coord i (u + w) j = coord i u j * coord i w j *
              (if active j = i then c j y.val x.val else 1)) →
          ∃ s : I → killedBy N W.Point →+ E,
            (∀ i x, π (s i x) = Pi.single i x.val) ∧
            (∀ i x, x ≠ 0 → ∀ j, coord i (s i x) j = if active j = i then
              hValue (hSection (D.X₀*D.Y₀⁻¹) (D.a x) (D.b x)) (t j) else 1) ∧
            ∀ {G A Y : Type} [AddCommGroup G] [AddCommGroup A] [AddCommGroup Y]
              (P Q : G), N • Q = P → ∀ (j : G →+ E), Function.Injective j →
              ∀ (R : E), N • R = j P → ∀ (b : killedBy N G ≃+ TorsionCoords I N)
              (r : killedBy N (Additive Kˣ) ≃+ ZMod N)
              (β₀ : killedBy N A ≃+ ZMod N × ZMod N)
              (t₀ : killedBy N A ≃+ killedBy N Y) (τ : killedBy N W.Point ≃+ killedBy N Y)
              (δ : killedBy N Y ≃+ ZMod N × ZMod N),
              ∃ u : CoordinateAut (Col I (PairIndex I)) N,
                ∀ x, let a := columnSplit I N x
                let y := splitPureCopies I (ZMod N) (u x)
                y.1.1 = a.1.1 ∧
                j ((b.symm a.1.2).val + a.1.1.val • Q) =
                  (∑ k, s k ((τ.trans δ).symm (y.1.2.1 k))) +
                  ι ((coordinateKilledBy N (PairIndex I) r).symm y.1.2.2).val + a.1.1.val • R ∧
                ∀ k, δ.symm (y.2.1 0 k, y.2.1 1 k) = t₀ (β₀.symm (a.2.1 0 k,a.2.1 1 k)) ∧
                  δ.symm (y.2.2 0 k,y.2.2 1 k) = τ (β.symm (a.2.2 0 k,a.2.2 1 k)) := by
  obtain ⟨S,ball,build⟩ := curveBoxRegularSection p W d h₁ h₂ h₃ ha hb
  refine ⟨S,ball,?_⟩
  intro N inst hn prime β β₂
  obtain ⟨hu,card,twice⟩ := curveBoxLevelCard p W N prime β β₂
  obtain ⟨D,hx,hy,hm,ht,hX,hY,sec⟩ := build N hn hu card twice
  refine ⟨D,hx,hy,hm,ht,hX,hY,?_⟩
  intro I E i₁ i₂ i₃ ι π hi hex hp coord active t ts c frame nz eq law
  obtain ⟨s,hs,hcoord,_⟩ := sec β ι π hex hp coord active t ts c frame nz eq law
  refine ⟨s,hs,hcoord,?_⟩
  intro G A Y g₁ g₂ g₃ P Q hQ j hj R hR b r β₀ t₀ τ δ
  exact curveBoxSectionPlace N P Q hQ j hj R hR b ι π hi hex r s hs β₀ β t₀ τ δ

end Q484.JointCrystal

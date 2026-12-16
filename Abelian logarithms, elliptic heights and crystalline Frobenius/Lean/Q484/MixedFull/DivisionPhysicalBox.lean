import Q484.MixedFull.DivisionRank
import Q484.MixedFull.DivisionInverse
import Q484.MixedFull.PhysicalExtension
import Q484.MixedFull.FourierBox

namespace Q484.Mixed
open Q484.Arch Q484.FourierCut Q484.Smooth Q484.ChartPhysical
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {d J N m L R H bits b : ℕ} {F : Type} [Field F] [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)

theorem division_physical_box (τ : F →+* ℂ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (hJ : 0 < J) (A : Matrix X X F)
    (bad : Finset G) {Ω : Set (Fin d → ℝ)} {η K ε W : ℝ}
    (f : (Fin d → ℂ) → ℂ)
    (hjet : retainedJets Ω η L H bits J (symbolDirections M) f)
    (hb : bad.card * R^31 ≤ b * Fintype.card G)
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    (hK : 0 ≤ K) (hv : ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ K) :
    let point := fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd))
    let v := symbolDirections M
    let basis := signedColumns J point v (frequency (N := N) (fun i : JetIndex d J => i.val))
    (∀ x ∉ bad, 3 * η ≤ Metric.infDist (point x) Ωᶜ) →
    (∀ x ∉ bad, ∀ i : Fin d → ℕ, jetDegree i < J →
      τ (physicalColumn hJ A x i) = holoMultiDeriv v i f (fun j => (point x j : ℂ)) /
        ∏ j, ((i j).factorial : ℂ)) →
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧
      inv * ((physicalize hJ A).map τ - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+b) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  intro point v basis hpoint hgood
  obtain ⟨U,hi,_⟩ := divisionInverse J g M V hVM
  obtain ⟨c,he,hc⟩ := physical_fourier_extension hJ A τ point v bad f hgood
  exact fourier_box (RingHom.id ℂ) point v hl hr hn hm ((physicalize hJ A).map τ) c bad f
    hK hv he hjet hpoint hc (division_box_rank J bad hr hb) hε hW U hi

end Q484.Mixed

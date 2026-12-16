import Q484.MixedFull.DivisionPhysicalBox
import Q484.MixedFull.PhysicalWave
namespace Q484.Mixed
open Q484.Arch Q484.FourierCut Q484.Smooth Q484.ChartPhysical
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {d J N m L R H bits b : ℕ} {F : Type} [Field F] [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)

open Q484.Local

theorem division_sample_box {Vars : Type} (p : Equiv.Perm G) (x : Vars → F) (τ : F →+* ℂ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (hJ : 0 < J) (raw : Matrix X X (MvPolynomial Vars F))
    (bad : Finset G) {Ω : Set (Fin d → ℝ)} {η ε W : ℝ}
    (f : (Fin d → ℂ) → ℂ)
    (hjet : retainedJets Ω η L H bits J (symbolDirections M) f)
    (hb : bad.card * R^31 ≤ b * Fintype.card G)
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    :
    let perm := Equiv.prodCongr (Equiv.refl (JetIndex d J)) p
    let A := (waveShear perm raw).map (MvPolynomial.eval x)
    let point := fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd))
    let v := symbolDirections M
    let basis := signedColumns J point v (frequency (N := N) (fun i : JetIndex d J => i.val))
    (∀ x ∉ bad, 3 * η ≤ Metric.infDist (point x) Ωᶜ) →
    (∀ x ∉ bad, ∀ i : Fin d → ℕ, jetDegree i < J →
      τ (physicalColumn hJ A x i) = holoMultiDeriv v i f (fun j => (point x j : ℂ)) /
        ∏ j, ((i j).factorial : ℂ)) →
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧
      inv * (((waveShear perm (physicalize hJ raw)).map (MvPolynomial.eval x)).map τ - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+b) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  intro perm A point v basis hpoint hgood
  let weight := fun i => (∑ j, ‖v i j‖) * (2 * Real.pi)
  have hw (i : Fin d) : 0 ≤ weight i := by unfold weight; positivity
  have hK : 0 ≤ ∑ i, weight i := Finset.sum_nonneg (fun i _ => hw i)
  have hv (i : Fin d) : weight i ≤ ∑ j, weight j :=
    Finset.single_le_sum (f := weight) (fun j _ => hw j) (Finset.mem_univ i)
  have heq : (waveShear perm (physicalize hJ raw)).map (MvPolynomial.eval x) =
      physicalize hJ A := physical_wave hJ raw p (MvPolynomial.eval x)
  rw [heq]
  exact division_physical_box τ g M V hVM hl hr hn hm hJ A bad f hjet hb hε hW hK hv
    hpoint hgood

end Q484.Mixed

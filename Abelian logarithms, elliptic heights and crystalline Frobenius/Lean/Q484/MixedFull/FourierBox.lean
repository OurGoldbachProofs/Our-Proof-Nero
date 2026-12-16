import Q484.ChartPhysical.SignedMode
import Q484.Arch.Localization

namespace Q484.Mixed
open Q484.Arch Q484.FourierCut Q484.Smooth Q484.ChartPhysical
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {d J N m L R H bits a : ℕ} {F G : Type}
    [Field F] [Fintype G] [DecidableEq G]
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)

theorem fourier_box (τ : F →+* ℂ) (point : G → Fin d → ℝ)
    (v : Fin d → Fin d → ℂ)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (A : Matrix X X F) (coeff : G → (Fin d → ℕ) → F)
    (bad : Finset G) {Ω : Set (Fin d → ℝ)} {η K ε W : ℝ}
    (f : (Fin d → ℂ) → ℂ)
    (hK : 0 ≤ K) (hv : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K)
    (heq : A = shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G) coeff)
    (hjet : retainedJets Ω η L H bits J v f)
    (hpoint : ∀ x ∉ bad, 3 * η ≤ Metric.infDist (point x) Ωᶜ)
    (hgood : ∀ x ∉ bad, ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
      τ (coeff x i) = holoMultiDeriv v i f (fun j => (point x j : ℂ)) /
        ∏ j, ((i j).factorial : ℂ))
    (hrank : (2*d*Fintype.card I/R^40 + bad.card * (jetIndices d J).card)*R^31 ≤
       a * Fintype.card X)
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W) :
    let basis := signedColumns J point v (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∀ U : Matrix I X ℂ, U * basis = 1 →
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧
      inv * (A.map τ - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  intro V U hi
  have hj : ∀ i ∈ jetIndices d J, (∑ j, i j) ≤ J :=
    fun i hi => ((mem_jetIndices d J i).mp hi).le
  obtain ⟨c,hc,D,E,he,hd,herr,_⟩ := fourierApprox_retained (jetIndices d J) hj
    (globalJetOrder G d J) (Equiv.refl G) bad le_rfl τ coeff point v f hjet
    hpoint hgood (fourierApprox_symbol hK hv)
  let ν := fun i : JetIndex d J => i.val
  have hν : Function.Injective ν := Subtype.val_injective
  let T := shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G)
    (gridFourier L (fun x u => c u * realPhase (point x) u) (complexSymbol v axisFrequency))
  obtain ⟨B,hdiag,hbound,hmB,_⟩ :=
    retained_localization ν hν hl hr hn hm c hc (U * T * V)
      (fun x hx y => signedMode J point v (frequency ν)
        (frequency_injective ν hν) L c U hi x (interior_shift ν hl hr hn x hx) y)
  refine ⟨U,E,B,U * (A.map τ - E) * V - B,hi,by abel,hdiag,?_,
    (jetMatrix_opNorm_le E (by positivity) herr).trans hε,hmB.trans hW⟩
  have h : A.map τ = T + D + E := by rw [heq]; exact he
  rw [show U * (A.map τ - E) * V - B = (U*T*V-B) + U*D*V by
    rw [h,add_sub_cancel_right,Matrix.mul_add,Matrix.add_mul]; abel]
  apply le_trans _ hrank
  exact Nat.mul_le_mul_right _ ((Tensor.rankSumBound _ _).trans (Nat.add_le_add
    ((Nat.le_div_iff_mul_le (pow_pos hr 40)).mpr hbound)
    ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hd))))

end Q484.Mixed

import Q484.Readout.ShiftFixedPhysical
import Q484.CompareFull.ExpandAlphabet
import Q484.MixedFull.BoxRank
import Q484.MixedFull.RestoreBox

namespace Q484.ChartPhysical
open Q484.Readout Q484.Smooth Q484.CompareFull Q484.Arch Q484.Mixed
open scoped Classical Fin.CommRing
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {n N d : ℕ} [NeZero N] {G E L V : Type} [Group G] [AddCommGroup E]
    [DistribMulAction G E] [Field L] [AddCommGroup V] [Module ℂ V]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
local notation "X" => Multiplicative (FullGrid (Fin n) N)

theorem paperLeft (τ₀ : L →+* ℂ) (ζ : L) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    ∃ χ : X → X →* Lˣ, Function.Injective χ ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
    ∀ (τ : L →+* ℂ) (g : G) (κ : (ZMod N)ˣ),
    τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val →
    let q := dualGrid label hi ho Q hf g h κ
    let hq := dualGrid_bijective label hi ho Q hf g h κ
    ∀ (m J c : ℕ) (R T : ℝ), 1 ≤ R →
    let Y := JetIndex d J × X
    ∀ (left : BoundedFrequency d m → Matrix Y Y L),
    (∀ w, ∃ D E : Matrix Y Y ℂ, (left w).map τ =
      (show Matrix Y Y ℂ from shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1
        (fun x => physicalJet (N := N) h period t mark (fun j => -w.val j)
          (fullGridPerm label hi ho Q hf g x))) + D + E ∧
      D.rank * ⌊R⌋₊^31 ≤ c * Fintype.card Y ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E‖ ≤ (2:ℝ)^(-(m:ℝ)*R^T)) →
    ∃ bad : ℕ, (bad:ℝ) ≤ ((2:ℝ)^30*c)*(R^30)⁻¹*Fintype.card Y ∧
      ∀ {k : ℕ} {β : Type} [Fintype β] [DecidableEq β] (r : Fin k × β) w,
      ∃ D E : Matrix Y Y ℂ, (left w).map τ =
        frequencyIdeal τ (fun _ => χ) (fun _ => q) (fun _ => hq)
          (fun _ => shiftBasisMatrix h period t mark) J r w + D + E ∧
        D.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)) := by
  obtain ⟨χ,hinj,hmul,phys⟩ := shiftFixedPhysical label hi ho Q hf h period t mark τ₀ ζ hζ h₀
  refine ⟨χ,hinj,hmul,?_⟩
  intro τ g κ hκ q hq m J c R T hR Y left run
  let bad := c * Fintype.card Y / ⌊R⌋₊^31
  have hp : 0 < ⌊R⌋₊^31 := pow_pos (Nat.floor_pos.mpr hR) _
  refine ⟨bad,box_rank_decay hR ((Nat.le_div_iff_mul_le hp).mp le_rfl) le_rfl,?_⟩
  intro k β _ _ r w
  let e : Fin d ≃ Unit × Unit × Fin d :=
    ⟨fun i => ((),(),i), fun a => a.2.2, fun _ => rfl, fun _ => rfl⟩
  have he := phys τ g κ hκ hq J e w.val ((),())
  change frequencyIdeal τ (fun _ => χ) (fun _ => q) (fun _ => hq)
    (fun _ => shiftBasisMatrix h period t mark) J r w = _ at he
  obtain ⟨D,E,hout,hd,hE⟩ := run w
  refine ⟨D,E,?_,(Nat.le_div_iff_mul_le hp).mpr hd,?_⟩
  · rw [he]
    exact hout
  · intro i j
    rw [← neg_mul]
    exact (operator_entry E i j).trans hE

#print axioms paperLeft
end Q484.ChartPhysical

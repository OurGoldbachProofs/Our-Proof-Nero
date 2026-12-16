import Q484.Readout.ShiftFixedPhysical
import Q484.Smooth.GlobalShiftIdealBound
import Q484.Smooth.GlobalShiftJointField
import Q484.Smooth.GlobalShiftDecay
import Q484.Smooth.GlobalShiftMagnitude
import Q484.Smooth.GlobalShiftBad
import Q484.Smooth.GlobalShiftPrecision
namespace Q484.Smooth
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β K : Type} [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    {d N k n : ℕ} [NeZero N]

    {Γ E V : Type} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    [AddCommGroup V] [Module ℂ V]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
local notation "G" => Multiplicative (FullGrid (Fin n) N)

theorem globalShift_letters (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    {Ξ : Type} (e : Fin k ≃ α × β × Fin d) (b : Ξ → Fin k → ℤ)
    (J₀ M bad side : ℕ) (x P B D : ℝ) (hx : 2 ≤ x) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hM : ∀ i j, ‖shiftBasisMatrix h period t mark i j‖ ≤ D)
    (hfq : ∀ l j, ‖(b l j : ℂ)‖ ≤ B)
    (hbad : bad * ⌊x⌋₊ ^ 40 ≤ 2 * Fintype.card G)
    (hr : Fintype.card (α × β) ≤ ⌈x⌉₊ ^ 2)
    (hb : ∀ l, 2 * ⌈x⌉₊^3 * (5 * ∑ i, (b l i).natAbs) ≤ side)
    (hdecay : (2 * (d * (d * (B * D))) + 2) * (Fintype.card (α × β) : ℝ) + 3 * P ≤
      ((M / 4 : ℕ) : ℝ))
    (ψ : Γ → K →+* ℂ)
    (Z : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (hz : ∀ w σ, ∃ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (Z w).map (ψ σ) = (show Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ from shiftedJet (jetIndices d J₀) (globalJetOrder (FullGrid (Fin n) N) d J₀) 1
        (fun y => physicalJet (N := N) h period t mark
          (fun j => -b w.1 (e.symm (w.2.1,w.2.2,j))) (fullGridPerm label hi ho Q hf σ y))) + L + E₀ ∧
      L.rank ≤ bad * (jetIndices d J₀).card ∧ ∀ i j, ‖E₀ i j‖ ≤ (1/2 : ℝ)^(M/4)) :
    ∃ χ₀ : G → G →* Kˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    ∀ (g₀ : Γ) (κ : (ZMod N)ˣ),
    ψ g₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val →
    let τ := ψ g₀
    let χ := fun _ : α × β => χ₀
    let qG := fun _ : α × β => dualGrid label hi ho Q hf g₀ h κ
    let hqG := fun _ : α × β => dualGrid_bijective label hi ho Q hf g₀ h κ
    let M₀ := fun _ : α => shiftBasisMatrix h period t mark
    let B₂ := Real.exp (d * (d * (B * D)))
    let ε₂ := (1/2 : ℝ)^(M / 4)
    let R := ⌈x⌉₊
    bad * R^8 ≤ Fintype.card G ∧
    4 * R^3 * Fintype.card (α × β) ≤ R^8 ∧
    0 ≤ B₂ ∧ 0 ≤ ε₂ ∧
    (Fintype.card (α × β) : ℝ) * ε₂ * (B₂ + ε₂)^(Fintype.card (α × β) - 1) ≤
      (2 : ℝ)^(-3 * P) ∧
    ∀ {Λ T : Type} [DecidableEq Λ] [DecidableEq T]
      (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
      (A : Ξ → Matrix (Λ × ((T × (α × β → G)) × (α × β → JetIndex d J₀)))
        (Λ × ((T × (α × β → G)) × (α × β → JetIndex d J₀))) K),
      (∀ l, admissible l → ∀ f, letter l = Sum.inl f → b l = f ∧
        A l = globalBlocks (fun _ : Λ => globalShiftJointField T (fun a => Z (l,a)))) →
      ∀ l, admissible l → ∀ f, letter l = Sum.inl f →
      let P₀ := globalShiftIdeal τ J₀ χ qG hqG (fun t => M₀ t.1) e f
      2 * R^3 * (5 * ∑ i, (f i).natAbs) ≤ side ∧ (∀ a i j, ‖P₀ a i j‖ ≤ B₂) ∧
      ∃ Z₀ : α × β → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K,
        A l = globalBlocks (fun _ : Λ => globalShiftJointField T Z₀) ∧
        ∀ a, ∃ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
          (Z₀ a).map τ = P₀ a + L + E₀ ∧ L.rank ≤ bad * (jetIndices d J₀).card ∧
          ∀ i j, ‖E₀ i j‖ ≤ ε₂ := by
  obtain ⟨χ₀,hinj,hχ,hphys⟩ := shiftFixedPhysical label hi ho Q hf h period t mark τ₀ ζ hζ h₀
  refine ⟨χ₀,hinj,hχ,?_⟩
  intro g₀ κ hτ τ χ qG hqG M₀ B₂ ε₂ R
  have hx' : 2 ≤ ⌈x⌉₊ := by exact_mod_cast (hx.trans (Nat.le_ceil x))
  refine ⟨globalShift_bad_budget hx hbad, globalShift_register_budget hx' hr,
    (Real.exp_pos _).le, by unfold ε₂; positivity,
    globalShiftDecay _ M (d * (d * (B * D))) P (by positivity) hdecay, ?_⟩
  intro Λ T _ _ letter admissible A ha l hl f he
  obtain ⟨rfl,heq⟩ := ha l hl f he
  intro P₀
  refine ⟨hb l, globalShiftIdeal_bound τ J₀ χ qG hqG (fun a => M₀ a.1) e (b l) ?_,
    (fun a => Z (l,a)), heq, ?_⟩
  · intro a
    simpa only [Int.cast_neg] using globalShiftMatrixMagnitude (shiftBasisMatrix h period t mark)
      (fun j => -b l (e.symm (a.1,a.2,j))) hB
      (fun j => by rw [Int.cast_neg, norm_neg]; exact hfq l _) hM
  · intro a
    have hp := hphys τ g₀ κ hτ (hqG a) J₀ e (b l) a
    change P₀ a = _ at hp
    rw [hp]
    exact hz (l,a) g₀

end Q484.Smooth


import Q484.ChartPhysical.SignedBoxGrid
import Q484.Readout.ShiftStandard

namespace Q484.ChartPhysical
open Q484.Arch Q484.FourierCut Q484.Main Q484.Readout Q484.Smooth
open scoped Classical Fin.CommRing
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {n N : ℕ} [NeZero N] {Γ E : Type} [Group Γ] [AddCommGroup E]
    [DistribMulAction Γ E]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q) (g : Γ)
local notation "d" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "G" => Multiplicative (FullGrid (Fin n) N)

theorem paperBoxBasis (J : ℕ) (M D : Matrix (Fin d) (Fin d) ℂ) (hDM : D * M = 1)
    {B : ℝ} (hB : 1 ≤ B) (hM : ∀ i j, ‖M i j‖ ≤ B) (hD : ∀ i j, ‖D i j‖ ≤ B) :
    let point := fun y : G => Q484.FourierCut.gridPoint
      (flattenOne n N (fullGridPerm label hi ho Q hf g y.toAdd))
    let V := signedColumns J point (symbolDirections M)
      (frequency (N := N) (fun i : JetIndex d J => i.val))
    let W := frameLog d N J B
    ∃ U : Matrix (JetIndex d J × (Fin d → Fin N)) (JetIndex d J × G) ℂ,
      U * V = 1 ∧ V * U = 1 ∧ (∀ i j, ‖U i j‖ ≤ Real.exp (3*J*W)) ∧
        ∀ i j, ‖V i j‖ ≤ Real.exp (J*W) := by
  intro point V W
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : ζ ^ N = 1 := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one
  obtain ⟨χ,hχ,_,_,phases⟩ :=
    shiftFixed_flatten_both label hi ho Q hf (RingHom.id ℂ) ζ hζ rfl
  obtain ⟨κ,_,hκ⟩ := shiftStandardUnit (RingHom.id ℂ) ζ hζ rfl (RingHom.id ℂ)
  let f := dualGrid label hi ho Q hf g (flattenShift n) κ
  have hf' := dualGrid_bijective label hi ho Q hf g (flattenShift n) κ
  let q := (Equiv.ofBijective f hf').trans (Equiv.piCongrRight fun _ => gridResidueEquiv N)
  have hW : 0 ≤ W := Real.log_nonneg (le_max_left _ _)
  have hmaj : max (1 + d * (B * (N + (N:ℝ) * J)))
      (max ((J:ℝ) + d + 1 + J) ((d:ℝ)*B+B+1)) ≤ Real.exp W := by
    unfold W frameLog
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    exact le_max_right _ _
  obtain ⟨h₁,h₂,h₃⟩ := (max_le_iff.trans (and_congr_right fun _ => max_le_iff)).mp hmaj
  suffices hp : ∀ x y (a : Fin d → ℕ), (χ x y : ℂ) =
      realPhase (point y) (fun i => ((q x i).val : ℤ) + (N : ℤ) * a i) by
    obtain ⟨U,hUV,hVU,hU,hV⟩ := signedBasis J point χ q hχ hp M D hDM hB hM hD hW h₁ h₂ h₃
    refine ⟨U,hUV,hVU.trans ?_,hU,hV⟩
    ext i j
    by_cases he : i = j <;> simp [Matrix.one_apply,he]
  intro x y a
  let b := fun i => ((q x i).val : ℤ) + (N : ℤ) * a i
  have hb : (fun j => (b j : ZMod N)) = f x := by
    funext j
    change (((((f x j).val : ℤ) + (N : ℤ) * a j : ℤ)) : ZMod N) = _
    simp
  have he : (Equiv.ofBijective f hf').symm (f x) = x :=
    (Equiv.ofBijective f hf').symm_apply_apply x
  have h := phases (RingHom.id ℂ) g κ hκ hf' b y
  change (globalShiftChar χ f hf' (fun j => (b j : ZMod N)) y : ℂ) = _ at h
  unfold globalShiftChar at h
  rw [hb, he] at h
  exact h

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.paperBoxBasis

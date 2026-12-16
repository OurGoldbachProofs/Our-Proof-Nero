import Q484.Smooth.SimplexFree
import Q484.Smooth.GlobalSymbol

namespace Q484.Smooth
open Q484.Compression Q484.Corners
open scoped NumberField
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
noncomputable section
variable {α β σ K G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N : ℕ} [NeZero N]

def globalJet (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K)
    (q : α × β → G → Fin d → ZMod N)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N) :=
  jetLetter full m L J v (multiJetWord pattern) (multiCharacter χ)
    (fun _ g => ζ ^ (globalResidue l (fun r => q r (g r))).val)

def globalJetIdeal (τ : K →+* ℂ) (full : Finset σ) (m L J : ℕ)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ) (ζ : K)
    (M : α × β → Matrix (Fin d) (Fin d) ℂ) (q : α × β → G → Fin d → ZMod N)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (f : α × β → JetIndex d J × G) :=
  retainedMatrix full m L (polyMul (phaseCoupling (L + full.card * (m-1))
    (fun k => τ (ζ ^ (globalResidue l (fun r => q r (f r).2)).val) * expWeight k)
    (phase (allSelections α (β × Fin d)) (rowForm E)
      (fun i => let r := (i.1,i.2.1)
                simplexNode (M r) (q r (f r).2) (f r).1 i.2.2))))

set_option maxHeartbeats 6200000 in
theorem globalPhysical (τ : K →+* ℂ) (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (ζ : K) (hζ : ζ ^ N = 1)
    (M D : α × β → Matrix (Fin d) (Fin d) ℂ) (q : α × β → G → Fin d → ZMod N)
    (hDM : ∀ r, D r * M r = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (hD : ∀ r i j, ‖D r i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
    (den : ℕ) (hden : ∀ i j, (den : K) * v i j ∈ (integralClosure ℤ K).toSubring)
    {bound : ℝ} (hb : 0 ≤ bound) (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N) :
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    let C := multiJointC A (fun r => simplexSampleU τ (χ r) J (M r) (q r))
    let R := multiJointD A (fun r => simplexSampleD τ (χ r) J (D r) (q r))
    let Z := globalJet full m L J v χ ζ q l
    (∀ i j, IdealClears (Ideal.span {((Fintype.card (α × β → G) * den ^ T * T.factorial : ℕ) : 𝓞 K)})
      (Z i j)) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (Z i j)‖ ≤
      (1 + Fintype.card ↥(allSelections α (β × Fin d)) * (Fintype.card σ : ℝ) * bound *
      (1 + J : ℝ)^Fintype.card (α × β)) ^ T) ∧
    C * R = 1 ∧ R * C = 1 ∧
    (∀ i j, ‖C i j‖ ≤ Real.exp (J * H) ^ Fintype.card (α × β)) ∧
    (∀ i j, ‖R i j‖ ≤ simplexLoss d J B ^ Fintype.card (α × β)) ∧
    J * (Z.map τ - C * Matrix.blockDiagonal (globalJetIdeal τ full m L J E ζ M q l) * R).rank ≤
      Fintype.card (α × β) * d * T * Fintype.card ((A × (α × β → G)) × (α × β → JetIndex d J)) := by
  intro A T C R Z
  let z := fun (f : α × β → JetIndex d J × G) r => simplexNode (M r) (q r (f r).2) (f r).1
  let y := fun (g : α × β → G) r => q r (g r)
  let μ := fun (_ : A) g => ζ ^ (globalResidue l (y g)).val
  let phaseF := fun (f : α × β → JetIndex d J × G) => globalSymbol τ v ζ l (z f) (y (fun r => (f r).2))
  have hroot (a : A) (g : α × β → G) : ∃ n : ℕ, n ≠ 0 ∧ μ a g ^ n = 1 := by
    refine ⟨N, NeZero.ne N, ?_⟩
    dsimp only [μ]
    rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have heq : globalJetIdeal τ full m L J E ζ M q l = fun f => phaseAction full m L (phaseF f) :=
    funext fun f => (globalSymbol_matrix τ v full m L E hv ζ hζ l (z f) (y (fun r => (f r).2))).symm
  rw [heq]
  exact simplexFree τ hd full m L J v pattern χ hχ μ M D q hDM hB hM hD hH hr phaseF
    (fun _ f => (globalSymbol_exp τ v ζ hζ l (z f) (y (fun r => (f r).2))).symm)
    (fun f => globalDirection_word τ v (z f)) hroot den hden hb hall

end
end Q484.Smooth


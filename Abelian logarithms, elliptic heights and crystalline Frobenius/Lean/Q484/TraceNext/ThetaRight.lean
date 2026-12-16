import Q484.TraceNext.ThetaBlocks

namespace Q484.TraceNext
open Q484.Smooth Q484.Compression Q484.Corners
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
noncomputable section

private theorem thetaRoot {N : ℕ} [NeZero N] (s : ℤ) :
    (ZMod.stdAddChar (1 : ZMod N) ^ s) ^ N = 1 := by
  have hp (n : ℕ) : (ZMod.stdAddChar (1 : ZMod N)) ^ n = ZMod.stdAddChar (n : ZMod N) := by
    induction n with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, AddChar.map_add_eq_mul]
  rw [← zpow_natCast, ← zpow_mul, mul_comm s, zpow_mul, zpow_natCast, hp]
  simp [AddChar.map_zero_eq_one]

private theorem thetaRank {J R r t a b : ℕ} (hj : 0 < J)
    (hs : 4*R^3*t ≤ J) (hk : J*r ≤ a*(t*b)) :
    4*R^3*r ≤ a*b := by
  apply Nat.le_of_mul_le_mul_left _ hj
  calc
    J*(4*R^3*r) = 4*R^3*(J*r) := by ring
    _ ≤ 4*R^3*(a*(t*b)) := Nat.mul_le_mul_left _ hk
    _ = (4*R^3*t)*(a*b) := by ring
    _ ≤ J*(a*b) := Nat.mul_le_mul_right _ hs

variable {α β σ G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Group G] [Fintype G] [DecidableEq G]
    {d N : ℕ} [NeZero N]

/-- The two signed Fourier and differential couplings use the same change of
basis.  The coefficient matrix may have arbitrary complex entries. -/
theorem thetaRight (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ)
    (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
    (M D : α → Matrix (Fin d) (Fin d) ℂ) (q : α × β → G → Fin d → ZMod N)
    (hDM : ∀ r, D r * M r = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (hD : ∀ r i j, ‖D r i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (P : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (hJ : 0 < J) (R : ℕ)
    (hsize : 4*R^3*Fintype.card (α × β)*d*(L+full.card*(m-1)) ≤ J) :
    let Λ := Subtype P
    let A := RetainedBox full m L
    let C := multiJointC A (fun r : α × β => simplexSampleU (RingHom.id ℂ) (χ r) J (M r.1) (q r))
    let D₁ := multiJointD A (fun r : α × β => simplexSampleD (RingHom.id ℂ) (χ r) J (D r.1) (q r))
    let U := globalBlocksC Λ C
    let V := globalBlocksD Λ D₁
    U * V = 1 ∧ V * U = 1 ∧
    (∀ i j, ‖U i j‖ ≤ Real.exp (J * H) ^ Fintype.card (α × β)) ∧
    (∀ i j, ‖V i j‖ ≤ simplexLoss d J B ^ Fintype.card (α × β)) ∧
    ∀ s : ℤ,
    let Z := globalBlocks (fun l : Λ => globalJet full m L J
      (fun i j => (s : ℂ) * E i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ s) q l.val)
    let W := Matrix.blockDiagonal (fun p : Λ × (α × β → JetIndex d J × G) =>
      globalJetIdeal (RingHom.id ℂ) full m L J ((s : ℂ) • E)
        (ZMod.stdAddChar (1 : ZMod N) ^ s) (fun r => M r.1) q p.1.val p.2)
    4*R^3*(Z - U * W * V).rank ≤
      Fintype.card (Λ × ((A × (α × β → G)) × (α × β → JetIndex d J))) := by
  intro Λ A C D₁ U V
  have step (s : ℤ) := thetaBlocks (RingHom.id ℂ) hd full m L J
    (fun i j => (s : ℂ) * E i j) χ hχ _ (thetaRoot (N := N) s)
    (fun r => M r.1) (fun r => D r.1) q (fun r => hDM r.1)
    hB (fun r => hM r.1) (fun r => hD r.1) hH hr ((s : ℂ) • E)
    (fun _ _ => rfl) P hJ
  obtain ⟨hUV,hVU,hU,hV,_⟩ := step 1
  refine ⟨hUV,hVU,hU,hV,?_⟩
  intro s Z W
  rw [Fintype.card_prod]
  exact thetaRank (R := R) hJ (by simpa only [mul_assoc] using hsize)
    (step s).2.2.2.2

end
end Q484.TraceNext

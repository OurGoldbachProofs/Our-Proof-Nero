import Q484.Smooth.GlobalShiftLift
import Q484.Smooth.GlobalShiftIdeal
import Q484.Smooth.GlobalShiftRankBudget
import Q484.Smooth.FourierError
import Q484.Smooth.FourierTransform

namespace Q484.Smooth
open Q484.Corners Q484.Compression Q484.Arch
open scoped Classical
set_option maxHeartbeats 11000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
variable {α β G K : Type} [Group G] [Fintype G] [DecidableEq G] [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d N k : ℕ} [NeZero N]

theorem fourier_actual
    (τ : K →+* ℂ) (J : ℕ)
    (χ : α × β → G → G →* Kˣ) (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin k ≃ α × β × Fin d) (L : ℕ) (c : α × β → (Fin d → ℤ) → ℂ)
    {Λ Λ₀ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Λ₀] [DecidableEq Λ₀]
    (p : Λ₀ ≃ Λ) (T : Type) [Fintype T] [DecidableEq T]
    (hqmul : ∀ r a c, q r (a * c) = q r a + q r c)
    (hχ : ∀ r a c, χ r (a * c) = χ r a * χ r c)
    (C D : Matrix T T ℂ) (h : C * D = 1)
    (Z : α × β → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (r side bad : ℕ) (hbad : bad * r ^ 8 ≤ Fintype.card G)
    (hr : 4 * r^3 * Fintype.card (α × β) ≤ r^8)
    (hp : 0 < side) (hs : side ≤ N) (hb : 4 * r^3 * (4*k*L) ≤ side)
    {mass bound : ℝ} (hc : ∀ a, (∑ u ∈ retainedModes d L, ‖c a u‖) ≤ mass)
    (hm : mass ^ Fintype.card (α × β) ≤ bound)
    {B ε δ : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hδ : (Fintype.card (α × β) : ℝ) * ε * (B + ε)^(Fintype.card (α × β) - 1) ≤ δ) :
    let P := fun a => fourierRegister τ J (χ a) (q a) (hq a) (M a) L (c a)
    let X := Λ₀ × ((T × (α × β → G)) × (α × β → JetIndex d J))
    let f := p.prodCongr (Equiv.refl ((T × (α × β → G)) × (α × β → JetIndex d J)))
    let U := (globalBlocksC Λ (multiJointC T (fun a => simplexSampleU τ (χ a) J (M a) (q a)))).submatrix f id
    (∀ a i j, ‖P a i j‖ ≤ B) →
    (∀ a, ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (Z a).map τ = P a + L + E ∧ L.rank ≤ bad * (jetIndices d J).card ∧ ∀ i j, ‖E i j‖ ≤ ε) →
    ∀ R : Matrix (T × Λ × (α × β → JetIndex d J × G)) X ℂ, U * R = 1 → R * U = 1 →
    let F := Equiv.prodCongr (Equiv.refl Λ) (jetBoxEquiv q hq e J)
    let V := (U * Matrix.blockDiagonal (fun _ : Λ × (α × β → JetIndex d J × G) => C)).submatrix id (Prod.map id F)
    let A := (Matrix.blockDiagonal (fun _ : Λ × (α × β → JetIndex d J × G) => D) * R).submatrix (Prod.map id F) id
    ∃ mat : Matrix ((α × β → JetIndex d J) × (Fin k → Fin N))
        ((α × β → JetIndex d J) × (Fin k → Fin N)) ℂ,
      (∀ i j, mat i j ≠ 0 → subboxOrigin e side i = subboxOrigin e side j) ∧
      (∀ i j, ‖mat i j‖ ≤ bound) ∧
      ∃ B₀ E : Matrix X X ℂ,
        (globalBlocks (fun _ : Λ₀ => globalShiftJointField T Z)).map τ -
          V * registerShift T (registerShift Λ mat) * A = B₀ + E ∧
        2 * r^3 * B₀.rank ≤ Fintype.card X ∧ ∀ i j, ‖E i j‖ ≤ δ := by
  intro P X f U hP hZ R hUR hRU F V A
  obtain ⟨B₀,E,he,hl,hE⟩ := globalShift_lift Λ₀ T τ Z P hB hε hP hZ
  have hw := globalShift_rank_budget Λ₀ T (α × β) G d J r bad hbad hr
  let s := (Finset.univ : Finset (α × β → ↥(retainedModes d L)))
  let coeff := fun a : α × β → ↥(retainedModes d L) => ∏ j, c j (a j).val
  let shift := fun a : α × β → ↥(retainedModes d L) => fourierTransformShift e a
  let omitted := fun z : Fin k → Fin N => z ∈ fourierBad N side L
  have hu (a : α × β → ↥(retainedModes d L)) (j : Fin k) : (shift a j).natAbs ≤ L := by
    have hh := (retainedModes_mem.mp (a ((e j).1,(e j).2.1)).property) (e j).2.2
    simp only [shift, fourierTransformShift, Int.natAbs_neg]
    exact_mod_cast (show (↑((a ((e j).1,(e j).2.1)).val (e j).2.2).natAbs : ℤ) ≤ (L : ℤ) by rw [Int.natCast_natAbs]; exact hh)
  refine ⟨∑ a ∈ s, coeff a • fourierMode (α × β → JetIndex d J) omitted (shift a), ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    exact hij (fourierMode_sum_zero e side omitted s coeff shift
      (fun a _ x hx => (fourierBad_inside hp (shift a) (hu a) x hx).2) i j hne)
  · intro i j
    exact (fourierMode_sum_norm _ omitted s coeff shift i j).trans
      ((fourierTensor_mass L c hc).trans hm)
  · obtain ⟨B₁,heq,hrank⟩ := fourier_error (jetBoxEquiv q hq e J) U R C D h hUR hRU
      _ _ B₀ E he r side L hp hs ((Nat.mul_le_mul_left _ hl).trans hw) hb s coeff shift
      (fun i a y w x hx => fourierTransform_relabel τ J χ q hq M e p T hqmul hχ L c i a y w x
        (fun z => (fourierBad_inside hp (shift z) (hu z) x hx).1))
    exact ⟨B₁,E,heq,hrank,fun i j => (hE i j).trans hδ⟩

end Q484.Smooth


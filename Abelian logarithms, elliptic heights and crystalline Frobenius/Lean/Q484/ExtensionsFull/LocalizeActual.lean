import Q484.ExtensionsFull.LocalizeLift
import Q484.ExtensionsFull.LocalizeProduct
import Q484.ExtensionsFull.LocalizeError
import Q484.ExtensionsFull.LocalizeSupport
import Q484.Smooth.GlobalShiftLift
import Q484.Smooth.GlobalShiftIdeal
import Q484.Smooth.GlobalShiftRankBudget
import Q484.Smooth.FourierError
import Q484.Smooth.FourierTransform

namespace Q484.ExtensionsFull
open Q484.Smooth
open Q484.Corners Q484.Compression Q484.Arch
open scoped Classical
set_option maxHeartbeats 11000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
variable {α β G K : Type} [Group G] [Fintype G] [DecidableEq G] [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d N k : ℕ} [NeZero N]

theorem localized_actual
    (τ : K →+* ℂ) (J : ℕ)
    (χ : α × β → G → G →* Kˣ) (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin k ≃ α × β × Fin d) (L : ℕ)
    (P W : α × β → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (hPW : ∀ r, P r * simplexSampleU τ (χ r) J (M r) (q r) =
      simplexSampleU τ (χ r) J (M r) (q r) * W r)
    (hsupp : ∀ r a b, W r a b ≠ 0 → ∀ i,
      (((q r a.2 i).val : ℤ) + N * (a.1.val i : ℤ) -
       ((q r b.2 i).val + N * (b.1.val i : ℤ))).natAbs ≤ L)
    {Λ Λ₀ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Λ₀] [DecidableEq Λ₀]
    (p : Λ₀ ≃ Λ) (T : Type) [Fintype T] [DecidableEq T]
    (C D : Matrix T T ℂ) (h : C * D = 1)
    (Z : α × β → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (r side bad : ℕ) (hbad : bad * r ^ 8 ≤ Fintype.card G)
    (hr : 4 * r^3 * Fintype.card (α × β) ≤ r^8)
    (hp : 0 < side) (hs : side ≤ N) (hb : 4 * r^3 * (4*k*L) ≤ side)
    {mass bound : ℝ} (hc : ∀ a i j, ‖W a i j‖ ≤ mass) (hbound : 0 ≤ bound)
    (hm : mass ^ Fintype.card (α × β) ≤ bound)
    {B ε δ : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hδ : (Fintype.card (α × β) : ℝ) * ε * (B + ε)^(Fintype.card (α × β) - 1) ≤ δ) :
    let X := Λ₀ × ((T × (α × β → G)) × (α × β → JetIndex d J))
    let f := p.prodCongr (Equiv.refl ((T × (α × β → G)) × (α × β → JetIndex d J)))
    let U := (globalBlocksC Λ (multiJointC T (fun a => simplexSampleU τ (χ a) J (M a) (q a)))).submatrix f id
    (∀ a i j, ‖(Z a).map τ i j‖ ≤ B) →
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
  intro X f U hP hZ R hUR hRU F V A
  obtain ⟨B₀,E,he,hl,hE⟩ := localize_lift Λ₀ T τ Z P hB hε hP hZ
  have hw := globalShift_rank_budget Λ₀ T (α × β) G d J r bad hbad hr
  let g := jetBoxEquiv q hq e J
  let full := (jointMatrix W).submatrix g g
  let mat := Matrix.of fun i j => if j.2 ∈ fourierBad N side L then 0 else full i j
  refine ⟨mat, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hh : j.2 ∈ fourierBad N side L
    · exact (hij (by simp [mat,hh])).elim
    · exact localized_support q hq e W hsupp hp i j hh (by simpa [mat,hh,full,g] using hij)
  · intro i j
    by_cases hh : j.2 ∈ fourierBad N side L
    · simpa [mat,hh] using hbound
    simp only [mat,Matrix.of_apply,ite_eq_right hh,full,Matrix.submatrix_apply,jointMatrix,piMatrix_apply,norm_prod]
    apply le_trans _ hm
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => hc a _ _)
  · obtain ⟨B₁,heq,hrank⟩ := localized_error g U R C D h hUR hRU _ _ B₀ E he
      r side L hp hs ((Nat.mul_le_mul_left _ hl).trans hw) hb mat (by
        intro i a y w x hx
        have eq := localized_product p T P (fun a => simplexSampleU τ (χ a) J (M a) (q a)) W hPW g
        rw [eq]
        rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ => by simp [mat,registerShift,hx,full,U,f])
    exact ⟨B₁,E,heq,hrank,fun i j => (hE i j).trans hδ⟩
end Q484.ExtensionsFull



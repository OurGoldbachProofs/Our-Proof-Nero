import Q484.Smooth.GlobalShiftMain
import Q484.Smooth.GlobalActiveUniform
import Q484.Smooth.GlobalShiftIdeal

namespace Q484.Smooth
open Q484.Corners Q484.Compression
open scoped Kronecker Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6400000

theorem globalShiftUniform_ideal {α β G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d N k n : ℕ} [NeZero N] (A : Type) [Fintype A] [DecidableEq A]
    (τ : K →+* ℂ) (J : ℕ) (χ : α × β → G → G →* Kˣ)
    (q : α × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin n ≃ α × β × Fin d) (ι : Fin k ↪ Fin n) (u : Fin k → ℤ)
    (hqmul : ∀ r a c, q r (a * c) = q r a + q r c)
    (hχ : ∀ r a c, χ r (a * c) = χ r a * χ r c)
    (D : Matrix (α × β → JetIndex d J × G) (α × β → JetIndex d J × G) ℂ) :
    let U := fun r => simplexSampleU τ (χ r) J (M r) (q r)
    let L := globalShiftIdeal τ J χ q hq M e (activeShift ι u)
    let fr := globalRegister q hq e (uniformPick ι) J
    jointMatrix U * D = 1 →
    (((1 : Matrix A A ℂ) ⊗ₖ jointMatrix L) - globalShiftBlock A fr (jointMatrix U) D u).rank ≤
      Fintype.card A * (Fintype.card ((α × β → JetIndex d J) × (Fin (n-k) → Fin N)) *
        (N^(k-1) * ∑ i, (u i).natAbs)) := by
  intro U L fr hD
  apply globalShiftMain_rank fr u (jointMatrix U) D hD
  rintro i a ⟨w,v⟩ x hx
  have hfr (y : Fin k → Fin N) : fr ((w,v),y) =
      jetBoxEquiv q hq e J (w,activeGrid ι N (v ∘ activeRestEquiv ι,y)) := by
    change jetBoxEquiv q hq e J (w,registerSplit N (uniformPick ι) (v,y)) = _
    rw [uniformPick_grid]
  rw [hfr,hfr]
  have hinside : activeGrid ι N (v ∘ activeRestEquiv ι,x) ∉ crossingRows N (-activeShift ι u) := by
    rw [← activeShift_neg]
    exact activeGrid_inside ι (-u) (v ∘ activeRestEquiv ι) x hx
  have hcol := globalShiftIdeal_inside τ J χ q hq M e (activeShift ι u) Unit A hqmul hχ
    ((),(multiJointRows A (α × β) G d J).symm i) a () w (activeGrid ι N (v ∘ activeRestEquiv ι,x)) hinside
  rw [globalShiftProduct, ← activeShift_neg, activeGrid_shift] at hcol
  simp only [globalBlocksC, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
    globalBlocksIndex, Equiv.coe_fn_mk, Prod.swap, ite_true, multiJointC,
    Equiv.apply_symm_apply, id_eq] at hcol
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hm : jointMatrix L * jointMatrix U = jointMatrix (fun r => L r * U r) := by
    unfold jointMatrix
    rw [piMatrix_mul]
  rw [hm]
  exact hcol

end Q484.Smooth


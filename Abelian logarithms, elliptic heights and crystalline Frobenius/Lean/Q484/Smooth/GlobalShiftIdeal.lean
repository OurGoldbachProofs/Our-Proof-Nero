import Q484.Smooth.GlobalShiftProduct
import Q484.Smooth.GlobalShiftFourier
import Q484.Smooth.GlobalShiftLetter
import Q484.Smooth.GlobalShiftNode

namespace Q484.Smooth
open Q484.Corners Q484.Compression Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096

variable {α β G K : Type} [Group G] [Fintype G] [DecidableEq G] [Field K]
    {d N k : ℕ} [NeZero N] (τ : K →+* ℂ) (J : ℕ)
    (χ : α × β → G → G →* Kˣ) (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin k ≃ α × β × Fin d) (b : Fin k → ℤ)

def globalShiftIdeal (r : α × β) :=
  globalShiftLetter J
    (fun y => τ (globalShiftChar (χ r) (q r) (hq r)
      (fun i => -(b (e.symm (r.1,r.2,i)) : ZMod N)) y : K))
    (M r *ᵥ (fun i => -(b (e.symm (r.1,r.2,i)) : ℂ)))

theorem globalShiftIdeal_inside [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Λ A : Type) [Fintype Λ] [DecidableEq Λ] [Fintype A] [DecidableEq A]
    (hqmul : ∀ r a c, q r (a * c) = q r a + q r c)
    (hχ : ∀ r a c, χ r (a * c) = χ r a * χ r c) :
    let L := globalShiftIdeal τ J χ q hq M e b
    let U := globalBlocksC Λ (multiJointC A (fun r => simplexSampleU τ (χ r) J (M r) (q r)))
    ∀ i a y w x, x ∉ crossingRows N (-b) →
      (globalBlocks (fun _ : Λ => globalShiftJoint A L) * U) i (a,y,jetBoxEquiv q hq e J (w,x)) =
        U i (a,y,jetBoxEquiv q hq e J (w,shiftLetters N (-b) x)) := by
  intro L U
  apply globalShiftProduct_inside Λ A q hq e b L (fun r => simplexSampleU τ (χ r) J (M r) (q r))
  intro r f g hf i
  let t := fun j : Fin d => b (e.symm (r.1,r.2,j))
  refine globalShiftLetter_column τ (χ r) J (M r) (q r) _ _ f g ?_ ?_ i
  · exact simplexP_shift τ (χ r) (q r) (hq r) (hqmul r) (hχ r)
      (globalShiftResidue_one (q r) t (f := f) (f' := g) hf)
  · exact globalShiftNode_one (M r) (q r) t (f := f) (f' := g) hf
theorem globalShiftIdeal_relabel [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {Λ Λ₀ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Λ₀] [DecidableEq Λ₀]
    (p : Λ₀ ≃ Λ) (A : Type) [Fintype A] [DecidableEq A]
    (hqmul : ∀ r a c, q r (a * c) = q r a + q r c)
    (hχ : ∀ r a c, χ r (a * c) = χ r a * χ r c) :
    let L := globalShiftIdeal τ J χ q hq M e b
    let f := p.prodCongr (Equiv.refl ((A × (α × β → G)) × (α × β → JetIndex d J)))
    let U := globalBlocksC Λ (multiJointC A (fun r => simplexSampleU τ (χ r) J (M r) (q r)))
    ∀ i a y w x, x ∉ crossingRows N (-b) →
      (globalBlocks (fun _ : Λ₀ => globalShiftJoint A L) * U.submatrix f id)
        i (a,y,jetBoxEquiv q hq e J (w,x)) =
        U (f i) (a,y,jetBoxEquiv q hq e J (w,shiftLetters N (-b) x)) := by
  intro L f U i a y w x hx
  have he : globalBlocks (fun _ : Λ₀ => globalShiftJoint A L) =
      (globalBlocks (fun _ : Λ => globalShiftJoint A L)).submatrix f f := by
    ext ⟨l,u⟩ ⟨j,v⟩ : 1
    simp [f,globalBlocks,Matrix.blockDiagonal_apply]
  rw [he, ← Spectral.gaugeSubmatrixMul f f id]
  exact globalShiftIdeal_inside τ J χ q hq M e b Λ A hqmul hχ (f i) a y w x hx

end
end Q484.Smooth

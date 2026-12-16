import Q484.CompareFull.HeightMap
import Q484.TraceNext.LiftPassive

namespace Q484.CompareFull
open Q484.Smooth Q484.Corners Q484.Compression Q484.TraceNext
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

section
variable {K I G A : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A]
    (T Y : Type) [DecidableEq T] [DecidableEq Y]

local notation "Rows" => (Y × ((T × (I → G)) × (I → A)))

noncomputable def fieldOriginalShift (i : I) (M : Matrix (A × G) (A × G) K) :
    Matrix Rows Rows K :=
  Matrix.of fun x y =>
    let a := originalEquiv T Y I G A x
    let b := originalEquiv T Y I G A y
    if a.1 = b.1 then
      if a.2.1 = b.2.1 then
        if ∀ j, j ≠ i → a.2.2 j = b.2.2 j then M (a.2.2 i) (b.2.2 i) else 0
      else 0
    else 0

theorem transport_field_shift {T Y : Type} [DecidableEq T] [DecidableEq Y]
    (τ : K →+* ℂ) (i : I) (M : Matrix (A × G) (A × G) K) :
    (fieldOriginalShift T Y i M).map τ = originalShift T Y i (M.map τ) := by
  ext x y : 1
  simp only [fieldOriginalShift, originalShift, registerShift, Matrix.submatrix_apply,
    Matrix.of_apply, Matrix.map_apply, liftOne_apply]
  split_ifs <;> simp
end

theorem transport_field_right {α β σ G K : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Group G] [Fintype G] [DecidableEq G] [Field K] {N d : ℕ} [NeZero N]
    (τ : K →+* ℂ) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K)
    (q : α × β → G → Fin d → ZMod N) (s : ℤ)
    (χτ : α × β → G → G →* ℂˣ) (hχ : ∀ r a b, (χτ r a b : ℂ) = τ (χ r a b : K))
    (κ : (ZMod N)ˣ) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    {P : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop} [DecidableEq (Subtype P)]
    (w : ↥(allSelections α (β × Fin d)) → σ → ℂ) (hv : ∀ i j, τ (v i j) = w i j) :
    (globalBlocks (fun x : Subtype P =>
      globalJet full m L J (fun i j => (s : K)*v i j) χ (ζ ^ s) q x.val)).map τ =
    globalBlocks (fun x : Subtype P =>
      globalJet full m L J (fun i j => (s : ℂ)*w i j) χτ (ZMod.stdAddChar κ.val ^ s) q x.val) := by
  rw [heightGlobalBlocks]
  congr 1
  funext x
  rw [heightGlobalJet τ full m L J _ χ _ q x.val χτ hχ]
  simp only [map_mul, map_intCast, hv, map_zpow₀, hζ]

#print axioms transport_field_shift
#print axioms transport_field_right
end Q484.CompareFull

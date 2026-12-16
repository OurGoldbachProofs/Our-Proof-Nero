import Q484.Upper.MaskWordReceiving
import Q484.General.MovingMaskPolynomial
import Q484.Tensor.LocalPath
noncomputable section
namespace Q484.General
open Q484.Smooth Q484.Local Q484.Upper Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {α β σ K G Ξ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

open MvPolynomial
open Q484.Tensor
variable {V F : Type} [NormedField F]


local notation "X₀" => (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))

theorem movingMaskReceiving
    (Apoly : Ξ → Matrix X₀ X₀ (MvPolynomial V K))
    (corr : Matrix X₀ X₀ K)
    (U₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (U : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (ρ : K →+* F) (x : V → F) (L : List Ξ) {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hleft : ∀ l, (letter l).isLeft = true →
      letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr =
        globalBlocks (fun _ : Subtype P₀ =>
          globalShiftJointField (RetainedBox full m J) (fun r : α × β => Z₀ (l,r) * U₀)))
    (hU : ∀ l ∈ L, (letter l).isLeft = true → ∀ r i j,
      localPair M δ (ρ ((Z₀ (l,r) * U₀) i j)) (eval x (MvPolynomial.map ρ (U (l,r) i j))))
    (he : ∀ l, (letter l).isLeft = false → (Apoly l).map (eval₂Hom ρ x) =
      (letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l).map ρ)
    (hm : ∀ l ∈ L, (letter l).isLeft = false → ∀ i j,
      ‖ρ ((letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr) i j)‖ ≤ M) :
    let raw := fun l => letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr
    let poly := (L.map (movingMaskPolynomial P₀ full m J J₀ letter Apoly corr U)).prod
    let b := max 1 (Fintype.card X₀ : ℝ) * M^(Fintype.card (α × β) + 1)
    ∀ i j, localPair (b^L.length)
      ((L.length : ℝ) * (δ * (Fintype.card (α × β) : ℝ) * M^Fintype.card (α × β)) * b^L.length)
      (ρ ((L.map raw).prod i j)) (eval x (MvPolynomial.map ρ (poly i j))) := by
  intro raw poly b i j
  letI : Algebra K F := ρ.toAlgebra
  let key := fun i : X₀ => (i.1,i.2.1.1)
  let row := fun (i : X₀) r => (i.2.2 r,i.2.1.2 r)
  let left := fun l => (letter l).isLeft
  let B := fun a => Matrix.of fun i j => ρ ((Z₀ a * U₀) i j)
  let U' := fun a => ((U a).map (MvPolynomial.map ρ)).map (eval x)
  let mask := fun l => (raw l).map ρ
  have ef : mask = fusedLetter left key row B mask := by
    funext l
    ext a b
    cases hl : (letter l).isLeft with
    | false => simp [fusedLetter, left, hl]
    | true =>
      unfold mask raw
      rw [hleft l hl]
      by_cases he : a.1 = b.1 <;> by_cases hf : a.2.1.1 = b.2.1.1 <;>
        simp [fusedLetter, left, hl, key, row, B, Matrix.of_apply, globalBlocks, Matrix.blockDiagonal_apply,
          globalShiftJointField_apply, Prod.mk.injEq, he, hf, map_prod]
  have ew : (L.map raw).prod.map ρ = (L.map (fusedLetter left key row B mask)).prod := by
    rw [polyWordMap]
    exact congrArg (fun A : Ξ → Matrix X₀ X₀ F => (L.map A).prod) ef
  have ep : (poly.map (MvPolynomial.map ρ)).map (eval x) =
      (L.map (fusedLetter left key row U' mask)).prod := by
    unfold poly
    rw [polyWordMap, polyWordMap]
    apply congrArg (fun A : Ξ → Matrix X₀ X₀ F => (L.map A).prod)
    funext l
    cases hl : (letter l).isLeft with
    | true =>
      ext i j
      by_cases ha : i.1 = j.1 <;> by_cases hb : i.2.1.1 = j.2.1.1 <;>
        simp [movingMaskPolynomial, fusedLetter, left, key, row, U', hl, map_prod, ha, hb]
    | false =>
      have hp : (Apoly l * corr.map C).map (eval₂Hom ρ x) = (raw l).map ρ := by
        have hd : (corr.map (C : K →+* MvPolynomial V K)).map (eval₂Hom ρ x) = corr.map ρ := by
          ext i j
          simp
        unfold raw
        have mult : (Apoly l * corr.map (C : K →+* MvPolynomial V K)).map (eval₂Hom ρ x) =
            (Apoly l).map (eval₂Hom ρ x) * (corr.map C).map (eval₂Hom ρ x) := by
          ext i j
          simp [Matrix.mul_apply, map_sum]
        rw [mult, he l hl, hd]
        ext i j
        simp [Matrix.mul_apply, map_sum]
      ext i j
      simp only [movingMaskPolynomial, Matrix.map_apply, fusedLetter, Matrix.of_apply,
        hl, left, Bool.false_eq_true, ite_false, mask, ← eval₂_eq_eval_map]
      exact congrFun (congrFun hp i) j
  change localPair _ _ ((L.map raw).prod.map ρ i j)
    (((poly.map (MvPolynomial.map ρ)).map (eval x)) i j)
  rw [ew, ep]
  exact fusedWordNorm left key row B U' mask L hM hδ hU hm i j

end Q484.General



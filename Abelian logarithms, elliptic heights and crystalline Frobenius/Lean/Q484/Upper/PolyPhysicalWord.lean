import Q484.Upper.PolyPhysical
import Q484.Upper.PolyAssemblyNorm
import Q484.Upper.PolyWordEval
import Q484.General.PhysicalWordReplacement
noncomputable section
namespace Q484.Upper
open Q484.Smooth Q484.Local Q484.General Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 1600000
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
variable {V F : Type} [NormedField F] [Algebra K F]

def physicalPolynomial
    (U : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K)) :=
  let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
  polyAssembly (fun l => (letter l).isLeft) (fun i : X => (i.1,i.2.1.1))
    (fun (i : X) r => (i.2.2 r,i.2.1.2 r)) U (letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q)

theorem physicalWordApprox
    (U : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (x : V → F)
    (B : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    (L : List Ξ) {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hU : ∀ l ∈ L, (letter l).isLeft = true → ∀ r i j,
      ‖B (l,r) i j‖ + δ ≤ M ∧
      ‖B (l,r) i j - eval x (MvPolynomial.map (algebraMap K F) (U (l,r) i j))‖ ≤ δ)
    (hm : ∀ l ∈ L, (letter l).isLeft = false → ∀ i j,
      ‖algebraMap K F (letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l i j)‖ ≤ M) :
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    let word := (L.map (localPhysicalLetter P₀ full m J J₀ letter s Z₀ w χ ζ Q (algebraMap K F) B)).prod
    let poly := (L.map (physicalPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q U)).prod
    let b := max 1 (Fintype.card X : ℝ) * M^(Fintype.card (α × β) + 1)
    ∀ i j, ‖word i j‖ ≤ b^L.length ∧
      ‖word i j - eval x (MvPolynomial.map (algebraMap K F) (poly i j))‖ ≤
      (L.length : ℝ) * (δ * (Fintype.card (α × β) : ℝ) * M^Fintype.card (α × β)) * b^L.length := by
  intro X word poly b i j
  let mask := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q
  let key := fun i : X => (i.1,i.2.1.1)
  let row := fun (i : X) r => (i.2.2 r,i.2.1.2 r)
  let U' := fun a => ((U a).map (MvPolynomial.map (algebraMap K F))).map (eval x)
  have h := fusedWordNorm (fun l => (letter l).isLeft) key row B U'
    (fun a => (mask a).map (algebraMap K F)) L hM hδ (by
      intro l hl hleft r i j
      obtain ⟨hm₀,he⟩ := hU l hl hleft r i j
      refine ⟨(le_add_of_nonneg_right hδ).trans hm₀,?_,he⟩
      have ht := norm_add_le (B (l,r) i j) (U' (l,r) i j - B (l,r) i j)
      rw [add_sub_cancel, norm_sub_rev] at ht
      exact ht.trans ((add_le_add_right he _).trans hm₀)) hm i j
  have ev := polyAssembly_eval (fun l => (letter l).isLeft) key row U mask
    (Equiv.refl _) (Equiv.refl _) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) x
  have equality : (poly.map (MvPolynomial.map (algebraMap K F))).map (eval x) =
      (L.map (fusedLetter (fun l => (letter l).isLeft) key row U'
        (fun a => (mask a).map (algebraMap K F)))).prod := by
    unfold poly
    rw [polyWordEvalProd]
    exact congrArg (fun a : Ξ → Matrix X X F => (L.map a).prod) (funext ev)
  unfold word
  rw [physicalLetter_fused]
  refine ⟨h.1,?_⟩
  have e := congrArg (fun A : Matrix X X F => A i j) equality
  simp only [Matrix.map_apply] at e
  rw [e]
  exact h.2.2

end Q484.Upper

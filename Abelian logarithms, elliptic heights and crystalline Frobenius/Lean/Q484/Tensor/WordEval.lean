import Q484.Tensor.WordMap
import Q484.Smooth.Family

namespace Q484.Tensor
open MvPolynomial Q484.Smooth
open scoped NumberField

variable {I J W U V K Z : Type*} [Fintype I] [DecidableEq I] [Field K]

theorem weightedWords_eval (x : V → K) (s : Finset W) (w : W → K) (c : Matrix I J K)
    (letters : W → List U) (A : U → Matrix I I (MvPolynomial V K))
    (D : W → Matrix I J (MvPolynomial V K)) :
    (weightedWords s (fun k => C (w k)) (c.map C) letters A D).map (eval x) =
      weightedWords s w c letters (fun u => (A u).map (eval x))
        (fun k => (D k).map (eval x)) := by
  rw [weightedWords_map]
  have hc : (c.map (C : K →+* MvPolynomial V K)).map (eval x) = c := by
    ext i j
    simp
  simp only [hc, eval_C]

theorem weightedWords_chain_eval (x : V → K) (zs : List Z)
    (s : Z → Finset W) (w : Z → W → K) (c : Z → Matrix I I K)
    (letters : Z → W → List U) (last : Z → W → U)
    (L : U → Matrix I I (MvPolynomial V K)) (D : Matrix I J (MvPolynomial V K)) :
    ((zs.map fun z => weightedWords (s z) (fun k => C (w z k)) ((c z).map C)
      (letters z) L (fun k => L (last z k))).prod * D).map (eval x) =
      (zs.map fun z => weightedWords (s z) (w z) (c z) (letters z)
        (fun u => (L u).map (eval x)) (fun k => (L (last z k)).map (eval x))).prod *
        D.map (eval x) := by
  rw [pathValuesMap]
  simp only [List.map_map, Function.comp_def, weightedWords_eval]

/-- A single denominator works at every node, with one contribution
per station and one for the rectangular endpoint. -/
theorem weightedWords_family [NumberField K] {α N : Type*}
    (den : α → Ideal (𝓞 K)) (r : Finset α) (x : N → V → K) (zs : List Z)
    (s : Z → Finset W) (w : Z → W → K) (c : Z → Matrix I I K)
    (letters : Z → W → List U) (last : Z → W → U)
    (L : U → Matrix I I (MvPolynomial V K)) (D : Matrix I J (MvPolynomial V K))
    (B : ℝ) (hne : ∀ a ∈ r, den a ≠ ⊥) :
    let station := fun a z => weightedWords (s z) (w z) (c z) (letters z)
      (fun u => (L u).map (eval (x a))) (fun k => (L (last z k)).map (eval (x a)))
    let chain := (zs.map fun z => weightedWords (s z) (fun k => C (w z k)) ((c z).map C)
      (letters z) L (fun k => L (last z k))).prod * D
    (∀ a i j, ∃ b ∈ r, IdealClears (den b) (eval (x a) (D i j))) →
    (∀ a, ∀ z ∈ zs, ∀ i j, ∃ b ∈ r, IdealClears (den b) (station a z i j)) →
    (∀ σ : K →+* ℂ, ∀ a i j, ‖σ (eval (x a) (D i j))‖ ≤ B) →
    (∀ σ : K →+* ℂ, ∀ a, ∀ z ∈ zs, ∀ i j, ‖σ (station a z i j)‖ ≤ B) →
    ∃ E : Ideal (𝓞 K), E ≠ ⊥ ∧
      normalizedLogNorm E = ((zs.length + 1 : ℕ) : ℝ) * ∑ b ∈ r, normalizedLogNorm (den b) ∧
      (∀ a i j, IdealClears E (eval (x a) (chain i j))) ∧
      ∀ σ : K →+* ℂ, ∀ a i j, ‖σ (eval (x a) (chain i j))‖ ≤
        (Fintype.card I : ℝ) ^ zs.length * B ^ (zs.length + 1) := by
  intro station chain hd hl hd' hl'
  have heq (a : N) (i : I) (j : J) :
      eval (x a) (chain i j) = ((zs.map (station a)).prod * D.map (eval (x a))) i j :=
    congrArg (fun M : Matrix I J K => M i j)
      (weightedWords_chain_eval (x a) zs s w c letters last L D)
  simp only [heq]
  have H := sampleFamilySize den r (fun a => zs.map (station a))
    (fun a => D.map (eval (x a))) (zs.length + 1) B hne (by simp) hd
    (by
      intro a A hA
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hA
      exact hl a z hz) hd' (by
      intro σ a A hA
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hA
      exact hl' σ a z hz)
  simpa only [List.length_map] using H

end Q484.Tensor

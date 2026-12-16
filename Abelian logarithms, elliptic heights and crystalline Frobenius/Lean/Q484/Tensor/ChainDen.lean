import Q484.Tensor.WordDen

namespace Q484.Tensor
open NumberField Q484.Smooth

theorem chain_word_clear {K I J W U Z α : Type} [Field K] [NumberField K]
    [Fintype I] [DecidableEq I] (den : α → Ideal (𝓞 K)) (a : Finset α)
    (zs : List Z) (s : Z → Finset W) (w : Z → W → K) (c : Z → Matrix I I K)
    (letters : Z → W → List U) (last : Z → W → U) (op : U → Matrix I I K)
    (se : Finset W) (we : W → K) (ce : Matrix I J K) (letr : W → List U)
    (E : W → Matrix I J K) (n : ℕ)
    (hl : ∀ z k, k ∈ s z → (letters z k).length ≤ n)
    (hle : ∀ k ∈ se, (letr k).length ≤ n)
    (hw : ∀ z k, k ∈ s z → ∃ r ∈ a, IdealClears (den r) (w z k))
    (hc : ∀ z i j, ∃ r ∈ a, IdealClears (den r) (c z i j))
    (hop : ∀ u i j, ∃ r ∈ a, IdealClears (den r) (op u i j))
    (hwe : ∀ k ∈ se, ∃ r ∈ a, IdealClears (den r) (we k))
    (hce : ∀ i j, ∃ r ∈ a, IdealClears (den r) (ce i j))
    (he : ∀ k ∈ se, ∀ i j, ∃ r ∈ a, IdealClears (den r) (E k i j)) :
    let words := zs.map fun z => weightedWords (s z) (w z) (c z) (letters z) op
      (fun k => op (last z k))
    let endpoint := weightedWords se we ce letr op E
    ∀ i j, IdealClears ((∏ r ∈ a, den r) ^ ((n+2) * (zs.length+1)))
      ((words.prod * endpoint) i j) := by
  intro words endpoint i j
  let D := (∏ r ∈ a, den r) ^ (n+2)
  have h := pathEntry_clear (fun _ : Unit => D) {()} endpoint j words i
    (zs.length + 1) (by simp [words])
    (fun b => ⟨(), by simp, weightedWords_clear den a se we ce letr op E n hle hwe hce hop he b j⟩)
  have hM : ∀ M ∈ words, ∀ b d, ∃ r ∈ ({()} : Finset Unit), IdealClears D (M b d) := by
    intro M hmem b d
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hmem
    exact ⟨(), by simp, weightedWords_clear den a (s z) (w z) (c z) (letters z) op
      (fun k => op (last z k)) n (hl z) (hw z) (hc z) hop (fun k _ => hop (last z k)) b d⟩
  simpa only [Finset.prod_singleton, D, pow_mul] using h hM

end Q484.Tensor

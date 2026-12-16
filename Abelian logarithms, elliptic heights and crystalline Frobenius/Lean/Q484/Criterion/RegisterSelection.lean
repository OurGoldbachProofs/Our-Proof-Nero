import Q484.Criterion.RegisterModel
namespace Q484.Criterion
open Q484.Compression Q484.Tensor Q484.Spectral Q484.Smooth Matrix
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem register_models {A V Node Emb Core Rep : Type} [Fintype Core] [DecidableEq Core]
    [Fintype Rep] [DecidableEq Rep] {H m N s copies digits width : ℕ}
    {entryBound budget tolerance : ℝ} (ok : A → Prop) (places : Finset V)
    (sample : A → V → Node → Emb →
      Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ)
    (hm : ∀ a, ok a → ∀ v ∈ places, ∀ k φ,
      RegisterModel Core Rep H m N s copies digits width entryBound budget tolerance (sample a v k φ)) :
    let Allowed := {a : A // ok a}
    let Terms := ↥places × Node × Emb
    let ι := Fin copies × (Rep × Core)
    let Endpt := EndIndex (m*s) (Fintype.card (sliceData H m N s))
    ∃ (model : A → V → Node → Emb →
        Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ)
      (blocks : Allowed → Terms → ℕ → Fin 2 → Fin copies → Matrix Core Core ℂ)
      (change : Allowed → Terms → ℕ → Fin 2 → Matrix ι ι ℂ)
      (right : Allowed → Terms → Matrix ι Endpt ℂ)
      (left : Allowed → Terms → Matrix Endpt ι ℂ),
      (∀ a, ok a → ∀ v ∈ places, ∀ k φ i l, ‖sample a v k φ i l - model a v k φ i l‖ ≤ tolerance) ∧
      (∀ a k j b h i l, EntryRange digits entryBound (blocks a k j b h i l)) ∧
      (∀ a k j b, (change a k j b).rank ≤ width) ∧
      (∀ a k j b i l, ‖change a k j b i l‖ ≤ budget) ∧
      (∀ a k i l, EntryRange digits entryBound (right a k i l)) ∧
      (∀ a k i l, EntryRange digits entryBound (left a k i l)) ∧
      ∀ (a : Allowed) (k : Terms) (j : SliceSlot H m N s),
        (left a k * gaugeProduct (fun i =>
          let letter := chainLetter (sliceWord H m N s j) i
          assignedBlocks (repeatedInput Rep (blocks a k i letter)) + change a k i letter) (m*s) * right a k)
          (sliceOutput H m N s j) (sliceInput H m N s j) =
          model a.val k.1.val k.2.1 k.2.2 j.1 j.2 := by
  intro Allowed Terms ι Endpt
  have h := fun (a : Allowed) (k : Terms) =>
    hm a.val a.property k.1.val k.1.property k.2.1 k.2.2
  unfold RegisterModel at h
  choose blocks change right left Y hb hr hn hR hL hs he using h
  let model := fun a v k φ =>
    if ha : ok a then
      if hv : v ∈ places then Y ⟨a,ha⟩ (⟨v,hv⟩,k,φ) else 0
    else 0
  refine ⟨model,blocks,change,right,left,?_,hb,hr,hn,hR,hL,?_⟩
  · intro a ha v hv k φ
    simp only [model, dif_pos ha, dif_pos hv]
    exact hs ⟨a,ha⟩ (⟨v,hv⟩,k,φ)
  · intro a k j
    simp only [model, dif_pos a.property, dif_pos k.1.property]
    exact he a k j

end Q484.Criterion

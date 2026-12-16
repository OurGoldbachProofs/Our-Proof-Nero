import Q484.TraceFull.Pad
import Q484.TraceFull.MaskUnion
import Q484.Spectral.TransferOutput

namespace Q484.TraceFull
open Q484.Spectral

variable {K I' J' : Type} {I J σ : K → Type} {s d t : ℕ}
    (mask : ∀ k, σ k → Option Bool)
    (e : ∀ k, I k ↪ I') (f : ∀ k, J k ↪ J')
    (D : ∀ k, (Fin s → Fin 2) → ℕ → Matrix (I k) (I k) (σ k))
    (P : ∀ k, (Fin s → Fin 2) → ℕ → Matrix (I k) (J k) (σ k))
    (Q : ∀ k, (Fin s → Fin 2) → ℕ → Matrix (J k) (I k) (σ k))
    (R : ∀ k, Matrix (I k) (EndIndex s d) (σ k))
    (A : ∀ k, Matrix (EndIndex s d) (I k) (σ k))

noncomputable def packD (k : K) (u : Fin s → Fin 2) (i : ℕ) :=
  padLabel (e k) (e k) (D k u i) (unionLabel mask k) (.inl false)

noncomputable def packP (k : K) (u : Fin s → Fin 2) (i : ℕ) :=
  padLabel (e k) (f k) (P k u i) (unionLabel mask k) (.inl false)

noncomputable def packQ (k : K) (u : Fin s → Fin 2) (i : ℕ) :=
  padLabel (f k) (e k) (Q k u i) (unionLabel mask k) (.inl false)

noncomputable def packR (k : K) :=
  padLabel (e k) (Function.Embedding.refl _) (R k) (unionLabel mask k) (.inl false)

noncomputable def packA (k : K) :=
  padLabel (Function.Embedding.refl _) (e k) (A k) (unionLabel mask k) (.inl false)

variable [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [∀ k, Fintype (J k)]
    [Fintype I'] [DecidableEq I'] [Fintype J']

theorem pack_product (w : Bool ⊕ Sigma σ → ℂ)
    (hw : ∀ i b, unionMask mask i = some b → w i = if b then 1 else 0)
    (k : K) (u : Fin s → Fin 2) :
    (packA mask e A k).map w * gaugeProduct (fun i =>
        (packD mask e D k u i).map w +
        (packP mask e f P k u i).map w * (packQ mask e f Q k u i).map w) s *
        (packR mask e R k).map w =
    (A k).map (w ∘ unionLabel mask k) * gaugeProduct (fun i =>
        (D k u i).map (w ∘ unionLabel mask k) +
        (P k u i).map (w ∘ unionLabel mask k) * (Q k u i).map (w ∘ unionLabel mask k)) s *
        (R k).map (w ∘ unionLabel mask k) := by
  have h0 : w (.inl false) = 0 := hw (.inl false) false rfl
  simp only [packA, packD, packP, packQ, packR, padLabel_map, h0, pad_mul, ← pad_add]
  exact pad_chain (e k) _ _ _ s

theorem pack_output (w : Bool ⊕ Sigma σ → ℂ)
    (hw : ∀ i b, unionMask mask i = some b → w i = if b then 1 else 0) (k : K) :
    chainOutput (t := t) (fun u i => (packD mask e D k u i).map w +
      (packP mask e f P k u i).map w * (packQ mask e f Q k u i).map w)
      ((packR mask e R k).map w) ((packA mask e A k).map w) =
    chainOutput (t := t) (fun u i => (D k u i).map (w ∘ unionLabel mask k) +
      (P k u i).map (w ∘ unionLabel mask k) * (Q k u i).map (w ∘ unionLabel mask k))
      ((R k).map (w ∘ unionLabel mask k)) ((A k).map (w ∘ unionLabel mask k)) := by
  funext y
  unfold chainOutput
  apply Finset.prod_congr rfl
  intro l _
  rw [pack_product mask e f D P Q R A w hw k (fun j => y (.inr j) l)]

theorem pack_actual (z : ∀ k, σ k → ℂ)
    (hz : ∀ k i b, mask k i = some b → z k i = if b then 1 else 0)
    (k : K) (u : Fin s → Fin 2) :
    (packA mask e A k).map (unionAssign z) * gaugeProduct (fun i =>
        (packD mask e D k u i).map (unionAssign z) +
        (packP mask e f P k u i).map (unionAssign z) * (packQ mask e f Q k u i).map (unionAssign z)) s *
        (packR mask e R k).map (unionAssign z) =
    (A k).map (z k) * gaugeProduct (fun i =>
        (D k u i).map (z k) +
        (P k u i).map (z k) * (Q k u i).map (z k)) s *
        (R k).map (z k) := by
  have h : unionAssign z ∘ unionLabel mask k = z k :=
    funext (unionAssign_label mask z hz k)
  rw [pack_product mask e f D P Q R A (unionAssign z) (unionAssign_mask mask z hz) k u, h]

end Q484.TraceFull

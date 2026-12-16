import Q473Plus.Effect.VeroneseStage
namespace Q473Plus.Effect
open Matrix Height
variable {K : Type} [Field K] [AdmissibleAbsValues K] {m n a : ℕ}
    {I J : Type} [Finite I] [Finite J]

noncomputable def productForms (B : Matrix (Fin a → Fin n) (Fin m) K)
    (v : I × J → Fin m → K) (i : I × J) := wordForm (B.mulVec (v i))

theorem exceptional_from_products {X : Type*} [TopologicalSpace X] [PreirreducibleSpace X]
    (rational : X → Prop) (aux : Set X) (ca : IsClosed aux) (na : auxᶜ.Nonempty)
    (H : X → I → K) (T : X → J → K) (P : X → Fin n → K)
    (ha : 0 < a) (A : Matrix (Fin m) (Fin a → Fin n) K)
    (B : Matrix (Fin a → Fin n) (Fin m) K) (right : A * B = 1)
    (v : I × J → Fin m → K) (ev : X → (Fin m → K) →ₗ[K] K)
    (columns : ∀ x, rational x → ∀ w, ev x (fun i => A i w) = ∏ j, P x (w j))
    (products : ∀ x ∉ aux, rational x → H x ≠ 0 ∧ T x ≠ 0 ∧
      ∃ s : K, s ≠ 0 ∧ ∀ i j, ev x (v (i,j)) = s * (H x i * T x j ^ a))
    (disc : ℝ) (c D : ℚ)
    (hc : Real.log (max (mulHeightBound (productForms B v)) 1) / (2*a) ≤ c)
    (hd : disc ≤ D)
    (E : Set X) (ce : IsClosed E) (ne : Eᶜ.Nonempty)
    (vojta : ∀ x ∉ E, rational x → logHeight (P x) - logHeight (T x) ≤
      (logHeight (P x) - logHeight (T x))/2 + disc + negativeThreshold c D) :
    IsClosed (aux ∪ E) ∧ (aux ∪ E)ᶜ.Nonempty ∧ {x | rational x} ⊆ aux ∪ E := by
  refine canonical_exceptional rational aux ca na H T P ha (productForms B v)
    (fun i => wordForm_degree _) ?_ disc c D hc hd E ce ne vojta
  intro x hx hr
  obtain ⟨hh,ht,s,hs,e⟩ := products x hx hr
  refine ⟨hh,ht,s,hs,fun i j => ?_⟩
  unfold productForms
  rw [evaluated_products A (ev x) (P x) (columns x hr),mulVec_mulVec,right,one_mulVec,e]
end Q473Plus.Effect

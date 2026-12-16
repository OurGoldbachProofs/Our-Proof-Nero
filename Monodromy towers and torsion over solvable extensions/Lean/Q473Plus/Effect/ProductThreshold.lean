import Q473Plus.Effect.WordArray
namespace Q473Plus.Effect
open Height Matrix
variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq K]
    [CharZero K] [Encodable I] [Encodable J] [Algebra.IsAlgebraic ℤ K]
    [DecidableEq I] [DecidableEq J] {m n a : ℕ}

def productThreshold (B : Matrix (Fin a → Fin n) (Fin m) K)
    (v : I × J → Fin m → K) (D r : ℕ) : ℤ :=
  computedThreshold (fun i => wordArray (B.mulVec (v i))) a D r

variable [AdmissibleAbsValues K] [Nonempty I] [Nonempty J]
theorem products_computed {X : Type*} [TopologicalSpace X] [PreirreducibleSpace X]
    (rational : X → Prop) (aux : Set X) (ca : IsClosed aux) (na : auxᶜ.Nonempty)
    (H : X → I → K) (T : X → J → K) (P : X → Fin n → K)
    (ha : 0 < a) (A : Matrix (Fin m) (Fin a → Fin n) K)
    (B : Matrix (Fin a → Fin n) (Fin m) K) (right : A * B = 1)
    (v : I × J → Fin m → K) (ev : X → (Fin m → K) →ₗ[K] K)
    (columns : ∀ x, rational x → ∀ w, ev x (fun i => A i w) = ∏ j, P x (w j))
    (products : ∀ x ∉ aux, rational x → H x ≠ 0 ∧ T x ≠ 0 ∧
      ∃ s : K, s ≠ 0 ∧ ∀ i j, ev x (v (i,j)) = s * (H x i * T x j ^ a))
    (D r : ℕ) (hd : 0 < D) (hr : 0 < r) (weight : totalWeight K = r)
    (E : Set X) (ce : IsClosed E) (ne : Eᶜ.Nonempty)
    (vojta : ∀ x ∉ E, rational x → logHeight (P x) - logHeight (T x) ≤
      (logHeight (P x) - logHeight (T x))/2 + Real.log D / r + productThreshold B v D r) :
    IsClosed (aux ∪ E) ∧ (aux ∪ E)ᶜ.Nonempty ∧ {x | rational x} ⊆ aux ∪ E := by
  unfold productThreshold at vojta
  simp_rw [wordArray_eq] at vojta
  refine computed_exceptional rational aux ca na H T P ha (productForms B v)
    (fun i => wordForm_degree _) ?_ D r hd hr weight E ce ne vojta
  intro x hx hr
  obtain ⟨hh,ht,s,hs,e⟩ := products x hx hr
  refine ⟨hh,ht,s,hs,fun i j => ?_⟩
  unfold productForms
  rw [evaluated_products A (ev x) (P x) (columns x hr),mulVec_mulVec,right,one_mulVec,e]
end Q473Plus.Effect

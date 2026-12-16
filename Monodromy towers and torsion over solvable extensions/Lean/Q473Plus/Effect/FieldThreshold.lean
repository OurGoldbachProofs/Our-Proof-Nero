import Q473Plus.Effect.FieldDiscriminant
namespace Q473Plus.Effect
open NumberField Matrix Height
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
    [DecidableEq K] [Encodable I] [Encodable J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] {m n a r : ℕ}

local instance algebraicInt : Algebra.IsAlgebraic ℤ K := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ x)⟩

def fieldThreshold (B : Matrix (Fin a → Fin n) (Fin m) K)
    (v : I × J → Fin m → K) (M : Fin r → Matrix (Fin r) (Fin r) ℤ) : ℤ :=
  productThreshold B v (traceDiscriminant M) r

theorem field_exceptional (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b (b i))
    {X : Type*} [TopologicalSpace X] [PreirreducibleSpace X]
    (rational : X → Prop) (aux : Set X) (ca : IsClosed aux) (na : auxᶜ.Nonempty)
    (H : X → I → K) (T : X → J → K) (P : X → Fin n → K)
    (ha : 0 < a) (A : Matrix (Fin m) (Fin a → Fin n) K)
    (B : Matrix (Fin a → Fin n) (Fin m) K) (right : A * B = 1)
    (v : I × J → Fin m → K) (ev : X → (Fin m → K) →ₗ[K] K)
    (columns : ∀ x, rational x → ∀ w, ev x (fun i => A i w) = ∏ j, P x (w j))
    (products : ∀ x ∉ aux, rational x → H x ≠ 0 ∧ T x ≠ 0 ∧
      ∃ s : K, s ≠ 0 ∧ ∀ i j, ev x (v (i,j)) = s * (H x i * T x j ^ a))
    (E : Set X) (ce : IsClosed E) (ne : Eᶜ.Nonempty)
    (vojta : ∀ x ∉ E, rational x → logHeight (P x) - logHeight (T x) ≤
      (logHeight (P x) - logHeight (T x))/2 +
      Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + fieldThreshold B v M) :
    IsClosed (aux ∪ E) ∧ (aux ∪ E)ᶜ.Nonempty ∧ {x | rational x} ⊆ aux ∪ E := by
  have hw := weight_basis b
  have hr := NumberField.totalWeight_pos K
  rw [hw] at hr
  have hd := traceDiscriminant_eq b M table
  refine products_computed rational aux ca na H T P ha A B right v ev columns products
    (traceDiscriminant M) r ?_ hr hw E ce ne ?_
  · rw [hd]
    exact Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  · rw [← NumberField.totalWeight_eq_finrank,hw,← hd] at vojta
    exact vojta
end Q473Plus.Effect

import Q473Plus.Effect.FieldThreshold
namespace Q473Plus.Effect
open NumberField Matrix Height
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
    [DecidableEq K] [Encodable I] [Encodable J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] {m n a r : ℕ}

theorem section_exceptional (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b (b i))
    {X R : Type} [TopologicalSpace X] [PreirreducibleSpace X] [CommRing R] [Algebra K R]
    (rational : X → Prop) (ev : X → R →ₐ[K] K)
    (s : R) (closed : IsClosed {x | ev x s = 0}) (nz : ∃ x, ev x s ≠ 0)
    (H : I → R) (T : J → R) (P : Fin n → R)
    (hH : ∀ x, rational x → ∃ i, ev x (H i) ≠ 0)
    (hT : ∀ x, rational x → ∃ j, ev x (T j) ≠ 0)
    (ha : 0 < a) (A : Matrix (Fin m) (Fin a → Fin n) K)
    (B : Matrix (Fin a → Fin n) (Fin m) K) (right : A * B = 1)
    (v : I × J → Fin m → K) (F : (Fin m → K) →ₗ[K] R)
    (col : ∀ w, F (A.col w) = ∏ j, P (w j))
    (prod : ∀ i j, F (v (i,j)) = s * (H i * T j ^ a))
    (E : Set X) (ce : IsClosed E) (ne : Eᶜ.Nonempty)
    (vojta : ∀ x ∉ E, rational x → logHeight (ev x ∘ P) - logHeight (ev x ∘ T) ≤
      (logHeight (ev x ∘ P) - logHeight (ev x ∘ T))/2 +
      Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + fieldThreshold B v M) :
    IsClosed ({x | ev x s = 0} ∪ E) ∧ ({x | ev x s = 0} ∪ E)ᶜ.Nonempty ∧
      {x | rational x} ⊆ {x | ev x s = 0} ∪ E := by
  refine field_exceptional b M table rational _ closed nz (fun x => ev x ∘ H)
    (fun x => ev x ∘ T) (fun x => ev x ∘ P) ha A B right v
    (fun x => (ev x).toLinearMap.comp F) ?_ ?_ E ce ne vojta
  · intro x _ w
    change ev x (F (A.col w)) = _
    rw [col,map_prod]
    rfl
  · intro x hx hr
    obtain ⟨i,hi⟩ := hH x hr
    obtain ⟨j,hj⟩ := hT x hr
    refine ⟨fun e => hi (congrFun e i),fun e => hj (congrFun e j),ev x s,hx,?_⟩
    intro k l
    change ev x (F (v (k,l))) = _
    rw [prod,map_mul,map_mul,map_pow]
    rfl
end Q473Plus.Effect

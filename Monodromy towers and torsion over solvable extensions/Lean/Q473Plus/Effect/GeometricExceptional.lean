import Q473Plus.Effect.FieldThreshold
namespace Q473Plus.Effect
open NumberField Matrix Height
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
    [DecidableEq K] [Encodable I] [Encodable J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] {m n a r : ℕ}

theorem geometric_exceptional (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b (b i))
    {X R : Type} [TopologicalSpace X] [PreirreducibleSpace X] [CommRing R] [Algebra K R]
    (rational : X → Prop) (ev : {x // rational x} → R →ₐ[K] K)
    {Ω : Type} [Field Ω] [Algebra K Ω] (geom : X → R →ₐ[K] Ω)
    (compat : ∀ x : {x // rational x}, ∀ u, geom x.val u = algebraMap K Ω (ev x u))
    (s : R) (closed : IsClosed {x | geom x s = 0}) (nz : ∃ x, geom x s ≠ 0)
    (H : I → R) (T : J → R) (P : Fin n → R)
    (hH : ∀ x : {x // rational x}, ∃ i, ev x (H i) ≠ 0)
    (hT : ∀ x : {x // rational x}, ∃ j, ev x (T j) ≠ 0)
    (ha : 0 < a) (A : Matrix (Fin m) (Fin a → Fin n) K)
    (B : Matrix (Fin a → Fin n) (Fin m) K) (right : A * B = 1)
    (v : I × J → Fin m → K) (F : (Fin m → K) →ₗ[K] R)
    (col : ∀ w, F (A.col w) = ∏ j, P (w j))
    (prod : ∀ i j, F (v (i,j)) = s * (H i * T j ^ a))
    (E : Set X) (ce : IsClosed E) (ne : Eᶜ.Nonempty)
    (vojta : ∀ x : {x // rational x}, x.val ∉ E → logHeight (ev x ∘ P) - logHeight (ev x ∘ T) ≤
      (logHeight (ev x ∘ P) - logHeight (ev x ∘ T))/2 +
      Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + fieldThreshold B v M) :
    IsClosed ({x | geom x s = 0} ∪ E) ∧ ({x | geom x s = 0} ∪ E)ᶜ.Nonempty ∧
      {x | rational x} ⊆ {x | geom x s = 0} ∪ E := by
  classical
  let atPoint : X → R →ₗ[K] K := fun x => if h : rational x then
    (ev ⟨x,h⟩).toLinearMap else 0
  have eval_at (x : X) (hr : rational x) : atPoint x = (ev ⟨x,hr⟩).toLinearMap := by
    simp [atPoint,hr]
  refine field_exceptional b M table rational _ closed nz (fun x => atPoint x ∘ H)
    (fun x => atPoint x ∘ T) (fun x => atPoint x ∘ P) ha A B right v
    (fun x => (atPoint x).comp F) ?_ ?_ E ce ne ?_
  · intro x hr w
    rw [eval_at x hr]
    change ev ⟨x,hr⟩ (F (A.col w)) = _
    rw [col,map_prod]
    rfl
  · intro x hx hr
    rw [eval_at x hr]
    have hs : ev ⟨x,hr⟩ s ≠ 0 := by
      intro he
      apply hx
      change geom x s = 0
      rw [compat ⟨x,hr⟩ s,he,map_zero]
    obtain ⟨i,hi⟩ := hH ⟨x,hr⟩
    obtain ⟨j,hj⟩ := hT ⟨x,hr⟩
    refine ⟨fun e => hi (congrFun e i),fun e => hj (congrFun e j),ev ⟨x,hr⟩ s,hs,?_⟩
    intro k l
    change ev ⟨x,hr⟩ (F (v (k,l))) = _
    rw [prod,map_mul,map_mul,map_pow]
    rfl
  · intro x hx hr
    rw [eval_at x hr]
    exact vojta ⟨x,hr⟩ hx
end Q473Plus.Effect

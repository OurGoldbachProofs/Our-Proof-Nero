import Q473Plus.Lie.WordDetect
namespace Q473Plus.Lie.Grid.Model
open Q473Plus.Effect.Atlas Triple LieAlgebra
variable {r : ℕ} {σ : Type}

def Decomposition (r : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K)),
    (∀ x y z, Jac B x y z) → (∀ x y, B x y = -B y x) →
    (∀ x, Triple.residual B x = 0 →
      LinearMap.range (linearD B x) = LinearMap.ker (linearE B x)) ∧
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra K L) (_ : FiniteDimensional K L)
      (_ : IsKilling K L) (i : L →ₗ[K] (Fin r → K)) (R : Submodule K (Fin r → K)) (m : ℕ),
      (∀ x y : L, i ⁅x,y⁆ = B (i x) (i y)) ∧ LinearMap.range i ⊔ R = ⊤ ∧
      layer B R m = ⊥

theorem word_generic (theory : Decomposition r)
    (b : Fin r → Fin r → Fin r → Formula ℤ σ) (f : Fin r → Formula ℤ σ)
    (x : Fin r → Formula ℤ σ) (hx : x ∈ words b r) :
    (bracketTensor b f).generic (test f x) (equations b) := by
  apply lie_certificate
  intro K _ _ _ ev hF ha
  obtain ⟨sk,jac⟩ := (equations_iff ev b).mp hF
  exact ⟨op ev b,functional (vec ev f),fun _ _ _ => rfl,fun _ => rfl,
    jac,sk,word_detect ev b f x hx ha,theory K (op ev b) jac sk⟩

def wordBound [Fintype σ] [DecidableEq σ] [Encodable σ] (theory : Decomposition r)
    (b : Fin r → Fin r → Fin r → Formula ℤ σ) (f : Fin r → Formula ℤ σ) : ℕ :=
  (((words b r).attach.map fun x =>
    (bracketTensor b f).bound (test f x.val) (equations b)
      (word_generic theory b f x.val x.property))).foldr max 0

theorem word_le [Fintype σ] [DecidableEq σ] [Encodable σ] (theory : Decomposition r)
    (b : Fin r → Fin r → Fin r → Formula ℤ σ) (f : Fin r → Formula ℤ σ)
    (x : Fin r → Formula ℤ σ) (hx : x ∈ words b r) :
    (bracketTensor b f).bound (test f x) (equations b) (word_generic theory b f x hx) ≤
      wordBound theory b f := by
  have aux (l : List ℕ) (a : ℕ) (h : a ∈ l) : a ≤ l.foldr max 0 := by
    induction l with
    | nil => simp at h
    | cons y ys ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl|h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  apply aux
  exact List.mem_map.mpr ⟨⟨x,hx⟩,by simp,rfl⟩
end Q473Plus.Lie.Grid.Model

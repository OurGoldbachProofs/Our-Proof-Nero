import Q484.Signed.CMBaseClosure
import Q484.CompareFull.ReceiveGrid

namespace Q484.OneEquation
open Q484.Signed Q484.Division NumberField IsDedekindDomain
open MvPolynomial
noncomputable section

variable {B C : Type} [Field B] [NumberField B] [NontriviallyNormedField C]
    [CharZero C] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] C] (σ : B →ₐ[ℚ] C)

def groundMap : B →+* ↥(cmBaseClosure p σ) where
  toFun := cmBasePoint p σ
  map_one' := Subtype.ext (map_one σ)
  map_mul' x y := Subtype.ext (map_mul σ x y)
  map_zero' := Subtype.ext (map_zero σ)
  map_add' x y := Subtype.ext (map_add σ x y)

variable {V : Type}

theorem ground_eval (Γ : V → ↥(cmBaseClosure p σ)) (f : MvPolynomial V B) :
    (eval₂Hom (groundMap p σ) Γ f : cmBaseClosure p σ).val =
      eval₂Hom σ.toRingHom (fun i => (Γ i).val) f := by
  let incl : ↥(cmBaseClosure p σ) →+* C := (cmBaseClosure p σ).val.toRingHom
  have hh : incl.comp (eval₂Hom (groundMap p σ) Γ) =
      eval₂Hom σ.toRingHom (fun i => (Γ i).val) := by
    ext
    · simp only [RingHom.comp_apply, eval₂Hom_C]; rfl
    · simp only [RingHom.comp_apply, eval₂Hom_X']; rfl
  exact DFunLike.congr_fun hh f

theorem ground_relation (Γ : V → C) (hΓ : ∀ i, Γ i ∈ closure (Set.range σ))
    {d : ℕ} (K : Matrix (Fin d) (Fin d) (MvPolynomial V B)) (f : MvPolynomial V B)
    (hdet : (K.map (eval₂Hom σ.toRingHom Γ)).det = 1) (zero : eval₂Hom σ.toRingHom Γ f = 0) :
    let x := fun i => (⟨Γ i,hΓ i⟩ : cmBaseClosure p σ)
    (K.map (eval₂Hom (groundMap p σ) x)).det = 1 ∧
    eval₂Hom (groundMap p σ) x f = 0 := by
  intro x
  constructor
  · refine ((eval₂Hom (groundMap p σ) x).map_det K).symm.trans ?_
    apply Subtype.ext
    rw [ground_eval]
    exact ((eval₂Hom σ.toRingHom Γ).map_det K).trans hdet
  · apply Subtype.ext
    rw [ground_eval]
    exact zero

variable [CompleteSpace C] [IsAlgClosed C] [IsUltrametricDist C]

theorem ground_receivers (v₀ : Ideal (𝓞 B)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})] (hw : ∀ a ∈ v₀, ‖σ (a : B)‖ < 1)
    (K : Type) [Field K] [NumberField K] [Algebra B K] [FiniteDimensional B K] :
    ∃ ρ : ∀ v, ↥(cmBaseClosure p σ) →+* receiveField K p v₀ v,
      (∀ v, Isometry (ρ v)) ∧ ∀ v a, ρ v (groundMap p σ a) =
        algebraMap K (receiveField K p v₀ v) (algebraMap B K a) := by
  obtain ⟨emb,iso,h⟩ := cm_base_receive p σ K v₀ hw
  exact ⟨fun v => (emb v).toRingHom,iso,h⟩

#print axioms ground_relation
#print axioms ground_receivers
end
end Q484.OneEquation
